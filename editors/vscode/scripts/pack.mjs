// Bundles the extension into one file, packs it into dist/, and lists what the
// archive holds. It uploads nothing.
//
//   bun scripts/pack.mjs                                  the package for every platform, without a server
//   bun scripts/pack.mjs --target linux-x64 --server <scxml-lsp>   the package for one platform, with that server
//
// The licences are the repository's own files, copied in for the archive and
// removed again. The notices are those of the packages the bundle holds and,
// with a server, of the crates it is built from (read from the workspace's
// lockfile with cargo) and of the Rust standard library. The README's links
// are made absolute, to the tag of this version.
import { execFileSync } from "node:child_process";
import { chmodSync, copyFileSync, mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { npmNotices, render, rustNotices, rustStdNotice } from "./lib/notices.mjs";
import { expectedEntries, plainName, serverName, target } from "./lib/targets.mjs";
import { entries } from "./lib/zip.mjs";

const folder = fileURLToPath(new URL("..", import.meta.url));
const root = path.join(folder, "..", "..");
const licences = ["LICENSE-APACHE", "LICENSE-MIT"];
const { name, version, dependencies, repository } = read(path.join(folder, "package.json"));
const { target: targetName, server } = options(process.argv.slice(2));
const archive = path.join(folder, "dist", targetName === undefined ? `${name}-${version}.vsix` : `${name}-${targetName}-${version}.vsix`);
const bun = (...args) => execFileSync(process.execPath, args, { cwd: folder, stdio: "inherit" });
const source = repository.url.replace(/\.git$/, "");

rmSync(path.join(folder, "out"), { recursive: true, force: true });
rmSync(path.join(folder, "server"), { recursive: true, force: true });
rmSync(archive, { force: true });
mkdirSync(path.dirname(archive), { recursive: true });
bun("run", "build");
const notices = [npmNotices(folder, dependencies)];
if (targetName !== undefined) {
  const { triple, os } = target(targetName);
  notices.push(rustNotices(root, triple), rustStdNotice(triple));
  mkdirSync(path.join(folder, "server"));
  const bundled = path.join(folder, "server", serverName(os));
  copyFileSync(server, bundled);
  chmodSync(bundled, 0o755);
}
writeFileSync(path.join(folder, "out", "THIRD-PARTY-NOTICES.txt"), render(...notices));
try {
  for (const file of licences) copyFileSync(path.join(root, file), path.join(folder, file));
  bun(
    "node_modules/@vscode/vsce/vsce",
    "package",
    "--no-dependencies",
    "--skip-license",
    "--baseContentUrl",
    `${source}/blob/v${version}/${repository.directory}`,
    "--baseImagesUrl",
    `${source}/raw/v${version}/${repository.directory}`,
    ...(targetName === undefined ? [] : ["--target", targetName]),
    "--out",
    archive,
  );
} finally {
  for (const file of licences) rmSync(path.join(folder, file), { force: true });
  rmSync(path.join(folder, "server"), { recursive: true, force: true });
}

const files = entries(readFileSync(archive)).map((entry) => entry.name).sort();
console.log(files.join("\n"));
const held = new Set(files.map(plainName));
const wanted = new Set(expectedEntries(targetName).map(plainName));
const missing = [...wanted].filter((file) => !held.has(file));
const unwanted = [...held].filter((file) => !wanted.has(file));
if (missing.length > 0 || unwanted.length > 0) {
  console.error(`refused: missing [${missing.join(", ")}], not wanted [${unwanted.join(", ")}]`);
  process.exit(1);
}
console.log(`OK: ${files.length} files, ${statSync(archive).size} bytes in ${archive}`);

function read(file) {
  return JSON.parse(readFileSync(file, "utf8"));
}

/** The command line: --target <name> with --server <file>, or neither. */
function options(args) {
  const taken = {};
  for (let i = 0; i < args.length; i += 2) {
    const [flag, value] = [args[i], args[i + 1]];
    if ((flag !== "--target" && flag !== "--server") || value === undefined) {
      console.error(`usage: pack.mjs [--target <name> --server <scxml-lsp>]; "${flag}" is not understood`);
      process.exit(2);
    }
    taken[flag.slice(2)] = value;
  }
  if ((taken.target === undefined) !== (taken.server === undefined)) {
    console.error("refused: --target and --server go together");
    process.exit(2);
  }
  if (taken.target !== undefined) {
    target(taken.target);
    if (!statSync(taken.server, { throwIfNoEntry: false })?.isFile()) {
      console.error(`refused: --server names no file: ${taken.server}`);
      process.exit(2);
    }
  }
  return taken;
}
