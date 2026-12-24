// Bundles the extension into one file, packs it into dist/, and lists what the
// archive holds. It uploads nothing. The licences are the repository's own
// files, copied in for the archive and removed again; the notices are those of
// the packages the bundle holds.
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const folder = fileURLToPath(new URL("..", import.meta.url));
const licences = ["LICENSE-APACHE", "LICENSE-MIT"];
const { name, version, dependencies } = read(path.join(folder, "package.json"));
const archive = path.join(folder, "dist", `${name}-${version}.vsix`);
const bun = (...args) => execFileSync(process.execPath, args, { cwd: folder, stdio: "inherit" });

rmSync(path.join(folder, "out"), { recursive: true, force: true });
rmSync(archive, { force: true });
mkdirSync(path.dirname(archive), { recursive: true });
bun("run", "build");
writeFileSync(path.join(folder, "out", "THIRD-PARTY-NOTICES.txt"), notices());
try {
  for (const file of licences) copyFileSync(path.join(folder, "..", "..", file), path.join(folder, file));
  bun("node_modules/@vscode/vsce/vsce", "package", "--no-dependencies", "--skip-license", "--out", archive);
} finally {
  for (const file of licences) rmSync(path.join(folder, file), { force: true });
}

const files = entries(readFileSync(archive));
console.log(files.join("\n"));
const expected = [
  "[Content_Types].xml",
  "extension.vsixmanifest",
  "extension/package.json",
  "extension/readme.md",
  "extension/language-configuration.json",
  "extension/images/icon.png",
  "extension/images/file-light.svg",
  "extension/images/file-dark.svg",
  "extension/out/THIRD-PARTY-NOTICES.txt",
  "extension/out/extension.js",
  "extension/syntaxes/scxml.tmLanguage.json",
  ...licences.map((file) => `extension/${file}`),
];
const plain = (file) => file.toLowerCase().replace(/^(extension\/license-(?:apache|mit))\.txt$/, "$1");
const held = new Set(files.map(plain));
const wanted = new Set(expected.map(plain));
const missing = [...wanted].filter((file) => !held.has(file));
const unwanted = [...held].filter((file) => !wanted.has(file));
if (missing.length > 0 || unwanted.length > 0) {
  console.error(`refused: missing [${missing.join(", ")}], not wanted [${unwanted.join(", ")}]`);
  process.exit(1);
}
console.log(`OK: ${files.length} files in ${archive}`);

function read(file) {
  return JSON.parse(readFileSync(file, "utf8"));
}

/** The name, version and licence text of every package the bundle can hold. */
function notices() {
  const texts = new Map();
  const visit = (dependency, from) => {
    const home = resolve(dependency, from);
    const { version: at, dependencies: next = {} } = read(path.join(home, "package.json"));
    const key = `${dependency} ${at}`;
    if (texts.has(key)) return;
    const licence = readdirSync(home).filter((file) => /^(licen[sc]e|third.*notice)/i.test(file)).sort();
    if (licence.length === 0) throw new Error(`${key} has no licence file`);
    texts.set(key, licence.map((file) => readFileSync(path.join(home, file), "utf8").trim()).join("\n\n"));
    for (const child of Object.keys(next)) visit(child, home);
  };
  for (const dependency of Object.keys(dependencies)) visit(dependency, folder);
  return [...texts].sort().map(([key, text]) => `${key}\n\n${text}\n`).join(`\n${"-".repeat(72)}\n\n`);
}

/** The folder of a package, as seen from another package's folder. */
function resolve(dependency, from) {
  for (let at = from; ; at = path.dirname(at)) {
    const home = path.join(at, "node_modules", dependency);
    if (existsSync(path.join(home, "package.json"))) return home;
    if (at === path.dirname(at)) throw new Error(`${dependency} is not installed: run bun install`);
  }
}

/** The names in the central directory of a zip archive. */
function entries(zip) {
  const end = zip.lastIndexOf(Buffer.from([0x50, 0x4b, 0x05, 0x06]));
  const names = [];
  let at = zip.readUInt32LE(end + 16);
  for (let left = zip.readUInt16LE(end + 10); left > 0; left -= 1) {
    const length = zip.readUInt16LE(at + 28);
    names.push(zip.toString("utf8", at + 46, at + 46 + length));
    at += 46 + length + zip.readUInt16LE(at + 30) + zip.readUInt16LE(at + 32);
  }
  return names.sort();
}
