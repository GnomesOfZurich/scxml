// The licence notices of what a package holds: the npm packages the bundle
// is built from, and, in a package with a server, the Rust crates the server
// is built from and the Rust standard library it links.
import { execFileSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";

const RULE = "-".repeat(72);
const LICENCE_FILE = /^(licen[sc]e|copying|notice|third.*notice)/i;

/** The notices of the npm packages `dependencies` of the package in `folder` name, and theirs. */
export function npmNotices(folder, dependencies) {
  const texts = new Map();
  const visit = (dependency, from) => {
    const home = resolve(dependency, from);
    const { version, dependencies: next = {} } = read(path.join(home, "package.json"));
    const key = `${dependency} ${version} (npm)`;
    if (texts.has(key)) return;
    texts.set(key, licenceTexts(home, key));
    for (const child of Object.keys(next)) visit(child, home);
  };
  for (const dependency of Object.keys(dependencies)) visit(dependency, folder);
  return texts;
}

/**
 * The notices of the crates the server for `triple` is built from: every
 * crate scxml-lsp depends on, through normal and build dependencies, as the
 * workspace's lockfile resolves them for that platform. `cargo` is run in
 * `root`, the workspace, and the crates are read where cargo put them.
 */
export function rustNotices(root, triple, cargo = "cargo") {
  const metadata = JSON.parse(
    execFileSync(cargo, ["metadata", "--locked", "--format-version", "1", "--filter-platform", triple], {
      cwd: root,
      encoding: "utf8",
      maxBuffer: 256 * 1024 * 1024,
    }),
  );
  const packages = new Map(metadata.packages.map((p) => [p.id, p]));
  const nodes = new Map(metadata.resolve.nodes.map((n) => [n.id, n]));
  const server = metadata.packages.find((p) => p.name === "scxml-lsp");
  if (server === undefined) throw new Error("cargo metadata lists no package scxml-lsp");
  const texts = new Map();
  const visit = (id) => {
    const crate = packages.get(id);
    const key = `${crate.name} ${crate.version} (Rust crate, ${crate.license})`;
    if (texts.has(key)) return;
    const home = path.dirname(crate.manifest_path);
    // The server itself is under the repository's licences, which the package holds as files.
    texts.set(key, crate.name === "scxml-lsp" ? "The language server of this repository: see LICENSE-APACHE and LICENSE-MIT." : licenceTexts(home, key));
    for (const dep of nodes.get(id).deps) {
      if (dep.dep_kinds.some((kind) => kind.kind !== "dev")) visit(dep.pkg);
    }
  };
  visit(server.id);
  return texts;
}

/**
 * The notices of what the toolchain itself puts into a server for `triple`:
 * the Rust standard library, whose notices the toolchain ships as
 * COPYRIGHT-library.html, and for a musl target the C library, whose
 * COPYRIGHT file the toolchain does not ship. The folder notices/ holds that
 * file for each musl a server was built with; another musl is refused.
 */
export function rustStdNotice(triple, rustc = "rustc") {
  const sysroot = execFileSync(rustc, ["--print", "sysroot"], { encoding: "utf8" }).trim();
  const version = execFileSync(rustc, ["--version"], { encoding: "utf8" }).trim();
  const file = path.join(sysroot, "share", "doc", "rust", "COPYRIGHT-library.html");
  if (!existsSync(file)) throw new Error(`${file} is missing: the toolchain ships no notices of its standard library`);
  const notices = new Map([[`The Rust standard library (${version})`, plainText(readFileSync(file, "utf8"))]]);
  if (triple.endsWith("-musl")) {
    const musl = muslVersion(path.join(sysroot, "lib", "rustlib", triple, "lib", "self-contained", "libc.a"));
    const copyright = path.join(import.meta.dirname, "..", "..", "notices", `musl-${musl}.txt`);
    if (!existsSync(copyright)) throw new Error(`the server links musl ${musl}: add its COPYRIGHT file as ${copyright}`);
    notices.set(`musl ${musl} (the C library, MIT)`, readFileSync(copyright, "utf8").trim());
  }
  return notices;
}

/** The version of the musl in an archive: its one string that is a version and nothing else. */
function muslVersion(archive) {
  if (!existsSync(archive)) throw new Error(`${archive} is missing: run rustup target add for the target`);
  const versions = new Set(readFileSync(archive, "latin1").match(/(?<=\0)\d+\.\d+\.\d+(?=\0)/g));
  if (versions.size !== 1) throw new Error(`${archive} names ${versions.size} versions of musl: ${[...versions].join(", ")}`);
  return [...versions][0];
}

/**
 * The text of the toolchain's notices page. Its crates repeat a few licence
 * texts hundreds of times: a text is given once, and named where it returns.
 */
function plainText(html) {
  const decode = (text) =>
    text
      .replace(/&#(\d+);/g, (_, code) => String.fromCodePoint(Number(code)))
      .replace(/&lt;/g, "<")
      .replace(/&gt;/g, ">")
      .replace(/&quot;/g, '"')
      .replace(/&amp;/g, "&");
  // A file of a folder is told from the folder by its box inside the folder's.
  let depth = 0;
  const tidy = (prose) =>
    prose
      .split(/(<div[^>]*>|<\/div>)/)
      .map((part) => {
        if (part.startsWith("<div")) depth += 1;
        else if (part === "</div>") depth -= 1;
        else
          return decode(part.replace(/<[^>]*>/g, ""))
            .split("\n")
            .map((line) => line.replace(/\s+/g, " ").trim())
            .map((line) => (line === "" ? "" : "  ".repeat(Math.max(depth - 1, 0)) + line))
            .join("\n");
        return "";
      })
      .join("");
  const given = new Map();
  // Every second piece is the inside of a <pre>: a licence text, kept as it is.
  const pieces = html.slice(html.indexOf("<body>")).split(/<pre>(.*?)<\/pre>/s);
  return pieces
    .map((piece, at) => {
      if (at % 2 === 0) return tidy(piece.replace(/(File\/Directory:<\/b>)\s+(?=<code>)/g, "$1 "));
      const text = decode(piece).trim();
      const known = given.get(text);
      if (known !== undefined) return `The same text as [${known}] above.`;
      given.set(text, given.size + 1);
      return `[${given.size}]\n\n${text}`;
    })
    .join("\n")
    .replace(/\n{3,}/g, "\n\n")
    .trim();
}

/** One text of every notice, in a fixed order. */
export function render(...parts) {
  const all = new Map();
  for (const part of parts) for (const [key, text] of part) all.set(key, text);
  return [...all]
    .sort(([a], [b]) => a.localeCompare(b, "en"))
    .map(([key, text]) => `${key}\n\n${text}\n`)
    .join(`\n${RULE}\n\n`);
}

function read(file) {
  return JSON.parse(readFileSync(file, "utf8"));
}

/** The licence files of a package's folder, joined; a package without one is refused. */
function licenceTexts(home, key) {
  const files = readdirSync(home)
    .filter((file) => LICENCE_FILE.test(file))
    .sort();
  if (files.length === 0) throw new Error(`${key} has no licence file in ${home}`);
  return files.map((file) => `${file}:\n\n${readFileSync(path.join(home, file), "utf8").trim()}`).join("\n\n");
}

/** The folder of a package, as seen from another package's folder. */
function resolve(dependency, from) {
  for (let at = from; ; at = path.dirname(at)) {
    const home = path.join(at, "node_modules", dependency);
    if (existsSync(path.join(home, "package.json"))) return home;
    if (at === path.dirname(at)) throw new Error(`${dependency} is not installed: run bun install`);
  }
}
