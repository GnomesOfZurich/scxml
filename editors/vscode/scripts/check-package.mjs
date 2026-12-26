// Checks one packed extension, as a user's editor would take it. It reads
// nothing but the archive, and starts only the server inside it.
//
//   bun scripts/check-package.mjs dist/scxml-linux-x64-0.5.0.vsix --target linux-x64 [--version 0.5.0] [--start]
//   bun scripts/check-package.mjs dist/scxml-0.5.0.vsix [--version 0.5.0]
//
// The archive holds exactly the files a package holds, its manifest names
// the target (or none), its package.json is gnomes.scxml at the version
// given, and the server is a program: on a machine that runs it, it starts,
// answers initialize and gives one diagnostic for a broken chart. With
// --start, which the release passes, a server that is not started is a
// finding, and one of this system is started whatever processor this
// program reports, which on arm64 may be the one it is translated for.
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { isDeepStrictEqual } from "node:util";
import { BROKEN, CODE, RANGE } from "../test/chart.ts";
import { diagnose } from "./lib/protocol.mjs";
import { expectedEntries, plainName, runsHere, serverName, target } from "./lib/targets.mjs";
import { entries, read } from "./lib/zip.mjs";

const { archive, target: targetName, version, start } = options(process.argv.slice(2));
const zip = readFileSync(archive);
const held = entries(zip);
const findings = [];

const names = held.map((entry) => plainName(entry.name)).sort();
const wanted = expectedEntries(targetName).map(plainName).sort();
const missing = wanted.filter((name) => !names.includes(name));
const unwanted = names.filter((name) => !wanted.includes(name));
if (missing.length > 0 || unwanted.length > 0) findings.push(`files: missing [${missing.join(", ")}], not wanted [${unwanted.join(", ")}]`);

const manifest = text("extension.vsixmanifest");
const platform = /<Identity\b[^>]*\bTargetPlatform="([^"]*)"/.exec(manifest)?.[1];
if (platform !== targetName) findings.push(`the manifest names the target ${platform ?? "(none)"}, and the package is checked as ${targetName ?? "(none)"}`);

const packaged = JSON.parse(text("extension/package.json"));
if (`${packaged.publisher}.${packaged.name}` !== "gnomes.scxml") findings.push(`the package is ${packaged.publisher}.${packaged.name}, not gnomes.scxml`);
if (version !== undefined && packaged.version !== version) findings.push(`the package has the version ${packaged.version}, not ${version}`);
console.log(`${path.basename(archive)}: ${packaged.publisher}.${packaged.name} ${packaged.version}, target ${platform ?? "every platform"}, ${held.length} files, ${zip.length} bytes`);

if (targetName !== undefined) {
  const { os } = target(targetName);
  const name = `extension/server/${serverName(os)}`;
  const entry = held.find((candidate) => candidate.name === name);
  if (entry === undefined) {
    findings.push(`${name} is missing`);
  } else {
    if (os !== "win32" && (entry.mode & 0o111) === 0) findings.push(`${name} is not executable: its mode is ${entry.mode.toString(8)}`);
    if (os !== process.platform || (!start && !runsHere(targetName))) {
      const why = `the server is not started: this machine is ${process.platform}-${process.arch}, and the package is for ${targetName}`;
      if (start) findings.push(why);
      else console.log(why);
    } else {
      const folder = mkdtempSync(path.join(tmpdir(), "scxml-check-"));
      try {
        mkdirSync(path.join(folder, "server"));
        const file = path.join(folder, "server", serverName(os));
        writeFileSync(file, read(zip, entry));
        chmodSync(file, 0o755);
        const { capabilities, diagnostics, exit } = await diagnose(file, path.dirname(file), BROKEN);
        const got = diagnostics.map(({ code, range }) => ({ code, range }));
        if (typeof capabilities !== "object" || capabilities === null) findings.push("initialize answered no capabilities");
        if (!isDeepStrictEqual(got, [{ code: CODE, range: RANGE }])) findings.push(`the diagnostics are ${JSON.stringify(got)}`);
        if (exit !== 0) findings.push(`the server exited with ${exit} after the shutdown`);
        if (findings.length === 0) console.log(`the server started, answered initialize and gave the diagnostic ${CODE}`);
      } catch (error) {
        findings.push(`the server: ${error instanceof Error ? error.message : String(error)}`);
      } finally {
        rmSync(folder, { recursive: true, force: true });
      }
    }
  }
}

if (findings.length > 0) {
  for (const finding of findings) console.error(`refused: ${finding}`);
  process.exit(1);
}
console.log(`OK: ${path.basename(archive)}`);

function text(name) {
  const entry = held.find((candidate) => candidate.name === name);
  if (entry === undefined) throw new Error(`${name} is missing from ${archive}`);
  return read(zip, entry).toString("utf8");
}

/** The command line: the archive, then --target <name>, --version <version> and --start, each at most once. */
function options(args) {
  const [archive, ...rest] = args;
  if (archive === undefined || archive.startsWith("--")) usage("the archive comes first");
  const taken = { archive };
  while (rest.length > 0) {
    const flag = rest.shift();
    const value = flag === "--start" ? true : rest.shift();
    if (!["--target", "--version", "--start"].includes(flag) || value === undefined || flag.slice(2) in taken) usage(`"${flag}" is not understood here`);
    taken[flag.slice(2)] = value;
  }
  if (taken.target !== undefined) target(taken.target);
  else if (taken.start) usage("--start needs a --target: the package for every platform holds no server");
  return taken;
}

function usage(why) {
  console.error(`usage: check-package.mjs <archive.vsix> [--target <name> [--start]] [--version <version>]; ${why}`);
  process.exit(2);
}
