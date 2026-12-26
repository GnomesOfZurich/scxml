import assert from "node:assert/strict";
import { test } from "bun:test";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { rustStdNotice } from "../scripts/lib/notices.mjs";
import { TARGETS } from "../scripts/lib/targets.mjs";
import { binary } from "./session.test";

const folder = path.join(import.meta.dir, "..");
const { version } = JSON.parse(readFileSync(path.join(folder, "package.json"), "utf8")) as { version: string };
/** The target this machine is, as a package names it. */
const here = `${process.platform}-${process.arch}`;
const bun = (...args: string[]): string =>
  execFileSync(process.execPath, args, { cwd: folder, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });

test("the package for every platform packs and passes the check", () => {
  const packed = bun("scripts/pack.mjs");
  assert.match(packed, /^OK: 14 files, \d+ bytes in /m);
  const checked = bun("scripts/check-package.mjs", `dist/scxml-${version}.vsix`, "--version", version);
  assert.match(checked, /target every platform/);
  assert.match(checked, /^OK: /m);
}, 60_000);

test("the package for this platform carries the server, which the check starts", () => {
  assert.ok(existsSync(binary), `${binary} is missing: run cargo build --locked -p scxml-lsp, or set SCXML_LSP`);
  const packed = bun("scripts/pack.mjs", "--target", here, "--server", binary);
  assert.match(packed, /^OK: 15 files, \d+ bytes in /m);
  const notices = readFileSync(path.join(folder, "out", "THIRD-PARTY-NOTICES.txt"), "utf8");
  for (const held of ["vscode-languageclient ", `scxml ${version} `, "serde_json ", "quick-xml ", "The Rust standard library"]) {
    assert.ok(notices.includes(held), `the notices name ${held}`);
  }
  const checked = bun("scripts/check-package.mjs", `dist/scxml-${here}-${version}.vsix`, "--target", here, "--version", version);
  assert.match(checked, /the server started, answered initialize and gave the diagnostic unknown-target/);
  assert.match(checked, /^OK: /m);
}, 120_000);

test("the check refuses a package checked as another target or version", () => {
  const other = here === "linux-x64" ? "darwin-arm64" : "linux-x64";
  assert.throws(
    () => bun("scripts/check-package.mjs", `dist/scxml-${here}-${version}.vsix`, "--target", other, "--version", "0.0.1"),
    (error: unknown) => {
      const text = String((error as { stderr?: string }).stderr);
      return /refused: the manifest names the target/.test(text) && /refused: the package has the version/.test(text);
    },
  );
});

/** What the check says on its error output when it refuses. */
function refusal(...args: string[]): string {
  const { status, stderr } = spawnSync(process.execPath, ["scripts/check-package.mjs", ...args], { cwd: folder, encoding: "utf8" });
  assert.equal(status, 1, stderr);
  return stderr;
}

test("a server that is not started is a finding when the start is asked for", () => {
  const other = process.platform === "win32" ? "linux-x64" : "win32-x64";
  bun("scripts/pack.mjs", "--target", other, "--server", binary);
  const archive = `dist/scxml-${other}-${version}.vsix`;
  try {
    assert.match(bun("scripts/check-package.mjs", archive, "--target", other), /the server is not started/);
    assert.match(refusal(archive, "--target", other, "--start"), /refused: the server is not started/);
  } finally {
    rmSync(path.join(folder, archive));
  }
}, 60_000);

test("a server that ends before it answers is a finding, and not waited for", () => {
  const stub = path.join(folder, "dist", "ends-at-once");
  writeFileSync(stub, "not a program");
  bun("scripts/pack.mjs", "--target", here, "--server", stub);
  const archive = `dist/scxml-${here}-${version}.vsix`;
  const before = Date.now();
  try {
    assert.match(refusal(archive, "--target", here, "--start"), /refused: the server: /);
    assert.ok(Date.now() - before < 15_000, "the check does not wait for its limit");
  } finally {
    rmSync(path.join(folder, archive));
    rmSync(stub);
  }
}, 60_000);

test("the standard library's notices are the toolchain's own file as text, each licence text once", () => {
  const notices = rustStdNotice("x86_64-pc-windows-msvc");
  assert.equal(notices.size, 1);
  const [title = "", text = ""] = [...notices].flat();
  assert.match(title, /^The Rust standard library \(rustc /);
  assert.match(text, /^Copyright notices for The Rust Standard Library$/m);
  assert.match(text, /^ {2}File\/Directory: library\/std\/src\/sync\/mpmc$/m);
  assert.match(text, /^📦 hashbrown-\d/mu);
  assert.doesNotMatch(text, /<\/|&#\d|&(amp|lt|gt|quot);/);
  assert.ok(text.length < 1_000_000, `${text.length} characters`);
});

test("a server built for musl carries the notice of the musl it links", () => {
  const [, , title = "", text = ""] = [...rustStdNotice("x86_64-unknown-linux-musl")].flat();
  assert.match(title, /^musl \d+\.\d+\.\d+ /);
  assert.match(text, /^musl as a whole is licensed under the following standard MIT license:/);
});

test("the workflow builds each target's server for the Rust target its notices are read for", () => {
  const workflow = readFileSync(path.join(folder, "../../.github/workflows/vscode-extension.yml"), "utf8");
  const rows = [...workflow.matchAll(/^ +- target: (\S+)\n +triple: (\S+)$/gm)].map(([, target, triple]) => [target, triple]);
  assert.deepEqual(rows, Object.entries(TARGETS).map(([target, { triple }]) => [target, triple]));
});
