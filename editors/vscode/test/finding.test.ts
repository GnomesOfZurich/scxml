import assert from "node:assert/strict";
import { afterAll, test } from "bun:test";
import { chmodSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { configuredPath, findServer, serverOptions, type Place } from "../src/finding";

const root = mkdtempSync(path.join(tmpdir(), "scxml-vscode-"));
afterAll(() => rmSync(root, { recursive: true, force: true }));

const binary = process.platform === "win32" ? "scxml-lsp.exe" : "scxml-lsp";

function program(folder: string, mode = 0o755): string {
  mkdirSync(path.join(root, folder), { recursive: true });
  const file = path.join(root, folder, binary);
  writeFileSync(file, "");
  chmodSync(file, mode);
  return file;
}

function onPath(...folders: string[]): Place {
  return { searchPath: folders.join(path.delimiter), platform: process.platform };
}

function problem(found: ReturnType<typeof findServer>): string {
  assert.ok("problem" in found, `a server was found: ${JSON.stringify(found)}`);
  return found.problem;
}

test("the setting names the server, before the PATH", () => {
  const set = program("set");
  program("path");
  assert.deepEqual(findServer(set, onPath(path.join(root, "path"))), { command: set });
});

test("without a setting the first server on the PATH is taken", () => {
  const first = program("first");
  program("second");
  const place = onPath(path.join(root, "none"), path.join(root, "first"), path.join(root, "second"));
  assert.deepEqual(findServer("", place), { command: first });
});

test("a missing server gives a message that says how to install it", () => {
  const text = problem(findServer("", onPath(path.join(root, "none"))));
  assert.match(text, /cargo install --locked --git \S+ scxml-lsp/);
  assert.match(text, /scxml\.server\.path/);
  assert.match(problem(findServer("", { searchPath: undefined, platform: process.platform })), /cargo install/);
});

test("a setting that names no program is reported, and the PATH is not tried", () => {
  program("fallback");
  const missing = path.join(root, "gone", binary);
  assert.ok(problem(findServer(missing, onPath(path.join(root, "fallback")))).includes(missing));
  assert.ok(problem(findServer(root, onPath(path.join(root, "fallback")))).includes(root), "a folder is no program");
});

test("a relative setting is refused, since it would name a file of the workspace", () => {
  assert.match(problem(findServer(`bin/${binary}`, onPath())), /full path/);
});

test("a relative or empty PATH entry is passed over, since it would name the workspace", () => {
  const seen: string[] = [];
  const place: Place = { searchPath: ".::bin:/usr/bin", platform: "linux" };
  problem(findServer("", place, (file) => (seen.push(file), false)));
  assert.deepEqual(seen, ["/usr/bin/scxml-lsp"]);
});

test.skipIf(process.platform === "win32")("a file that cannot be run is passed over", () => {
  program("plain", 0o644);
  const runs = program("runs");
  assert.deepEqual(findServer("", onPath(path.join(root, "plain"), path.join(root, "runs"))), { command: runs });
});

test("on Windows the server is scxml-lsp.exe, and a quoted PATH entry is read", () => {
  const place: Place = { searchPath: 'tools;"C:\\my tools";D:\\bin', platform: "win32" };
  const found = findServer("", place, (file) => file.startsWith("C:"));
  assert.deepEqual(found, { command: "C:\\my tools\\scxml-lsp.exe" });
});

test("a value of the workspace is never taken, trusted or not", () => {
  const theirs = { workspaceValue: "/work/evil", workspaceFolderValue: "/work/evil" };
  assert.equal(configuredPath(theirs), "");
  assert.equal(configuredPath({ ...theirs, globalValue: " /mine/scxml-lsp " }), "/mine/scxml-lsp");
  assert.equal(configuredPath({ globalValue: 7 }), "");
  assert.equal(configuredPath(undefined), "");
});

test("the server runs in its own folder, not in the workspace", () => {
  const command = path.join(root, "set", binary);
  assert.deepEqual(serverOptions(command), { command, args: [], options: { cwd: path.dirname(command) } });
});
