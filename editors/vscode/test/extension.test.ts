import assert from "node:assert/strict";
import { test } from "bun:test";
import { readFileSync } from "node:fs";
import path from "node:path";
import { ServerControl, type Host } from "../src/control";
import type { Found } from "../src/finding";

function host(answers: Found[], fail: { start?: boolean; dispose?: boolean } = {}): { host: Host; events: string[] } {
  const events: string[] = [];
  const found = answers.values();
  return {
    events,
    host: {
      find: () => found.next().value ?? { problem: "no more answers" },
      open: (command) => ({
        start: async () => {
          events.push(`start ${command}`);
          await new Promise((resolve) => setImmediate(resolve));
          if (fail.start) throw new Error("it broke");
          events.push(`started ${command}`);
        },
        dispose: async () => {
          events.push(`stop ${command}`);
          if (fail.dispose) throw new Error("it hung");
        },
      }),
      showProblem: (text) => events.push(`problem ${text}`),
      log: () => undefined,
    },
  };
}

test("a restart stops the running server before the next one starts", async () => {
  const { host: h, events } = host([{ command: "a", source: "the PATH" }, { command: "b", source: "the PATH" }]);
  const control = new ServerControl(h);
  await Promise.all([control.restart(), control.restart()]);
  await control.stop();
  await control.stop();
  assert.deepEqual(events, ["start a", "started a", "stop a", "start b", "started b", "stop b"]);
});

test("the log names the server and where it came from", async () => {
  const lines: string[] = [];
  const { host: h } = host([{ command: "/mine/scxml-lsp", source: "the setting scxml.server.path" }]);
  await new ServerControl({ ...h, log: (line) => lines.push(line) }).restart();
  assert.deepEqual(lines, ["Starting /mine/scxml-lsp, from the setting scxml.server.path"]);
});

test("a missing server is reported once and starts nothing", async () => {
  const { host: h, events } = host([{ problem: "missing" }]);
  await new ServerControl(h).restart();
  assert.deepEqual(events, ["problem missing"]);
});

test("a server that fails to start or to stop does not block a restart", async () => {
  const { host: h, events } = host([{ command: "a", source: "the PATH" }, { command: "b", source: "the PATH" }], { start: true, dispose: true });
  const control = new ServerControl(h);
  await control.restart();
  await control.restart();
  assert.deepEqual(events, ["start a", "stop a", "start b"]);
});

test("a server that never answers the start does not block a restart or a stop", async () => {
  const events: string[] = [];
  const commands = ["silent", "silent too", "well"].values();
  const control = new ServerControl(
    {
      find: () => ({ command: commands.next().value ?? "", source: "the PATH" }),
      open: (command) => ({
        start: () => (events.push(`start ${command}`), command === "well" ? Promise.resolve() : new Promise(() => {})),
        dispose: async () => void events.push(`stop ${command}`),
      }),
      showProblem: () => undefined,
      log: () => undefined,
    },
    10,
  );
  void control.restart();
  await new Promise((resolve) => setTimeout(resolve, 30));
  assert.deepEqual(events, ["start silent"], "a slow start has all the time it needs");
  void control.restart();
  await control.restart();
  await control.stop();
  assert.deepEqual(events.slice(1), ["stop silent", "start silent too", "stop silent too", "start well", "stop well"]);
}, 2_000);

interface Manifest {
  name: string;
  publisher: string;
  private: boolean;
  capabilities: { untrustedWorkspaces: { supported: string; restrictedConfigurations: string[] } };
  contributes: {
    commands: { command: string }[];
    configuration: { properties: Record<string, { scope: string }> };
    grammars: { path: string }[];
    languages: { id: string; extensions: string[]; configuration: string }[];
  };
}

const folder = path.join(import.meta.dir, "..");
const read = (file: string): unknown => JSON.parse(readFileSync(path.join(folder, file), "utf8"));

test("the extension is gnomes.scxml", () => {
  const { publisher, name } = read("package.json") as Manifest;
  assert.equal(`${publisher}.${name}`, "gnomes.scxml");
});

test("the extension has the version of the library", () => {
  const cargo = readFileSync(path.join(folder, "../../Cargo.toml"), "utf8");
  const library = /^version = "([^"]+)"$/m.exec(cargo)?.[1];
  assert.equal((read("package.json") as { version: string }).version, library);
});

test("the manifest keeps the setting to the machine and out of untrusted workspaces", () => {
  const manifest = read("package.json") as Manifest;
  assert.equal(manifest.private, true);
  assert.equal(manifest.contributes.configuration.properties["scxml.server.path"]?.scope, "machine");
  assert.deepEqual(manifest.capabilities.untrustedWorkspaces.restrictedConfigurations, ["scxml.server.path"]);
  const [language] = manifest.contributes.languages;
  assert.deepEqual([language?.id, language?.extensions], ["scxml", [".scxml"]]);
  for (const file of [language?.configuration, ...manifest.contributes.grammars.map((grammar) => grammar.path)]) {
    assert.ok(read(file ?? "") instanceof Object);
  }
});
