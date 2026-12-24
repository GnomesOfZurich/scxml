import assert from "node:assert/strict";
import { test } from "bun:test";
import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import path from "node:path";
import {
  createProtocolConnection,
  DidOpenTextDocumentNotification,
  ExitNotification,
  InitializedNotification,
  InitializeRequest,
  PublishDiagnosticsNotification,
  ShutdownRequest,
  StreamMessageReader,
  StreamMessageWriter,
  type PublishDiagnosticsParams,
} from "vscode-languageserver-protocol/node";
import { serverOptions } from "../src/finding";
import { BROKEN, CODE, RANGE } from "./chart";

const name = process.platform === "win32" ? "scxml-lsp.exe" : "scxml-lsp";
const binary = process.env["SCXML_LSP"] ?? path.resolve(import.meta.dir, "../../../target/debug", name);

test("a broken chart gives a diagnostic at the range of the bad target", async () => {
  assert.ok(existsSync(binary), `${binary} is missing: run cargo build --locked -p scxml-lsp, or set SCXML_LSP`);
  const { command, args, options } = serverOptions(binary);
  const server = spawn(command, args, { ...options, stdio: ["pipe", "pipe", "inherit"] });
  const exited = new Promise<number | null>((resolve) => server.once("exit", resolve));
  const connection = createProtocolConnection(
    new StreamMessageReader(server.stdout),
    new StreamMessageWriter(server.stdin),
  );
  try {
    const published = new Promise<PublishDiagnosticsParams>((resolve) => {
      connection.onNotification(PublishDiagnosticsNotification.type, resolve);
    });
    connection.listen();
    await connection.sendRequest(InitializeRequest.type, { processId: process.pid, rootUri: null, capabilities: {} });
    await connection.sendNotification(InitializedNotification.type, {});
    const uri = "untitled:broken.scxml";
    await connection.sendNotification(DidOpenTextDocumentNotification.type, {
      textDocument: { uri, languageId: "scxml", version: 1, text: BROKEN },
    });
    const { uri: about, diagnostics } = await published;
    assert.equal(about, uri);
    assert.deepEqual(diagnostics.map(({ code, range }) => ({ code, range })), [{ code: CODE, range: RANGE }]);
    await connection.sendRequest(ShutdownRequest.type);
    await connection.sendNotification(ExitNotification.type);
    assert.equal(await exited, 0);
  } finally {
    connection.dispose();
    server.kill();
  }
}, 30_000);
