// One session with a language server over stdio: initialize, open one
// document, take its diagnostics, shut down. What the extension's tests and
// the package check ask of a server.
import { spawn } from "node:child_process";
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
} from "vscode-languageserver-protocol/node";

/**
 * Starts the server `command` in `cwd`, opens `text` as an untitled SCXML
 * document and returns the server's capabilities, the diagnostics it
 * publishes for the document and its exit code after a shutdown.
 *
 * @param {string} command
 * @param {string} cwd
 * @param {string} text
 * @param {number} [timeout] in ms, for the whole session
 * @returns {Promise<{
 *   capabilities: import("vscode-languageserver-protocol").ServerCapabilities,
 *   diagnostics: import("vscode-languageserver-protocol").Diagnostic[],
 *   exit: number | null,
 * }>}
 */
export function diagnose(command, cwd, text, timeout = 30_000) {
  const server = spawn(command, [], { cwd, stdio: ["pipe", "pipe", "inherit"] });
  /** @type {Promise<number | null>} */
  const exited = new Promise((resolve, reject) => {
    server.once("error", reject);
    server.once("exit", resolve);
  });
  const connection = createProtocolConnection(new StreamMessageReader(server.stdout), new StreamMessageWriter(server.stdin));
  const uri = "untitled:broken.scxml";
  let asked = false;
  /** @type {Promise<never>} */
  const ended = new Promise((_, reject) => {
    exited.then((code) => {
      if (!asked) reject(new Error(`the server ended with ${code} before it was asked to`));
    }, reject);
  });
  const session = async () => {
    /** @type {Promise<import("vscode-languageserver-protocol").PublishDiagnosticsParams>} */
    const published = new Promise((resolve) => connection.onNotification(PublishDiagnosticsNotification.type, resolve));
    connection.listen();
    const { capabilities } = await connection.sendRequest(InitializeRequest.type, {
      processId: process.pid,
      rootUri: null,
      capabilities: {},
    });
    await connection.sendNotification(InitializedNotification.type, {});
    await connection.sendNotification(DidOpenTextDocumentNotification.type, {
      textDocument: { uri, languageId: "scxml", version: 1, text },
    });
    const { uri: about, diagnostics } = await published;
    if (about !== uri) throw new Error(`diagnostics for ${about}, not for ${uri}`);
    await connection.sendRequest(ShutdownRequest.type);
    asked = true;
    await connection.sendNotification(ExitNotification.type);
    return { capabilities, diagnostics, exit: await exited };
  };
  /** @type {ReturnType<typeof setTimeout> | undefined} */
  let timer;
  /** @type {Promise<never>} */
  const late = new Promise((_, reject) => {
    timer = setTimeout(() => reject(new Error(`the server gave no diagnostics within ${timeout} ms`)), timeout);
  });
  return Promise.race([session(), ended, late]).finally(() => {
    clearTimeout(timer);
    connection.dispose();
    server.kill();
  });
}
