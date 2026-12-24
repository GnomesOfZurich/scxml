// Runs inside VS Code, started by scripts/test-in-vscode.mjs.
import assert from "node:assert/strict";
import * as vscode from "vscode";
import { BROKEN, CODE, RANGE } from "./chart";

export async function run(): Promise<void> {
  const document = await vscode.workspace.openTextDocument({ language: "scxml", content: BROKEN });
  await vscode.window.showTextDocument(document);
  const deadline = Date.now() + 20_000;
  let found = vscode.languages.getDiagnostics(document.uri);
  while (found.length === 0 && Date.now() < deadline) {
    await new Promise((resolve) => setTimeout(resolve, 100));
    found = vscode.languages.getDiagnostics(document.uri);
  }
  assert.deepEqual(
    found.map(({ code, range }) => ({ code, start: pick(range.start), end: pick(range.end) })),
    [{ code: CODE, ...RANGE }],
  );
  await vscode.commands.executeCommand("scxml.restartServer");
  await vscode.commands.executeCommand("scxml.showLog");
}

function pick({ line, character }: vscode.Position): { line: number; character: number } {
  return { line, character };
}
