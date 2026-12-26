import assert from "node:assert/strict";
import { test } from "bun:test";
import { existsSync } from "node:fs";
import path from "node:path";
import { diagnose } from "../scripts/lib/protocol.mjs";
import { serverOptions } from "../src/finding";
import { BROKEN, CODE, RANGE } from "./chart";

const name = process.platform === "win32" ? "scxml-lsp.exe" : "scxml-lsp";
/** The server the tests start: the one built in the repository, unless SCXML_LSP names another. */
export const binary = process.env["SCXML_LSP"] ?? path.resolve(import.meta.dir, "../../../target/debug", name);

test("a broken chart gives a diagnostic at the range of the bad target", async () => {
  assert.ok(existsSync(binary), `${binary} is missing: run cargo build --locked -p scxml-lsp, or set SCXML_LSP`);
  const { command, options } = serverOptions(binary);
  const { capabilities, diagnostics, exit } = await diagnose(command, options.cwd, BROKEN);
  assert.ok(capabilities.textDocumentSync !== undefined, "the server says how it takes documents");
  assert.deepEqual(diagnostics.map(({ code, range }) => ({ code, range })), [{ code: CODE, range: RANGE }]);
  assert.equal(exit, 0);
}, 30_000);
