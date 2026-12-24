// The test that needs a real VS Code and a display (or xvfb-run): it starts
// the editor VSCODE names with the extension from this folder and the server
// SCXML_LSP names, and runs test/in-vscode.ts in it. It downloads nothing.
//
//   VSCODE=/usr/share/code/code bun run test:vscode
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const folder = fileURLToPath(new URL("..", import.meta.url));
const name = process.platform === "win32" ? "scxml-lsp.exe" : "scxml-lsp";
const server = process.env.SCXML_LSP ?? path.resolve(folder, "../../target/debug", name);
const editor = process.env.VSCODE;
if (!editor || !existsSync(editor) || !existsSync(server)) {
  console.error(`refused: set VSCODE to the editor's program, and build the server (${server})`);
  process.exit(1);
}

const build = ["build", "./test/in-vscode.ts", "--target=node", "--format=cjs", "--external=vscode"];
execFileSync(process.execPath, [...build, "--outfile=out/in-vscode.js"], { cwd: folder, stdio: "inherit" });

const profile = mkdtempSync(path.join(tmpdir(), "scxml-vsc-"));
mkdirSync(path.join(profile, "User"));
writeFileSync(path.join(profile, "User", "settings.json"), JSON.stringify({ "scxml.server.path": server }));
const { status, error } = spawnSync(
  editor,
  [
    `--extensionDevelopmentPath=${folder}`,
    `--extensionTestsPath=${path.join(folder, "out/in-vscode.js")}`,
    `--user-data-dir=${profile}`,
    `--extensions-dir=${path.join(profile, "extensions")}`,
    "--disable-workspace-trust",
    "--disable-updates",
    "--disable-telemetry",
    "--skip-welcome",
    ...(process.env.VSCODE_ARGS ?? "").split(" ").filter(Boolean),
  ],
  { stdio: "inherit" },
);
rmSync(profile, { recursive: true, force: true });
if (error) console.error(String(error));
console.log(status === 0 ? "OK: the test in the editor passed" : `failed: the editor ended with ${status}`);
process.exit(status ?? 1);
