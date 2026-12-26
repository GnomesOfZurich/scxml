import * as vscode from "vscode";
import { LanguageClient } from "vscode-languageclient/node";
import { ServerControl } from "./control";
import { configuredPath, findServer, serverOptions } from "./finding";

let control: ServerControl | undefined;

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  const log = vscode.window.createOutputChannel("SCXML", { log: true });
  const running = new ServerControl({
    find: () =>
      findServer(configuredPath(vscode.workspace.getConfiguration("scxml").inspect("server.path")), {
        extension: context.extensionPath,
        searchPath: process.env["PATH"],
        platform: process.platform,
      }),
    open: (command) =>
      new LanguageClient("scxml", "SCXML", serverOptions(command), {
        documentSelector: [
          { language: "scxml", scheme: "file" },
          { language: "scxml", scheme: "untitled" },
        ],
        outputChannel: log,
      }),
    showProblem: (problem) => void vscode.window.showErrorMessage(problem),
    log: (line) => log.info(line),
  });
  control = running;
  context.subscriptions.push(
    log,
    vscode.commands.registerCommand("scxml.restartServer", () => running.restart()),
    vscode.commands.registerCommand("scxml.showLog", () => log.show()),
  );
  await running.restart();
}

export function deactivate(): Promise<void> | undefined {
  return control?.stop();
}
