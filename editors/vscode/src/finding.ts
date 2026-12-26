import { accessSync, constants, statSync } from "node:fs";
import path from "node:path";

/** Where a server came from, as the log names it. */
export type Source = "the setting scxml.server.path" | "the extension's own folder" | "the PATH";

/** The server to start and where it was found, or why there is none, as the user reads it. */
export type Found = { command: string; source: Source } | { problem: string };

/** The parts of a setting VS Code reports, by where each value is written. */
export interface Inspected {
  readonly globalValue?: unknown;
  readonly workspaceValue?: unknown;
  readonly workspaceFolderValue?: unknown;
}

export interface Place {
  /** The folder the extension is installed in: a package for the platform holds the server under `server/`. */
  readonly extension: string | undefined;
  readonly searchPath: string | undefined;
  readonly platform: NodeJS.Platform;
}

const INSTALL =
  "Install the extension's package for your platform, or the server with " +
  "`cargo install --locked --git https://github.com/GnomesOfZurich/scxml scxml-lsp`, " +
  "or put the full path of the binary in the setting scxml.server.path, and run SCXML: Restart Language Server.";

/**
 * The path in the user's own settings. A value of the workspace is never
 * read, in a trusted workspace either: it would choose a program to run.
 */
export function configuredPath(inspected: Inspected | undefined): string {
  const value = inspected?.globalValue;
  return typeof value === "string" ? value.trim() : "";
}

/** The name of the server's binary on a platform. */
export function serverName(platform: NodeJS.Platform): string {
  return platform === "win32" ? "scxml-lsp.exe" : "scxml-lsp";
}

/**
 * The server `configured` names, or else the one bundled with the
 * extension, or else the first on the PATH. Only full paths count: a
 * relative one would name a file of the open workspace.
 */
export function findServer(configured: string, place: Place, runs: (file: string) => boolean = isProgram): Found {
  const paths = place.platform === "win32" ? path.win32 : path.posix;
  if (configured !== "") {
    if (!paths.isAbsolute(configured)) {
      return { problem: `scxml.server.path must be a full path, and "${configured}" is not one.` };
    }
    if (!runs(configured)) {
      return { problem: `scxml.server.path names no program that can be run: "${configured}". ${INSTALL}` };
    }
    return { command: configured, source: "the setting scxml.server.path" };
  }
  const name = serverName(place.platform);
  if (place.extension !== undefined) {
    const bundled = paths.join(place.extension, "server", name);
    if (runs(bundled)) return { command: bundled, source: "the extension's own folder" };
  }
  const command = (place.searchPath ?? "")
    .split(paths.delimiter)
    .map((folder) => (place.platform === "win32" ? folder.replaceAll('"', "") : folder))
    .filter((folder) => paths.isAbsolute(folder))
    .map((folder) => paths.join(folder, name))
    .find(runs);
  return command === undefined
    ? { problem: `The language server scxml-lsp is not installed. ${INSTALL}` }
    : { command, source: "the PATH" };
}

/** How the server is started: over stdio, in its own folder, not the workspace. */
export function serverOptions(command: string): { command: string; args: string[]; options: { cwd: string } } {
  return { command, args: [], options: { cwd: path.dirname(command) } };
}

function isProgram(file: string): boolean {
  try {
    accessSync(file, constants.X_OK);
    return statSync(file).isFile();
  } catch {
    return false;
  }
}
