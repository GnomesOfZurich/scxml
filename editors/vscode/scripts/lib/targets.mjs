// The platforms a package is made for: the target VS Code names, the Rust
// target the server is built for, and what a runner must be to run it.
// Any other platform takes the package without a server. The Linux servers
// are built for musl and statically linked, so that they start whatever C
// library, and whatever release of it, the user's system has.
export const TARGETS = {
  "linux-x64": { triple: "x86_64-unknown-linux-musl", os: "linux", arch: "x64" },
  "linux-arm64": { triple: "aarch64-unknown-linux-musl", os: "linux", arch: "arm64" },
  "alpine-x64": { triple: "x86_64-unknown-linux-musl", os: "linux", arch: "x64" },
  "darwin-x64": { triple: "x86_64-apple-darwin", os: "darwin", arch: "x64" },
  "darwin-arm64": { triple: "aarch64-apple-darwin", os: "darwin", arch: "arm64" },
  "win32-x64": { triple: "x86_64-pc-windows-msvc", os: "win32", arch: "x64" },
  "win32-arm64": { triple: "aarch64-pc-windows-msvc", os: "win32", arch: "arm64" },
};

/** The target named, or a refusal that lists them. */
export function target(name) {
  const found = TARGETS[name];
  if (found === undefined) throw new Error(`"${name}" is not a target: one of ${Object.keys(TARGETS).join(", ")}`);
  return found;
}

/** The name of the server's binary in a package for the target, or on this machine. */
export function serverName(os = process.platform) {
  return os === "win32" ? "scxml-lsp.exe" : "scxml-lsp";
}

/** An archive's name in the form the lists compare: in lower case, and a licence file without a .txt vsce may add. */
export function plainName(file) {
  return file.toLowerCase().replace(/^(extension\/license-(?:apache|mit))\.txt$/, "$1");
}

/** The files a package holds, in the archive's names, for a package made with that --target or with none. */
export function expectedEntries(withTarget) {
  const names = [
    "[Content_Types].xml",
    "extension.vsixmanifest",
    "extension/package.json",
    "extension/readme.md",
    "extension/changelog.md",
    "extension/LICENSE-APACHE",
    "extension/LICENSE-MIT",
    "extension/language-configuration.json",
    "extension/images/icon.png",
    "extension/images/file-light.svg",
    "extension/images/file-dark.svg",
    "extension/out/THIRD-PARTY-NOTICES.txt",
    "extension/out/extension.js",
    "extension/syntaxes/scxml.tmLanguage.json",
  ];
  if (withTarget !== undefined) names.push(`extension/server/${serverName(target(withTarget).os)}`);
  return names.sort();
}

/**
 * Whether this machine runs a binary built for the target: the same system,
 * and the same processor or, on macOS and Windows, an arm64 one running
 * x64 code in translation.
 */
export function runsHere(withTarget) {
  const { os, arch } = target(withTarget);
  if (os !== process.platform) return false;
  return arch === process.arch || (arch === "x64" && process.arch === "arm64" && process.platform !== "linux");
}
