#!/usr/bin/env bash
# Install the pinned tombi release binary.
#
# The one place the tombi version is pinned. CI's TOML step runs this first
# and puts BIN_DIR on the path: another tombi release may read the lint
# rules of tombi.toml otherwise, so a check run with it proves nothing about
# the pinned one.
#
# The archive is checked against the SHA-256 pinned below before anything is
# extracted, so a release asset replaced after the version was pinned stops
# here instead of running. To move the version: change it, download the new
# archive, read its digest from `gh api
# repos/tombi-toml/tombi/releases/tags/v<version>` (the asset's `digest`)
# and from `sha256sum` of the file, and pin it only when the two agree.
#
# Linux x86_64 only (the GitHub runners); locally, install the same version
# from the release page or a package manager that ships it.
#
# Usage: scripts/ci/install-tombi.sh BIN_DIR

set -euo pipefail

TOMBI_VERSION=1.12.0

# SHA-256 of tombi-cli-<TOMBI_VERSION>-x86_64-unknown-linux-musl.tar.gz
# (9,493,438 bytes, published 2026-12-09): the digest the release records
# for the asset and the SHA-256 of a separate download of the file agreed.
TOMBI_SHA256=54dc0e8041b5e0cf4e8ad51687789a88c251cc478f299899bf0d2a2a7dc9b474

BIN_DIR="${1:?usage: scripts/ci/install-tombi.sh BIN_DIR}"
mkdir -p "$BIN_DIR"

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Download, check (with -e set, a mismatch stops the script here, before
# anything is extracted), then extract and install the one binary.
name="tombi-cli-${TOMBI_VERSION}-x86_64-unknown-linux-musl"
curl -fsSL -o "$WORK/tombi.tar.gz" \
  "https://github.com/tombi-toml/tombi/releases/download/v${TOMBI_VERSION}/${name}.tar.gz"
echo "$TOMBI_SHA256  $WORK/tombi.tar.gz" | sha256sum --check --strict -
tar -xz -C "$BIN_DIR" --strip-components=1 -f "$WORK/tombi.tar.gz" "${name}/tombi"
chmod +x "$BIN_DIR/tombi"

# The installed binary runs and names the pinned version, or nothing is
# installed.
if ! said="$("$BIN_DIR/tombi" --version)"; then
  echo "refused: the installed tombi does not run on this system" >&2
  rm -f "$BIN_DIR/tombi"
  exit 1
fi
have="$(printf '%s\n' "$said" | sed -n 's/^tombi \([^ ]*\).*/\1/p')"
if [ "$have" != "$TOMBI_VERSION" ]; then
  echo "refused: the installed tombi says version '$have', not $TOMBI_VERSION" >&2
  rm -f "$BIN_DIR/tombi"
  exit 1
fi
echo "Installed tombi ${TOMBI_VERSION} into ${BIN_DIR}."
