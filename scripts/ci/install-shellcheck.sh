#!/usr/bin/env bash
# Install the pinned ShellCheck release binary.
#
# The one place the ShellCheck version is pinned. CI's shell script step
# runs this first and puts BIN_DIR ahead of the runner image's own
# ShellCheck: a newer or older ShellCheck reports a different set of
# findings, so a check run with another version proves nothing about the
# pinned one.
#
# The archive is checked against the SHA-256 pinned below before anything is
# extracted, so a release asset replaced after the version was pinned stops
# here instead of running. To move the version: change it, download the new
# archive, read its digest from `gh api
# repos/koalaman/shellcheck/releases/tags/v<version>` (the asset's `digest`)
# and from `sha256sum` of the file, and pin it only when the two agree.
#
# Linux x86_64 only (the GitHub runners); locally, install the same version
# from the release page or a package manager that ships it.
#
# Usage: scripts/ci/install-shellcheck.sh BIN_DIR

set -euo pipefail

SHELLCHECK_VERSION=0.12.0

# SHA-256 of shellcheck-v<SHELLCHECK_VERSION>.linux.x86_64.tar.xz (1,446,328
# bytes, published 2026-12-03): the digest the release records for the
# asset and the SHA-256 of a separate download of the file agreed.
SHELLCHECK_SHA256=28827970d4166f58329182a0593f506ea54b40e34f18414ff43392baff9dc754

BIN_DIR="${1:?usage: scripts/ci/install-shellcheck.sh BIN_DIR}"
mkdir -p "$BIN_DIR"

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Download, check (with -e set, a mismatch stops the script here, before
# anything is extracted), then extract and install the one binary.
curl -fsSL -o "$WORK/shellcheck.tar.xz" \
  "https://github.com/koalaman/shellcheck/releases/download/v${SHELLCHECK_VERSION}/shellcheck-v${SHELLCHECK_VERSION}.linux.x86_64.tar.xz"
echo "$SHELLCHECK_SHA256  $WORK/shellcheck.tar.xz" | sha256sum --check --strict -
tar -xJ -C "$BIN_DIR" --strip-components=1 -f "$WORK/shellcheck.tar.xz" "shellcheck-v${SHELLCHECK_VERSION}/shellcheck"
chmod +x "$BIN_DIR/shellcheck"

# The installed binary names the pinned version, or nothing is installed.
have="$("$BIN_DIR/shellcheck" --version | sed -n 's/^version: //p')"
if [ "$have" != "$SHELLCHECK_VERSION" ]; then
  echo "refused: the installed ShellCheck says version '$have', not $SHELLCHECK_VERSION" >&2
  rm -f "$BIN_DIR/shellcheck"
  exit 1
fi
echo "Installed ShellCheck ${SHELLCHECK_VERSION} into ${BIN_DIR}."
