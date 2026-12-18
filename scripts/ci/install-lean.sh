#!/usr/bin/env bash
# Install the pinned Lean release, the one lean/lean-toolchain names.
#
# The one place the Lean version CI builds with is pinned. The CI job that
# builds the model in lean/ runs this first and puts DIR/bin (lean, lake and
# the compiler lake calls) on its path. No toolchain manager is installed:
# the release archive is the toolchain, so nothing is fetched that this
# script has not checked.
#
# The archive is checked against the SHA-256 pinned below before anything is
# extracted, so a release asset replaced after the version was pinned stops
# here instead of running. The script refuses to install when
# lean/lean-toolchain names another release, so a move of the toolchain
# cannot leave CI on the old one. To move the version: change it here and in
# lean/lean-toolchain, read the new archive's digest from `gh api
# repos/leanprover/lean4/releases/tags/v<version>` (the asset's `digest`) and
# from `sha256sum` of a download of the file, and pin it only when the two
# agree.
#
# Linux x86_64 only (the GitHub runners); locally, `elan` installs the
# release lean/lean-toolchain names.
#
# Usage: scripts/ci/install-lean.sh DIR

set -euo pipefail

LEAN_VERSION=4.37.0

# SHA-256 of lean-<LEAN_VERSION>-linux.tar.zst (661,249,391 bytes): the
# digest the release records for the asset and the SHA-256 of a separate
# download of the file agreed.
LEAN_SHA256=7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43

DIR="${1:?usage: scripts/ci/install-lean.sh DIR}"
root=$(cd "$(dirname "$0")/../.." && pwd)

want="leanprover/lean4:v${LEAN_VERSION}"
named="$(tr -d '[:space:]' < "$root/lean/lean-toolchain")"
if [ "$named" != "$want" ]; then
  echo "refused: lean/lean-toolchain names '$named' and this script pins '$want'; move the pin and its SHA-256 together" >&2
  exit 1
fi

mkdir -p "$DIR"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Download, check (with -e set, a mismatch stops the script here, before
# anything is extracted), then extract the release into DIR.
curl -fsSL -o "$WORK/lean.tar.zst" \
  "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/lean-${LEAN_VERSION}-linux.tar.zst"
echo "$LEAN_SHA256  $WORK/lean.tar.zst" | sha256sum --check --strict -
tar --zstd -x -C "$DIR" --strip-components=1 -f "$WORK/lean.tar.zst"

# The installed lean names the pinned version, or nothing is installed.
have="$("$DIR/bin/lean" --version)"
case "$have" in
  "Lean (version ${LEAN_VERSION},"*) ;;
  *)
    echo "refused: the installed lean says '$have', not version $LEAN_VERSION" >&2
    rm -rf "${DIR:?}/bin"
    exit 1
    ;;
esac
"$DIR/bin/lake" --version
echo "Installed Lean ${LEAN_VERSION} into ${DIR}."
