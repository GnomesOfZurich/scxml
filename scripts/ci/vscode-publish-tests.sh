#!/usr/bin/env bash
#
# Crafted cases for the steps that publish the VS Code extension: the steps
# of release.yml that check the packages' attestation and add them to the GitHub
# release, and in vscode-publish.yml the check of the environment, the
# check of the packages and the publish to Open VSX.
#
# Each step's script is read out of its workflow and run as the runner runs
# it, with a recorded gh and sleep first on the path, and for the publish
# with the real curl against a registry on this machine that answers as Open
# VSX's sources say it does: it serves a file only under its own name for
# it, activates a version some time after the upload, and refuses a version
# it holds. The cases are in scripts/lib/vscode_publish_tests.py.
#
# Nothing here reaches the network, so what the cases prove is the steps'
# handling of each answer, not that GitHub and Open VSX give those answers.
#
# Usage: scripts/ci/vscode-publish-tests.sh

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
exec python3 -I -B "$SCRIPT_DIR/../lib/vscode_publish_tests.py" "${WORKFLOWS:-$SCRIPT_DIR/../../.github/workflows}"
