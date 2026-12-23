#!/usr/bin/env bash
# Serialized `lake build`: only one build runs at a time on this machine (see CLAUDE.md).
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=/local/gubkin/.elan/bin:$PATH
exec flock /tmp/froese-lake.lock lake build "$@"
