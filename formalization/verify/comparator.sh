#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for executable in bwrap lake lean python3; do
  command -v "$executable" >/dev/null || { echo "Missing executable: $executable" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for executable in leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$executable" || { echo "Missing Lean tool: $executable" >&2; exit 1; }
done
mkdir -p .codex
config=$(mktemp "$PWD/.codex/comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json
import sys
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
config["external_kernels"] = {
    "nanoda": [f"{sys.argv[2]}/bin/nanoda_bin"],
    "con-ron": [f"{sys.argv[2]}/bin/con-ron"],
}
Path(sys.argv[1]).write_text(json.dumps(config))
PY
lake comparator --config "$config"
