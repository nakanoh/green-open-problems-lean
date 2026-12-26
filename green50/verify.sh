#!/usr/bin/env bash
# Use the bundled external checkers without changing the submitted configuration.
set -euo pipefail
cd "$(dirname "$0")"
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
from pathlib import Path
import sys

cfg = json.loads(Path("comparator.json").read_text())
if "external_kernels" in cfg:
    raise SystemExit("The submitted comparator.json must not specify external kernels.")
cfg.pop("enable_nanoda", None)
bin_dir = Path(sys.argv[2]) / "bin"
cfg["external_kernels"] = {
    "nanoda": [str(bin_dir / "nanoda_bin")],
    "con-ron": [str(bin_dir / "con-ron")],
}
Path(sys.argv[1]).write_text(json.dumps(cfg))
PY
lake comparator --config "$config"
