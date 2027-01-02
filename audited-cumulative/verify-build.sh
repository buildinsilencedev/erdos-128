#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash verify-audit.sh
cd lean
lean --version | grep -F 'Lean (version 4.35.0-rc2,'
lake exe cache get
lake build
audit=$(mktemp)
lake env lean Audit.lean > "$audit" 2>&1
python3 -B auditXXV.py "$audit"
if grep -E 'warning:|error:' "$audit"; then exit 1; fi
