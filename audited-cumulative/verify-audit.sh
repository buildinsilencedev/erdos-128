#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
cd lean
python3 -B auditXXV.py ../audit/xxv-axioms.log
