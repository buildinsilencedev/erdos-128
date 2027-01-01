#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp)
bash verify.sh | tee "$log"
bash finish.sh "$(awk '/^Clean stage /{print $3;exit}' "$log")"
