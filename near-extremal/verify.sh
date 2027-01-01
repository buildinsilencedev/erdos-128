#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
(cd checkpoint && bash all.sh)
