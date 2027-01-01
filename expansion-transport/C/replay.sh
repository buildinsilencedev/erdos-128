#!/bin/sh
set -eu
cd "$(dirname "$0")"
echo '4b7a00542626fc3b0c2094feddc935b30b18bb4a44c22dc94102f08848175a05  ../erdos128_replay.py' | sha256sum -c -
echo 'abbb4a213fb9a7b214292b5e9c9dd5aa1712f04118932eea7f46bca431b761a2  ../erdos128_transport.md' | sha256sum -c -
python -I -B ../erdos128_replay.py
python -B -S - <<'PY'
from gate import *
r=json.load(open('controls.json'))
for name,G,w,s,b,g in controls():
    h=r.pop(name)
    assert h['weights']==w and h['edges']==list(map(list,G.E)) and F(h['beta'])==b
    assert any(tuple(x['s'])==s and F(x['unrestricted']['gain'])==g for x in h['minima'])
assert not r
PY
for f in controls sweep stress records102; do
    python -I -S -B gate.py verify "$f.json"
done
python -S -B maps.py
python -S -B family.py
