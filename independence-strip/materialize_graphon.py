"""Reconstruct the six audited Graphon compatibility modules from pinned source."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess

BASE = "https://raw.githubusercontent.com/cameronfreer/graphon/9f7be59fa754d260a544b4cfd83d6a5b94f7552e/"
PORT = json.loads(Path("graphon-port.json").read_text())


def reconstruct(item):
    name, spec = item
    raw = subprocess.check_output(["curl", "--fail", "--silent", "--show-error",
                                   "--location", "--max-time", "60", BASE + name])
    if sha256(raw).hexdigest() != spec["upstream_sha256"]:
        raise SystemExit(f"Graphon upstream checksum mismatch: {name}")
    Path(name).write_bytes(raw)
    subprocess.run(["git", "apply", "--whitespace=nowarn", spec["patch"]], check=True)
    if sha256(Path(name).read_bytes()).hexdigest() != spec["audited_sha256"]:
        raise SystemExit(f"Ported Graphon source checksum mismatch: {name}")


with ThreadPoolExecutor(max_workers=6) as executor:
    list(executor.map(reconstruct, sorted(PORT.items())))
