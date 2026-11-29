"""One-command, offline verification of the allowlisted proof packet."""
from hashlib import sha256
from pathlib import Path
import difflib
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
SCRIPTS=('index_two.py','asymmetric_control.py','higher_indices.py')
FILES={
    'README.md','PROOF.md','INDEX-TWO.md','HIGHER-INDICES.md','REPLAY.txt',
    'verify.py','index_two.py','index-two.bin','asymmetric_control.py',
    'higher_indices.py','rational_polynomial.py',
}
MANIFEST='SHA256SUMS'

def replay():
    return ''.join(
        f"=== {name} ===\n"+subprocess.check_output(
            [sys.executable,'-E','-B',str(ROOT/name)],cwd=ROOT,text=True,encoding='utf-8')
        for name in SCRIPTS
    )

def main():
    if not __debug__:
        raise SystemExit('Run without -O so that replay checks are enabled.')
    reported={}
    for line in (ROOT/MANIFEST).read_text(encoding='ascii').splitlines():
        digest, name = line.split('  ',1)
        assert name in FILES and name not in reported
        reported[name]=digest
    assert reported.keys()==FILES
    for name,digest in reported.items():
        assert sha256((ROOT/name).read_bytes()).hexdigest()==digest, name
    actual=replay()
    wanted=(ROOT/'REPLAY.txt').read_text(encoding='utf-8')
    if actual!=wanted:
        sys.stderr.writelines(difflib.unified_diff(
            wanted.splitlines(keepends=True),actual.splitlines(keepends=True),
            fromfile='REPLAY.txt',tofile='fresh replay'))
        raise SystemExit(1)
    print(actual,end='')
    print('All 11 manifest hashes and the exact replay matched.')

if __name__=='__main__':
    main()
