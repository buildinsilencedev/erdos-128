"""Recompute all exact checks and compare with the release transcript."""
from pathlib import Path
import difflib
import subprocess
import sys

root=Path(__file__).resolve().parent
scripts=("terminal.py","grotzsch.py","first_face_walls.py","first_face.py",
         "second_face.py","third_face.py","third_face_minus.py","third_face_plus.py",
         "rounding.py")

def run():
    report=[]
    for script in scripts:
        report.append(f"=== {script} ===\n")
        report.append(subprocess.check_output(
            [sys.executable,"-B",str(root/script)],cwd=root,text=True))
    return "".join(report)

if __name__=="__main__":
    actual=run()
    expected=(root/"REPLAY.txt").read_text(encoding="utf-8")
    if expected!=actual:
        sys.stderr.writelines(difflib.unified_diff(
            expected.splitlines(keepends=True),actual.splitlines(keepends=True),
            fromfile="REPLAY.txt",tofile="fresh replay"))
        sys.exit(1)
    print(actual,end="")
    print("Replay matched REPLAY.txt.")
