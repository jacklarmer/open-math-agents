"""Verify the packaged search ledger, run independent controls, or reproduce every shard."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from join_logs import combine


HERE = Path(__file__).resolve().parent
CONTENTS = {"README.md","requirements.txt","verify.py","controls.py","check_logs.py","capture.py",
            "replay.py","full.log","controls.log","run.json","partial.log","resume.log","initial.json",
            "resume.json","join_logs.py","resume_capture.py"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check_integrity():
    names = set()
    for line in (HERE/"SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ",1)
        require(name in CONTENTS and name not in names,"unexpected or duplicate payload")
        require(digest(HERE/name)==expected,f"SHA-256 mismatch for {name}")
        names.add(name)
    require(names == CONTENTS,"missing release payload")
    receipt = json.loads((HERE/"run.json").read_text(encoding="utf-8"))
    require(receipt["resume_exit_code"]==0 and receipt["max_dense_triples"]==51_326_139_063 and
            receipt["source_sha256"]==digest(HERE/"verify.py") and
            receipt["log_sha256"]==digest(HERE/"full.log"),"execution receipt mismatch")
    require(receipt["partial_sha256"]==digest(HERE/"partial.log") and
            receipt["resume_sha256"]==digest(HERE/"resume.log") and
            combine((HERE/"partial.log").read_bytes(),(HERE/"resume.log").read_bytes())==
            (HERE/"full.log").read_bytes(),"merged log does not match the two raw attempts")
    print(f"Verified {len(names)} payload hashes and the execution receipt.",flush=True)


def execute(script, args, log):
    with log.open("wb") as output:
        result = subprocess.run([sys.executable,"-B","-u",str(HERE/script),*args],cwd=HERE,
                                stdout=output,stderr=subprocess.STDOUT)
    lines = log.read_text(encoding="utf-8").splitlines()
    require(result.returncode==0,f"{script} failed\n"+"\n".join(lines[-12:]))
    return lines


def check_ledger(path):
    subprocess.run([sys.executable,"-B",str(HERE/"check_logs.py"),str(path)],check=True)


def results(lines):
    return [re.sub(r" seconds=[\d.]+$","",line) for line in lines]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",help="recompute all 51,326,139,063 dense triples")
    args=parser.parse_args()
    check_integrity()
    subprocess.run([sys.executable,"-B",str(HERE/"join_logs.py")],check=True)
    check_ledger(HERE/"full.log")
    with TemporaryDirectory(prefix="free-117-") as folder:
        tmp=Path(folder)
        control=execute("controls.py",[],tmp/"controls.log")
        expected=(HERE/"controls.log").read_text(encoding="utf-8").strip().split(" UTC ")[0]
        require(len(control)==1 and control[0].split(" UTC ")[0]==expected,"control results changed")
        print(expected,flush=True)
        if args.full:
            print("Recomputing all 69 cases on one thread.",flush=True)
            log=tmp/"full.log"
            fresh=execute("verify.py",["--shard-triples","700000000"],log)
            check_ledger(log)
            old=(HERE/"full.log").read_text(encoding="utf-8").splitlines()
            require(results(fresh)==results(old),"recomputed transcript differs")
            print("Full replay matched every archived case and candidate count.")
        else:
            fresh=execute("verify.py",["1","69:0:1"],tmp/"smoke.log")
            passed=[line for line in fresh if line.startswith("PASS ")]
            require(len(passed)==2 and passed[0].startswith("PASS case=1 ") and
                    "triples=990400 " in passed[0] and passed[1].startswith("PASS case=69 ") and
                    "triples=16088121 " in passed[1],"smoke case coverage changed")
            print("Quick replay passed one complete case and a shard of the largest case.")


if __name__=="__main__":
    main()
