"""Rebuild the two pinned prerequisites and audit the conditional Chowla declarations."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TARGET = "ParentFromEven.lean"
FORMAL = "FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean"
REDUCTION = ("OMAReductions/R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_"
             "variants_logarithmic_two_point_R1.lean")
PINS = {FORMAL: "75df73027b0ca2d3edfb110b873530b1e518e6aa",
        REDUCTION: "df0f091ff5808fafc556cd922cbdc282aab9a019"}


def replay():
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("Run from the pinned checkout with lake env.")
    ver = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.33.1," in ver
    libs = [str(Path(s).resolve()) for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    assert libs, "Use lake env in the compiled formal-conjectures checkout."
    result = {"lean": ver, "formalConjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
              "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
              "prerequisiteGitBlobs": PINS, "sha256": {}}
    with TemporaryDirectory() as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *libs]))
        for name in [FORMAL, REDUCTION, TARGET]:
            data = (HERE/name).read_bytes()
            if name in PINS:
                assert sha1(f"blob {len(data)}\0".encode()+data).hexdigest() == PINS[name]
            result["sha256"][name] = sha256(data).hexdigest()
            p = build/name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
            proc = subprocess.run([lean, "-j1", "-o", Path(name).with_suffix(".olean"), name],
                                  cwd=build, env=env, capture_output=True)
            log = (proc.stdout+proc.stderr).decode("utf8")
            if proc.returncode:
                raise RuntimeError(log)
            if name == TARGET:
                assert "warning:" not in log and "sorry" not in log
                audits = dict(re.findall(r"'(ChowlaEven\.[^']+)' depends on axioms:\s*\[([^\]]+)\]", log))
                assert set(audits) == {"ChowlaEven.parent_of_even", "ChowlaEven.odd_of_even"}
                assert all(set(a.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}
                           for a in audits.values())
                result["axioms"] = {k:v.split(", ") for k,v in audits.items()}
        assert result["sha256"][TARGET] == json.loads((HERE/"author-audit.json").read_bytes())["sourceSHA256"]
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--receipt", type=Path)
    args = cli.parse_args()
    report = json.dumps(replay(), indent=2)+"\n"
    print(report, end="")
    if args.receipt:
        args.receipt.write_text(report, encoding="utf8")
