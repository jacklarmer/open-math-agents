"""Run with the pinned formal-conjectures Lake environment active (see README)."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
OMA_PIN = "8343e0656e065b3075507476deea8ebc588c887c"
BRANCHES = ("R1", "R1.H2.R1", "R1.H2.R1.H2.R1")
PROOFS = ("Addable", "ForcedWitness", "FermatWitness", "FiveChain", "ExtraExponents", "ResidueAudit")


def stage_git(repo, revision, path, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    data = subprocess.check_output(["git", "-C", str(repo), "show", revision + ":" + path])
    destination.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oma", type=Path, help="path to the open-math-agents checkout")
    args = parser.parse_args()
    oma = args.oma.resolve(strict=True)
    fc = Path.cwd()
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip()
    if actual != FC_PIN:
        parser.error("Run from the pinned formal-conjectures checkout")
    executable = shutil.which("lean")
    if not executable:
        parser.error("Lean executable missing from PATH")
    lean = str(Path(executable).resolve())
    libraries = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    if not libraries:
        parser.error("Run through lake env so LEAN_PATH includes the compiled dependencies")
    source = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="e1052-") as temp:
        root = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), *libraries]))
        files = [Path("FormalConjectures/ErdosProblems/1052.lean")]
        stage_git(fc, FC_PIN, files[0].as_posix(), root / files[0])
        for branch in BRANCHES:
            name = "Erdos1052.erdos_1052." + branch
            dest = Path("OMAReductions") / ("R_" + name.replace(".", "_") + ".lean")
            stage_git(oma, OMA_PIN, "reductions/" + name + ".lean", root / dest)
            files.append(dest)
        for mod in PROOFS:
            dest = Path(mod + ".lean")
            shutil.copyfile(source / dest, root / dest)
            files.append(dest)
        for dest in files:
            print("Checking", dest, flush=True)
            subprocess.run([lean, "-R", ".", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                            "-o", str(dest.with_suffix(".olean")), str(dest)], check=True, cwd=root, env=env)


if __name__ == "__main__":
    main()
