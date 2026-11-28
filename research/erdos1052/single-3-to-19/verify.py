"""Rebuild the archived proofs using the pinned Lean and its existing library path.

Run from a Lean environment containing Mathlib, FormalConjectures.ErdosProblems.1052,
and OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1. Optionally pass --lean to
select a particular compiler. All new object files go into the output directory.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys


MODULES = (
    "refinement/BalanceRules", "refinement/ChainPrimes", "refinement/ChainSieve",
    "refinement/UnitarySieve", "ForestProduct", "ThreeBudget", "SupportForest",
    "SmallTable", "LeafCertificate", "LeafBound", "Seventeen", "Audit",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, default=Path(".verified"))
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=True)
    paths = [str(output)]
    if os.environ.get("LEAN_PATH"):
        paths.append(os.environ["LEAN_PATH"])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
    for module in MODULES:
        path = (source / module).with_suffix(".lean")
        print(f"Checking {path.name}", flush=True)
        subprocess.run(
            [args.lean, "-j1", "-o", str(output / (path.stem + ".olean")), path.name],
            cwd=path.parent, env=env, check=True,
        )
    subprocess.run([sys.executable, str(source / "abundance_dp.py")], check=True)


if __name__ == "__main__":
    main()
