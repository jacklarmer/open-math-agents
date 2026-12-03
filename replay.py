"""Replay the finite constructions and Lean endpoints against a built Mathlib checkout."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STATEMENT = "OMAStatements/S_arxiv_1908_11300.lean"
STATEMENT_SHA = "23b4b69a34be3c53cf6e6b74c5fbcac455c9feebfb2dad909cddcf522c1361e7"
PROOFS = {
    "affine/AffineCircuit.lean": ["AffineCircuit." + n for n in (
        "old_mod", "successor_bounds", "successor_injective", "differences_injective", "graceful")],
    "shell/Shell.lean": ["OddCycleShell." + n for n in (
        "edge_formulas", "injective_iff", "extend_injective")],
    "shell/Reserve.lean": ["OddCycleShell." + n for n in (
        "crossing_abs", "magnitude_injective", "crossing_band")],
    "centered/Example.lean": ["CenteredExample.three_eleven_cycles"],
    "three-odd/lean/ThreeOddPump.lean": ["GDLConstruction.pump"],
    "three-odd/lean/ThreeOdd.lean": ["GDLConstruction.add_two_odds", "GDLConstruction.triple_long"],
    "three-odd/lean/Coverage.lean": ["GDLConstruction." + n for n in (
        "four_three_triangles", "four_three_odd", "four_three_odd_list")],
}
PROGRAMS = {
    "affine/check_family.py": [],
    "three-odd/three_odd.py": [],
    "centered/centered.py": ["--self-test"],
}
FILES = [STATEMENT, *PROOFS, *PROGRAMS, "affine/Construction.md", "affine/lean.log",
         "three-odd/ThreeOddCircuits.md", "three-odd/three_odd_small.json", "centered/construction.txt"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True, encoding="utf-8",
                            errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{Path(command[0]).name} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def mathlib_paths(root):
    # Standard Lake dependencies are either siblings under the parent project's
    # .lake/packages directory, or children of a standalone Mathlib checkout.
    build = Path(".lake/build/lib/lean")
    require((root / build / "Mathlib.olean").is_file(), "Mathlib.olean is missing")
    git_head = root / ".git/HEAD"
    head = git_head.read_text().strip() if git_head.is_file() else ""
    if head != MATHLIB:
        head = run(["git", "rev-parse", "HEAD"], root).strip()
    require(head == MATHLIB, "Mathlib checkout differs from the pinned revision")
    groups = [root / ".lake/packages"]
    if root.parent.name == "packages":
        groups.append(root.parent)
    return list(dict.fromkeys([root / build, *(p for g in groups for p in sorted(g.glob("*/" + build.as_posix())))]))


def axioms(output, names):
    matches = re.findall(r"'([A-Za-z0-9_.]+)' depends on axioms:\s*\[([^\]]*)\]", output)
    found = {name: sorted(a.strip() for a in group.split(",") if a.strip()) for name, group in matches}
    require(set(found) == set(names) and len(matches) == len(names), "Unexpected Lean axiom report: " + output)
    require(all(set(values) <= ALLOWED for values in found.values()), "Nonstandard axiom in a proof endpoint")
    return found


def replay(root, mathlib, lean):
    inventory = {name: sha256((root / name).read_bytes()).hexdigest() for name in FILES}
    require(inventory[STATEMENT] == STATEMENT_SHA, "Registered problem statement differs")
    version = run([lean, "--version"], root)
    require("version 4.33.1," in version and LEAN in version, "Lean does not match the registered version")
    libs = mathlib_paths(mathlib)
    programs = {}
    for name, args in PROGRAMS.items():
        path = root / name
        output = run([sys.executable, "-I", "-B", path.name, *args], path.parent)
        programs[name] = {"arguments": args, "output": output.strip().splitlines()}

    endpoints = {}
    with TemporaryDirectory(prefix="gdl-replay-") as tmp:
        build = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [build, *libs]),
                   LEAN_NUM_THREADS="1", MIMALLOC_EAGER_COMMIT="0", MIMALLOC_ARENA_EAGER_COMMIT="0")
        for name in [STATEMENT, *PROOFS]:
            local = Path(name) if name == STATEMENT else Path(name).name
            copied = build / local
            copied.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(root / name, copied)
            output = run([lean, "-j1", "-M", "6144", "-o", str(Path(local).with_suffix(".olean")), str(local)], build, env)
            if name != STATEMENT:
                require("sorry" not in output and "error:" not in output, "Unexpected proof diagnostic: " + output)
                endpoints.update(axioms(output, PROOFS[name]))
        # Fresh import checks the public HasGDL statement and named endpoints independently.
        audit = ("import AffineCircuit\nimport Shell\nimport Reserve\nimport Example\nimport Coverage\n"
                 "example : OMA.S_arxiv_1908_11300.HasGDL [4,11,11,11] := CenteredExample.three_eleven_cycles\n"
                 "example : ∀ ks : List ℕ, ks.length = 3 → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → "
                 "OMA.S_arxiv_1908_11300.HasGDL (4 :: ks) := GDLConstruction.four_three_odd_list\n"
                 + "\n".join("#print axioms " + n for n in sorted(endpoints)) + "\n")
        (build / "Audit.lean").write_text(audit, encoding="utf-8")
        checked = axioms(run([lean, "-j1", "-M", "6144", "Audit.lean"], build, env), endpoints)
        require(checked == endpoints, "Independent audit differs from source reports")
    return {"lean": {"version": "4.33.1", "commit": LEAN, "mathlib": MATHLIB},
            "sourceSha256": inventory, "registeredStatement": STATEMENT,
            "registeredOpenConjectureStub": "OMA.S_arxiv_1908_11300.main",
            "proofEndpointAxioms": endpoints, "registeredExample": "HasGDL [4, 11, 11, 11]",
            "registeredThreeOddCase": "∀ ks : List ℕ, ks.length = 3 → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → HasGDL (4 :: ks)",
            "python": programs}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib", type=Path, required=True, help="built checkout of the pinned Mathlib revision")
    cli.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    cli.add_argument("--source-dir", type=Path, default=Path(__file__).resolve().parent)
    cli.add_argument("--output", type=Path, help="write normalized JSON instead of printing it")
    args = cli.parse_args()
    lean = shutil.which(args.lean)
    require(lean is not None, "Lean executable not found")
    record = replay(args.source_dir.resolve(), args.mathlib.resolve(), str(Path(lean).resolve()))
    encoded = json.dumps(record, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_bytes(encoded.encode("utf-8"))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
