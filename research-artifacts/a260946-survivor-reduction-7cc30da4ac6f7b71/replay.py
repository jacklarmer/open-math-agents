"""Replay inside the pinned Mathlib project with lake env python /path/to/replay.py."""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


SOURCE = Path(__file__).resolve().parent
LEAN_VERSION = "4.33.1"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ORIGINALS = {
    "OMAStatements/S_oeis_a260946.lean": "21f468acec7b1b05a3a20807fb244a2c85522421",
    "OMAReductions/R_oeis_a260946_R1.lean": "3f655d6a585717530fe64600970863b5ec480d9d",
}
PROOF = ["Survivor.lean"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify_originals():
    for name, expected in ORIGINALS.items():
        data = (SOURCE / name).read_bytes()
        header = f"blob {len(data)}\0".encode("ascii")
        actual = hashlib.sha1(header + data).hexdigest()
        if actual != expected:
            raise SystemExit(f"Git blob mismatch for {name}: {actual} (expected {expected})")
        print(f"{name}  {actual}", flush=True)


def pinned_environment():
    lean = shutil.which("lean")
    if lean is None:
        raise SystemExit("Start this script using lake env python.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion " + re.escape(LEAN_VERSION) + r"[, )]", version):
        raise SystemExit(f"Expected Lean {LEAN_VERSION}, found {version}")
    print(version, flush=True)
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    for path in paths:
        if (path / "Mathlib.olean").is_file():
            for parent in path.parents:
                if (parent / "Mathlib.lean").is_file():
                    rev = subprocess.check_output(
                        ["git", "-C", str(parent), "rev-parse", "HEAD"], text=True
                    ).strip()
                    if rev != MATHLIB_REV:
                        raise SystemExit(f"Expected Mathlib {MATHLIB_REV}, found {rev}")
                    print(f"Mathlib {rev}", flush=True)
                    return lean, paths
            break
    raise SystemExit("The Lake environment must contain the pinned Mathlib checkout and its compiled library.")


def run(root, lean, paths):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [root, *paths])), LEAN_NUM_THREADS="1")
    audit = root / "ReplayAudit.lean"
    audit.write_text(
        "import Survivor\n"
        "example : OMA.R_oeis_a260946_R1.H1 → A260946.SurvivorRepair.SurvivorH2 → "
        "type_of% @OMA.S_oeis_a260946.main := A260946.SurvivorRepair.conditional_main\n"
        "#print axioms A260946.SurvivorRepair.conditional_main\n",
        encoding="utf-8",
    )
    for name in [*ORIGINALS, *PROOF, audit.name]:
        if name != audit.name:
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(SOURCE / name, target)
        print(f"Checking {name}", flush=True)
        # The upstream statement intentionally declares its unproved conjecture.
        strict = "false" if name in ORIGINALS else "true"
        args = [lean, "-j1", "-DautoImplicit=false", f"-DwarningAsError={strict}",
                "-o", str(Path(name).with_suffix(".olean")), name]
        result = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        if result.stdout:
            print(result.stdout, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        if name == audit.name:
            report = re.fullmatch(r"'A260946\.SurvivorRepair\.conditional_main' depends on axioms:\s*\[([^\]]*)\]", result.stdout.strip())
            if result.stdout.strip() == "'A260946.SurvivorRepair.conditional_main' does not depend on any axioms":
                continue
            if not report:
                raise SystemExit("Missing or unexpected axiom audit output")
            axioms = {item.strip() for item in report[1].split(",") if item.strip()}
            if not axioms <= ALLOWED:
                raise SystemExit(f"Unexpected axioms: {sorted(axioms - ALLOWED)}")
    print("Verified A260946.SurvivorRepair.conditional_main", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    verify_originals()
    if sys.argv[1:] == ["--verify-sources"]:
        sys.exit(0)
    if sys.argv[1:]:
        raise SystemExit("Usage: lake env python replay.py [--verify-sources]")
    lean, paths = pinned_environment()
    with tempfile.TemporaryDirectory(prefix="a260946-") as tmp:
        run(Path(tmp), lean, paths)
