"""Compile the sibling Lean sources inside a configured Mathlib environment."""

import os
from pathlib import Path
import subprocess
import tempfile


MODULES = ["Reflection", "Window", "Converse", "Centering", "Characterization", "Symmetry"]


def main():
    source = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as build:
        env = os.environ.copy()
        libraries = env.get("LEAN_PATH")
        env["LEAN_PATH"] = build + os.pathsep + libraries if libraries else build
        for name in MODULES:
            print(f"Checking {name}.lean", flush=True)
            subprocess.run(
                ["lean", f"--root={source}", "-o", str(Path(build) / f"{name}.olean"),
                 str(source / f"{name}.lean")],
                env=env, check=True,
            )


if __name__ == "__main__":
    main()
