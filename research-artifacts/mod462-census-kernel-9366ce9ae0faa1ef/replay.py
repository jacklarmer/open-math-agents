"""Check the census archive, optionally compiling its modules in a cached Mathlib checkout."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean-project", type=Path)
options = parser.parse_args()
manifest = json.loads((root / "manifest.json").read_bytes())
for name, digest in manifest["files"].items():
    if sha256((root / name).read_bytes()).hexdigest() != digest:
        raise ValueError("Checksum mismatch for " + name)
print("Verified", len(manifest["files"]), "source and receipt checksums.", flush=True)
if options.lean_project:
    project = options.lean_project.resolve(strict=True)
    info = subprocess.check_output([os.environ.get("LAKE", "lake"), "env", sys.executable, "-c",
        "import json,os,shutil; print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH']]))"],
        cwd=project, text=True)
    lean, paths = json.loads(info)
    libs = [str((project / p).resolve()) for p in paths.split(os.pathsep) if p]
    with TemporaryDirectory(prefix="census462-") as scratch:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([scratch, *libs]))
        for name in manifest["moduleOrder"]:
            src = name + ".lean"
            shutil.copyfile(root / "lean" / src, Path(scratch) / src)
            run = subprocess.run([lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                                  "-o", name + ".olean", src], cwd=scratch, env=env, capture_output=True)
            output = (run.stdout + run.stderr).decode("utf8")
            if run.returncode or "sorryAx" in output or "warning:" in output or "error:" in output:
                raise RuntimeError(name + "\n" + output)
            for line in output.splitlines():
                if "depends on axioms:" in line:
                    axioms = set(line.split("depends on axioms: [")[1].rstrip("]").split(", "))
                    if axioms - {"propext", "Classical.choice", "Quot.sound"}:
                        raise ValueError(line)
            print(name, "checked", flush=True)
