"""Replay the source manifest serially, inside the pinned Mathlib lake environment."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "manifest.json").read_bytes())
    for name, expected in manifest["files"].items():
        if sha256((here / name).read_bytes()).hexdigest() != expected:
            raise ValueError("Source hash mismatch: "+name)
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run this script with lake env in the pinned Mathlib checkout.")
    libs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix="capacity462-") as raw:
        dest = Path(raw)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest),*libs]))
        for name in manifest["order"]:
            source = name + ".lean"
            shutil.copyfile(here/source, dest/source)
            result = subprocess.run([lean,"-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",name+".olean",source],
                                    cwd=dest,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = result.stdout.decode("utf8",errors="replace")
            if result.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log:
                raise RuntimeError(name+"\n"+log)
            if name == "Tail462":
                expected = "'Mod462.Triples.Tails.collision_of_early' depends on axioms: [propext, Classical.choice, Quot.sound]"
                if expected not in log:
                    raise RuntimeError(log)
                print(log,flush=True)
            else:
                print(name,flush=True)


if __name__ == "__main__":
    main()
