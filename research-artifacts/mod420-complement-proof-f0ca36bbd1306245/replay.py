"""Verify the archive manifest and replay the modulus-420 proof using lake env."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


ENDPOINT = "Np420TenTripleResult"
DECLARATIONS = {"Mod420.NoPivot." + name for name in (
    "normalized_collision", "collision_of_nonunit140_pairs_via_triples", "collision_without_three")}
DECLARATIONS_BY_MODULE = {
    ENDPOINT: DECLARATIONS,
    "Np420TripleSound": {"Mod420.Check.Triples.verify_sound", "Mod420.NoPivot.collision_of_ten_root_checks"},
    "Np420Closed5_12": {"Mod420.Check.Triples.Numeric.closed5_12"},
    "Np420RootSizes": {"Mod420.Check.Triples.Numeric.normalized_root_sizes"},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def validate_log(module, log):
    if "sorryAx" in log or "declaration uses 'sorry'" in log:
        raise ValueError(f"{module} contains a placeholder\n{log}")
    if module in DECLARATIONS_BY_MODULE:
        reports = {name: {ax.strip() for ax in values.split(",") if ax.strip()}
                   for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)}
        if reports.keys() != DECLARATIONS_BY_MODULE[module] or any(not assumptions <= ALLOWED for assumptions in reports.values()):
            raise ValueError(f"{module} returned an unexpected axiom report\n{log}")


def imports(source):
    for line in source.splitlines():
        if line.startswith("import "):
            yield from line.partition("--")[0].split()[1:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--hashes-only", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "manifest.json").read_bytes())
    for name, expected in manifest["files"].items():
        if sha256((here / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Unexpected source bytes in {name}")
    if args.hashes_only:
        print(f"Verified {len(manifest['files'])} file hashes")
        return
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        parser.error("Run with lake env from the pinned formal-conjectures checkout.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.33\.1\b", version):
        raise ValueError(f"Expected Lean 4.33.1; found {version}")
    lake_manifest = json.loads(Path("lake-manifest.json").read_bytes())
    mathlib = next(package["rev"] for package in lake_manifest["packages"] if package["name"] == "mathlib")
    if mathlib != manifest["mathlib"]:
        raise ValueError(f"Expected Mathlib {manifest['mathlib']}; found {mathlib}")
    libs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    with TemporaryDirectory(prefix="nonunit420-") as scratch:
        stage = Path(scratch)
        order = manifest["order"]
        for name in order:
            shutil.copyfile(here / (name + ".lean"), stage / (name + ".lean"))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), *libs]))
        deps = {name: set(imports((stage / (name + ".lean")).read_text(encoding="utf8"))) & set(order) for name in order}

        def build(name):
            result = subprocess.run([lean, "-j1", "-DautoImplicit=false", "-o", name + ".olean", name + ".lean"],
                                    cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = result.stdout.decode("utf8", errors="replace")
            if result.returncode:
                raise RuntimeError(f"{name}\n{log}")
            validate_log(name, log)
            print(log.strip() if name in manifest["endpoints"] else name, flush=True)

        done = set()
        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            while len(done) < len(order):
                ready = [name for name in order if name not in done and deps[name] <= done]
                if not ready:
                    raise ValueError("Cycle in source dependencies")
                list(executor.map(build, ready))
                done.update(ready)


if __name__ == "__main__":
    main()
