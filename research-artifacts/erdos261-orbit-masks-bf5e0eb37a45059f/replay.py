"""Rebuild both Lean modules, audit their theorems and check three integer orbits."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"Erdos261OrbitBalance.hit_iff", "Erdos261OrbitBalance.weights_eq_sums",
            "OrbitMask.hit_start", "OrbitMask.covered_hits", "OrbitMask.sts_covered",
            "OrbitSTSExclusions.excludes", "OrbitSTS.infinitely_many_new_starts"}


def public_theorems(source):
    names = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            scope = line.split()[1]
        found = re.match(r"theorem (\w+)\b", line)
        if found:
            names.append(scope + "." + found[1])
    return names


def run_lean(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True,
                       encoding="utf8", errors="replace")
    log = p.stdout + p.stderr
    if p.returncode or "warning:" in log or "error:" in log:
        raise RuntimeError(log)
    return log


def examples():
    output = []
    v = 5957
    for j, expected in enumerate([5945, 6100783, 6247225125]):
        q = 11 + 10*j
        n = v-q-1
        assert n == expected and 8*(4*2**q) == 11*v+9
        k, r = n+1, 2*n
        decisions = []
        for _ in range(14+10*j):
            take = k+1 < r
            decisions.append("T" if take else "S")
            k, r = k+1, 2*(r-k if take else r)
        assert r == k and "".join(decisions) == "T"*q + "STS"
        output.append({"n":n, "q":q, "steps":len(decisions), "terminalLevel":k})
        v = 1024*v+837
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path)
    opts = parser.parse_args()
    lean = shutil.which("lean")
    if lean is None:
        raise SystemExit("Use lake env in the pinned Mathlib checkout.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise SystemExit("This supplement uses Lean 4.33.1.")
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    result = {"lean": version, "mathlib": MATHLIB, "modules": {}, "examples": examples()}
    names = []
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build,*paths])))
        for module in ["OrbitBalance", "MaskFamilies"]:
            source = HERE / (module + ".lean")
            shutil.copyfile(source, build/source.name)
            run_lean([lean,"-j1","-o",module + ".olean",source.name], build, env)
            theorems = public_theorems(source.read_text(encoding="utf8"))
            assert theorems
            names.extend(theorems)
            result["modules"][module] = {"sha256":sha256(source.read_bytes()).hexdigest(),
                                         "publicTheorems":theorems}
        assert REQUIRED <= set(names) and len(set(names)) == len(names)
        lines = ["import OrbitBalance", "import MaskFamilies", *["#print axioms " + n for n in names]]
        (build/"Audit.lean").write_text("\n".join(lines)+"\n", encoding="utf8")
        log = run_lean([lean,"-j1","Audit.lean"],build,env)
        audited = {}
        for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
            audited[name] = [a.strip() for a in raw.split(",") if a.strip()]
        for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
            audited[name] = []
        assert set(audited) == set(names)
        assert all(set(deps) <= ALLOWED for deps in audited.values())
        result["axioms"] = audited
    if opts.receipt:
        opts.receipt.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(f"Compiled 2 modules, audited {len(names)} theorems and checked 3 orbits.")


if __name__ == "__main__":
    main()
