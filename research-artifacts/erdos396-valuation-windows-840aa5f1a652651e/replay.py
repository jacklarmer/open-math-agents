"""Compile the supplement in an empty directory and run its two arithmetic checks."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SOURCES = Path(__file__).resolve().parent
MODULES = ["CarryShell", "BlockValuation", "BlockExtrema", "UnitBlock", "DigitBlock", "BinaryRows", "FibonacciRow"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Run through lake env in the pinned mathlib checkout.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise SystemExit("Use the published Lean 4.33.1 toolchain.")
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    result = {"lean": version, "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474", "modules": {}}
    with tempfile.TemporaryDirectory() as temp:
        build = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *paths])))
        for module in MODULES:
            name = module + ".lean"
            source = SOURCES / name
            shutil.copyfile(source, build / name)
            term = subprocess.run([lean, "-j1", "-o", module + ".olean", name], cwd=build,
                                  env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = term.stdout.decode("utf8")
            print(log, end="", flush=True)
            term.check_returncode()
            axioms = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
            outputs = {theorem: [a.strip() for a in ax.split(",") if a.strip()]
                       for theorem, ax in axioms}
            printed = len(re.findall(r"^#print axioms ", source.read_text(encoding="utf8"), re.M))
            assert printed > 0 and len(outputs) == printed and "sorry" not in log
            assert all(set(dep) <= ALLOWED for dep in outputs.values())
            result["modules"][module] = {"sha256": sha256(source.read_bytes()).hexdigest(), "axioms": outputs}
        for name in ("binary_count.py", "count_windows.py", "test_counts.py", "verify_counts.py"):
            shutil.copyfile(SOURCES / name, build / name)
        for program in ("binary_count.py", "test_counts.py", "verify_counts.py"):
            log = subprocess.check_output([sys.executable, "-B", program], cwd=build, text=True)
            print(log, end="", flush=True)
            if program == "binary_count.py":
                assert "810 direct comparisons passed" in log
                result["binaryComparisonOutput"] = log.splitlines()
            if program == "verify_counts.py":
                assert "b=64 failed=110164224232451185" in log
                result["independentBinaryOutput"] = log.splitlines()
        counter = json.loads((build / "count-check.json").read_text())
        reference = json.loads((SOURCES / "count-check.json").read_text())
        for key in ("comparisons", "exactIntegerComparisons", "p", "exponent", "width", "prefix",
                    "integers", "qualifyingUnits", "sourceSHA256"):
            assert counter[key] == reference[key], key
        result["unitCounter"] = {k: v for k, v in counter.items() if k not in ("directSeconds", "blockSeconds")}
    if args.receipt:
        args.receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
