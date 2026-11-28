"""Check the archived certificate, or rerun all searches and compare their transcripts."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
TAIL = ["35", "36", "37"] + [
    f"{i}:{a}:{b}" for i in (38, 39, 40)
    for a, b in ((0, 160), (160, 320), (320, 480), (480, 619))
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check_hashes():
    names = set()
    for line in (HERE / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ", 1)
        require(Path(name).name == name and name not in names, "invalid or repeated manifest entry")
        actual = sha256((HERE / name).read_bytes()).hexdigest()
        require(actual == expected, f"SHA-256 mismatch for {name}")
        names.add(name)
    needed = {"README.md","requirements.txt","verify_base.py","run_six.py","flat.py","controls.py",
              "check_log.py","replay.py","prior.log","initial.log","middle.log","tail.log","controls.log"}
    require(names == needed, "manifest file list differs from the release allowlist")
    print(f"Verified SHA-256 for all {len(names)} release payloads.", flush=True)


def check_prior(lines):
    began = [s[6:] for s in lines if s.startswith("BEGIN ")]
    ended = [s[6:].removesuffix(" no qualifying set") for s in lines if s.startswith("PASS  case ")]
    require(began == ended and len(ended) == 29, "incomplete zero-through-five transcript")
    require([int(r.split()[1].split("/")[0]) for r in ended] == list(range(1,30)), "prior case IDs")
    require([sum(f"size={k} " in r for r in ended) for k in (3,4,5)] == [2,7,20], "prior case sizes")
    require(lines[-1].startswith("PASS all 29 cases."), "missing prior final result")


def run(script, arguments, destination):
    command = [sys.executable, "-B", "-u", str(HERE / script), *arguments]
    with destination.open("wb") as log:
        result = subprocess.run(command, cwd=HERE, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode != 0:
        last_lines = destination.read_text(errors="replace").splitlines()[-20:]
        raise RuntimeError(f"{script} exited with {result.returncode}\n" + "\n".join(last_lines))
    return destination.read_text(encoding="utf-8").splitlines()


def normalized(lines):
    # Search results and counts are deterministic. Python versions and wall times can differ.
    return [re.sub(r" seconds=[\d.]+$", "", line) for line in lines if not line.startswith("Python ")]


def compare(archived_name, new_lines):
    old = (HERE / archived_name).read_text(encoding="utf-8").splitlines()
    require(normalized(old) == normalized(new_lines), f"transcript mismatch for {archived_name}")
    print(f"Reproduced {archived_name}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also rerun the earlier bound and every six-site case and shard")
    args = parser.parse_args()
    check_hashes()
    check_prior((HERE / "prior.log").read_text(encoding="utf-8").splitlines())
    subprocess.run([sys.executable, "-B", str(HERE / "check_log.py")], check=True)
    with TemporaryDirectory(prefix="five-ap-117-") as tmp_name:
        tmp = Path(tmp_name)
        compare("controls.log", run("controls.py", [], tmp / "controls.log"))
        if args.full:
            jobs = [("verify_base.py", [], "prior.log"),
                    ("run_six.py", ["--start","1","--end","25"], "initial.log"),
                    ("run_six.py", ["--start","26","--end","34"], "middle.log"),
                    ("flat.py", TAIL, "tail.log")]
            for script, arguments, name in jobs:
                print(f"Running {name}.", flush=True)
                compare(name, run(script, arguments, tmp / name))
            shutil.copyfile(HERE / "check_log.py", tmp / "check_log.py")
            subprocess.run([sys.executable,"-B",str(tmp / "check_log.py")],check=True)
            print("Full serial replay passed.")
        else:
            reference = run("run_six.py", ["--start","1","--end","1"], tmp / "reference.log")
            optimized = run("flat.py", ["40:0:1"], tmp / "optimized.log")
            require(any(s.startswith("PASS 01/40 ") for s in reference), "reference smoke case failed")
            require(any(s.startswith("VERIFIED witness=") for s in optimized), "positive control failed")
            require(any(s.startswith("PASS case=40 A=[0,1)/619 triples=8323225 ") for s in optimized),
                    "hard-case smoke shard failed")
            print("Quick replay passed: archived ledgers, oracle controls, full case 1 and a case 40 shard.")


if __name__ == "__main__":
    main()
