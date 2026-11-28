"""Regenerate and independently check the mixed van der Waerden certificate for p=31."""

import gzip
import hashlib
import tempfile
from pathlib import Path

from audit_encoding import audit
from generate import generate
from verify_lrat import verify
from verify_witness import check


def require(truth, message):
    if not truth:
        raise ValueError(message)


def sha256(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def main():
    bundle = Path(__file__).resolve().parent
    proof = bundle / "replay.lrat.gz"
    require(sha256(proof) == "8056cb5e52f2ac719ceb4405b1c603cbce294c9d47e5c320b203e9b2502c0562",
            "The compressed proof does not match the published digest.")
    with tempfile.TemporaryDirectory() as temp:
        cnf = Path(temp) / "upper.cnf"
        generate(995, 33, 32, 4, cnf)
        require(sha256(cnf) == "d3f1a4caa49b7aaa2eae7a4ca94f2a010085eb85772e8a7a4dae71e8738f84fa",
                "The generated formula does not match the published digest.")
        require(audit(cnf,995,33,32,4) == (45945,193887,14973),
                "The encoding did not pass the independent semantic audit.")
        print("Audited 14,973 progressions and all 193,887 DIMACS clauses.", flush=True)
        with cnf.open("rb") as source, gzip.open(proof,"rb") as trace:
            result = verify(source,trace)
        require((result.additions,result.hints,result.empty_clause_id) == (52958,2853601,246845),
                "The RUP replay did not match the expected certificate.")
        print(f"Derived empty clause {result.empty_clause_id} using {result.hints:,} hints.", flush=True)
    holes = [j*31+1 for j in range(1,32)] + [994]
    for n, omitted, expected_aps in [(994,holes,14942), (995,holes+[995],14973)]:
        hist, misses = check(n,33,omitted)
        require(n-len(set(omitted)) == 962 and not misses and sum(hist.values()) == expected_aps,
                f"The explicit construction failed at N={n}.")
        print(f"Checked 962 retained integers against every 33-term progression in [1,{n}].")
    print("Verified w2(33;33) = 995 and r_33(994) = r_33(995) = 962.")


if __name__ == "__main__":
    main()
