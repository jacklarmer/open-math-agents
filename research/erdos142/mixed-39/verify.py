"""Regenerate and independently check the mixed van der Waerden certificate for p=37."""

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
    require(sha256(proof) == "d35002720cd7b70a764119cf9e6d85b1ae3932d6a6fa8b9d78a14f7b3cdccb60",
            "The compressed proof does not match the published digest.")
    with tempfile.TemporaryDirectory() as temp:
        cnf = Path(temp) / "upper.cnf"
        generate(1409, 39, 38, 4, cnf)
        require(sha256(cnf) == "64f49617909ad62b826fd09e6f7b1261b75ccee17ea4598582f0730694146a89",
                "The generated formula does not match the published digest.")
        require(audit(cnf,1409,39,38,4) == (67541,288893,25419),
                "The encoding did not pass the independent semantic audit.")
        print("Audited 25,419 progressions and all 288,893 DIMACS clauses.", flush=True)
        with cnf.open("rb") as source, gzip.open(proof,"rb") as trace:
            result = verify(source,trace)
        require((result.additions,result.hints,result.empty_clause_id) == (91778,6641981,380671),
                "The RUP replay did not match the expected certificate.")
        print(f"Derived empty clause {result.empty_clause_id} using {result.hints:,} hints.", flush=True)
    holes = [j*37+1 for j in range(1,38)] + [1408]
    for n, omitted, expected_aps in [(1408,holes,25382), (1409,holes+[1409],25419)]:
        hist, misses = check(n,39,omitted)
        require(n-len(set(omitted)) == 1370 and not misses and sum(hist.values()) == expected_aps,
                f"The explicit construction failed at N={n}.")
        print(f"Checked 1370 retained integers against every 39-term progression in [1,{n}].")
    print("Verified w2(39;39) = 1409 and r_39(1408) = r_39(1409) = 1370.")


if __name__ == "__main__":
    main()
