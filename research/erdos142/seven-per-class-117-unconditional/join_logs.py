"""Join a retained checkpoint and its exact continuation without counting an interrupted shard."""
from hashlib import sha256
import json
from pathlib import Path
import re


def combine(partial, resumed):
    old = partial.splitlines(keepends=True)
    new = resumed.splitlines(keepends=True)
    if not old[0].startswith(b"Endpoint-free search:") or old[0].rstrip() != new[0].rstrip():
        raise ValueError("attempt headers differ")
    if not old[-2].startswith(b"PASS ") or not old[-1].startswith(b"BEGIN "):
        raise ValueError("missing interrupted shard boundary")
    if old[-1].rstrip() != new[1].rstrip():
        raise ValueError("resume does not restart the interrupted shard")
    if not new[-1].startswith(b"PASS case=69 ") or any(line.startswith(b"FOUND") for line in old+new):
        raise ValueError("incomplete continuation or witness")
    return b"".join(old[:-1]+new[1:])


def triples(ledger):
    return sum(int(re.search(rb" triples=(\d+)",s)[1]) for s in ledger.splitlines() if s.startswith(b"PASS "))


if __name__=="__main__":
    here=Path(__file__).resolve().parent
    archived=(here/"partial.log").is_file()
    partial=(here/("partial.log" if archived else "full.log")).read_bytes()
    resumed=(here/"resume.log").read_bytes()
    source=(here/"verify.py").read_bytes()
    a=json.loads((here/("initial.json" if archived else "run.json")).read_text(encoding="utf-8"))
    b=json.loads((here/"resume.json").read_text(encoding="utf-8"))
    digest=lambda v: sha256(v).hexdigest()
    if (a["source_sha256"]!=digest(source) or b["source_sha256"]!=digest(source) or
        b.get("exit_code")!=0 or b["log_sha256"]!=digest(resumed) or b["partial_log_sha256"]!=digest(partial)):
        raise ValueError("source or execution receipts differ")
    result=combine(partial,resumed)
    if triples(result)!=51_326_139_063 or triples(partial)+triples(resumed)!=triples(result):
        raise ValueError("dense triple total mismatch")
    out={"completion":"complete after resuming one unacknowledged shard",
         "single_core":True,"max_dense_triples":triples(result),"max_shard_triples":a["max_shard_triples"],
         "source_sha256":digest(source),"log_sha256":digest(result),"partial_sha256":digest(partial),
         "resume_sha256":digest(resumed),"initial_committed_triples":triples(partial),
         "resumed_committed_triples":triples(resumed),"initial_start_utc":a["start_utc"],
         "resume_start_utc":b["start_utc"],"resume_end_utc":b["end_utc"],"resume_exit_code":b["exit_code"],
         "sum_logged_search_seconds":round(sum(float(re.search(rb" seconds=([\d.]+)",s)[1])
                     for s in result.splitlines() if s.startswith(b"PASS ")),3),
         "python":a["python"],"numpy":a["numpy"],"numba":a["numba"]}
    if archived:
        if (here/"full.log").read_bytes()!=result or json.loads((here/"run.json").read_text(encoding="utf-8"))!=out:
            raise ValueError("archived merged transcript or receipt differs")
    else:
        (here/"merged.log").write_bytes(result)
        (here/"merged.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("Merged",out["initial_committed_triples"],"+",out["resumed_committed_triples"],
          "=",out["max_dense_triples"],"acknowledged triples.")
