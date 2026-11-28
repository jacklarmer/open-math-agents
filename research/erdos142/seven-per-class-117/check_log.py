"""Independently check case coverage and nonoverlapping work intervals in the run logs."""
from itertools import product
from math import prod
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
CAP = (17, 17, 16, 16, 16)
LONG_COUNTS = (40, 2885, 27064, 106833)
SHORT_COUNTS = (619, 10157, 66206, 230225)


def verify(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def case_table():
    # Enumerate arbitrary occupancy vectors directly, independently of the deficit generator.
    representatives = set()
    raw = 0
    for prefix in product(*(range(c + 1) for c in CAP[:4])):
        counts = prefix + (69 - sum(prefix),)
        if not 0 <= counts[-1] <= CAP[-1] or min(counts) != 6:
            continue
        raw += 1
        sparse = counts.index(6)
        loss = tuple(0 if r == sparse else CAP[r] - counts[r] for r in range(5))
        reflection = tuple(loss[(1-r) % 5] for r in range(5))
        representatives.add(min((sparse, loss), ((1-sparse) % 5, reflection)))
    verify((raw, len(representatives)) == (80,40), "occupancy/reflection counts")
    cases = []
    for sparse, loss in representatives:
        domains = sorted((LONG_COUNTS if r < 2 else SHORT_COUNTS)[loss[r]]
                         for r in range(5) if r != sparse)
        cases.append((prod(domains[:3]), sparse, loss, domains))
    return sorted(cases)


def main():
    cases = case_table()
    completed = {i: [] for i in range(1,41)}
    for filename in ("initial.log","middle.log"):
        lines = (HERE/filename).read_text().splitlines()
        begun = [line[6:] for line in lines if line.startswith("BEGIN ")]
        ended = [line[5:].split(" seconds=")[0] for line in lines if line.startswith("PASS ")]
        verify(begun == ended, f"incomplete case in {filename}")
        for row in ended:
            m = re.fullmatch(r"(\d+)/40 s=(\d+) losses=(\d{5}) triples=(\d+) domains=(\[[\d, ]+\])",row)
            verify(m is not None, row)
            i,s,loss,triples,dom = m.groups()
            i = int(i)
            wanted,sparse,losses,domains = cases[i-1]
            verify((int(s), tuple(map(int,loss)), int(triples),dom) ==
                   (sparse,losses,wanted,str(domains)), row)
            completed[i].append((0,domains[0]))

    lines = (HERE/"tail.log").read_text().splitlines()
    verify("Six-site controls:" in lines[0], "missing selector controls")
    verify(any(line.startswith("VERIFIED witness=") for line in lines), "missing attainable control")
    pending = None
    for line in lines:
        if line.startswith("BEGIN case="):
            m=re.fullmatch(r"BEGIN case=(\d+) s=(\d+) losses=\(([\d, ]+)\) A=\[(\d+),(\d+)\)/(\d+)",line)
            verify(m is not None and pending is None,line)
            i,s,loss,lo,hi,n=m.groups()
            i,s,lo,hi,n=map(int,(i,s,lo,hi,n))
            pending=(i,lo,hi,n)
            if i:
                _,rs,ll,dd=cases[i-1]
                verify((s,tuple(map(int,loss.split(","))),n)==(rs,ll,dd[0]),line)
        elif line.startswith(("PASS case=","FOUND case=")):
            m=re.fullmatch(r"(PASS|FOUND) case=(\d+) A=\[(\d+),(\d+)\)/(\d+) triples=(\d+) individually_compatible=(\d+) seconds=[\d.]+",line)
            verify(m is not None,line)
            status,i,lo,hi,n,triples,_=m.groups()
            i,lo,hi,n,triples=map(int,(i,lo,hi,n,triples))
            verify(pending==(i,lo,hi,n) and 0<=lo<hi<=n,line)
            pending=None
            if i:
                domains=cases[i-1][3]
                verify(status=="PASS" and triples==(hi-lo)*domains[1]*domains[2],line)
                completed[i].append((lo,hi))
            else:
                verify(status=="FOUND","positive control failed")
    verify(pending is None,"interrupted tail shard")
    for i,spans in completed.items():
        next_start=0
        for first,stop in sorted(spans):
            verify(first==next_start,f"gap or overlap in case {i}")
            next_start=stop
        verify(next_start==cases[i-1][3][0],f"unfinished case {i}")
    total=sum(row[0] for row in cases)
    verify(total==28_677_940_714,"triple count")
    print(f"Verified 40 complete cases, 80 occupancies before reflection, {total:,} dense triples.")


if __name__ == "__main__":
    main()
