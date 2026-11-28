"""Keep the transitive hint dependencies of the final empty clause in a text RUP trace."""

import argparse
import gzip
import mmap
from pathlib import Path


def trim(cnf, trace, dest):
    with cnf.open("rb") as file:
        originals = next(int(line.split()[3]) for line in file if line.startswith(b"p cnf "))
    with trace.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as data:
        end = len(data)
        needed = set()
        while end:
            if data[end-1] == 10:
                end -= 1
            start = data.rfind(b"\n",0,end)+1
            line = data[start:end]
            end = start
            head = line.split(None,2)
            if len(head) < 2 or head[1] == b"d":
                continue
            idx = int(head[0])
            if not needed:
                if head[1] != b"0":
                    raise ValueError("final addition is not empty")
                needed.add(idx)
            if idx not in needed:
                continue
            rest = list(map(int,line.split()))
            pos = rest.index(0,1)+1
            for hint in rest[pos:-1]:
                if hint < 1:
                    raise ValueError("expected positive hints")
                if hint > originals:
                    needed.add(hint)
        data.seek(0)
        mapping = {}
        count = hints = 0
        with dest.open("wb") as output:
            for line in iter(data.readline,b""):
                head = line.split(None,2)
                if len(head) < 2 or head[1] == b"d" or int(head[0]) not in needed:
                    continue
                entries = list(map(int,line.split()))
                split = entries.index(0,1)+1
                idx = entries[0]
                count += 1
                mapping[idx] = originals+count
                row = [mapping[idx], *entries[1:split]]
                for hint in entries[split:-1]:
                    row.append(hint if hint <= originals else mapping[hint])
                    hints += 1
                output.write((" ".join(map(str, [*row,0]))+"\n").encode())
        if count != len(needed):
            raise ValueError("missing transitive hint")
    with dest.open("rb") as src, dest.with_suffix(".lrat.gz").open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=6, mtime=0) as gz:
            while chunk := src.read(1024**2):
                gz.write(chunk)
    print(f"Retained {count} additions and {hints} hints.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cnf","trace","dest"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    trim(args.cnf,args.trace,args.dest)
