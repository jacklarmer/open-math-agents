"""Run one single-threaded marked-pair branch and independently audit positive leaves."""
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import argparse
import json
import subprocess
from time import monotonic

HERE=Path(__file__).resolve().parent
M=420

def verify(points):
    assert len(points)==len(set(points)) and 0 in points
    assert all(gcd(x-y,M)>1 for x,y in combinations(points,2))
    for a in points:
        diffs=[x-a for x in points if x!=a]
        vals=[sum(subset)%M for size in range(len(diffs)+1) for subset in combinations(diffs,size)]
        assert len(set(vals))==len(vals)
    return gcd(M,*points)==1

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('g',type=int,nargs='+')
    ap.add_argument('--earliest',type=int,default=1)
    args=ap.parse_args()
    for g in args.g:
        start=monotonic()
        proc=subprocess.run([str(HERE/'pivots.exe'),str(g),str(args.earliest)],capture_output=True,check=True,timeout=100)
        lines=proc.stdout.decode('ascii').splitlines()
        result=json.loads(lines[-1]); witnesses=[list(map(int,l.split()[1:])) for l in lines[:-1]]
        assert all(l.startswith('witness ') for l in lines[:-1]) and len(witnesses)==result['kept'][-1]
        assert all(g in pts and verify(pts) for pts in witnesses)
        if result['example8'][1]: result['example8Generates']=verify(result['example8'])
        result.update(modulus=M,cardinality=9,witnesses=witnesses,seconds=round(monotonic()-start,3),
                      operatingMode='Each ninth extension is tested; intermediate prefix counts omit choices without adequate lookahead.',
                      recordedUtc=datetime.now(timezone.utc).isoformat(),
                      sourceSHA256=sha256((HERE/'pivots.c').read_bytes()).hexdigest())
        (HERE/f'pivot-{g}-{args.earliest}.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
        print(g,'initial',result['initial'],'ninth-tests',result['tried'][-1],'survivors',len(witnesses),'seconds',result['seconds'],flush=True)
        if witnesses: print('first',witnesses[0],flush=True)

if __name__=='__main__': main()
