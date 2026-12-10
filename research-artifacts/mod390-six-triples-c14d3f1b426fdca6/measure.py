"""Benchmark the normalized pair and oriented triple search schedules."""
from collections import Counter
from functools import reduce
from math import gcd
from operator import and_,or_
from time import monotonic
import json
from pathlib import Path
import sys

N=390
full=(1<<N)-1

def rot(m,k):
    k %= N
    return (m<<k & full) | (m>>(N-k))

compat=sum(1<<x for x in range(N) if gcd(x,130)>1)
adj=[rot(compat,x) for x in range(N)]

def ext(m,k):
    return m|rot(m,k)|rot(m,-k)

def nextrows(rows,x):
    new=1
    for a,m in rows:
        d=(a-x)%N
        if (new>>d)&1: return None
        new=ext(new,d)
    return [(x,new)]+[(a,ext(m,x-a)) for a,m in rows]

def root(rows):
    return reduce(and_,[adj[a] for a,m in rows],full) & ~reduce(or_,[rot(m,a) for a,m in rows],0)

def seeds(g,third=None):
    m=ext(1,g)
    r=[(0,m),(g,m)]
    return nextrows(r,third) if third is not None else r

def search(g,third):
    counts=Counter()
    def go(rows,p):
        counts[len(rows)]+=1
        assert len(rows)<9
        while p:
            h=p&-p
            x=h.bit_length()-1
            p^=h
            r=nextrows(rows,x)
            if r is not None:
                pool=p & adj[x] & ~reduce(or_,(rot(m,a) for a,m in r),0)
                go(r,pool)
    r=seeds(g,third)
    then=monotonic()
    go(r,root(r))
    return {'g':g,'b':third,'pool':root(r).bit_count(),'nodes':dict(counts),'seconds':round(monotonic()-then,3)}

if __name__=='__main__':
    g=int(sys.argv[1]); b=int(sys.argv[2]) if len(sys.argv)>2 else None
    result=search(g,b)
    output=json.dumps(result,indent=2)+'\n'
    Path(__file__).with_name(f'cost-{g}-{b}.json').write_text(output,encoding='utf8')
    print(output)
