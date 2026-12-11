"""Two independent enumerations on each formally determined triple modulo 420."""
from functools import reduce
from itertools import combinations
import json
from math import gcd
from operator import or_
from pathlib import Path
from time import monotonic

N=420
ALL=(1<<N)-1
seeds=[(0, 5, 12), (0, 5, 26), (0, 5, 54), (0, 5, 68), (0, 5, 82), (0, 5, 124), (0, 15, 8), (0, 15, 22), (0, 15, 36), (0, 15, 78)]

def rotate(mask,d):
    d%=N
    return ((mask<<d)&ALL)|(mask>>(N-d))

def signed(seed,size=9):
    adj=[sum(1<<y for y in range(N) if gcd(y-x,140)>1) for x in range(N)]
    def append(rows,x):
        new=1
        for a,_ in rows:
            d=(a-x)%N
            if (new>>d)&1:
                return None
            new |= rotate(new,d)|rotate(new,-d)
        return [(a,m|rotate(m,x-a)|rotate(m,a-x)) for a,m in rows]+[(x,new)]
    def cover(rows):
        return reduce(or_,(rotate(m,a) for a,m in rows),0)
    found=set()
    def visit(rows,pool):
        if len(rows)==size:
            found.add(tuple(sorted(a for a,_ in rows)))
            return
        while pool.bit_count() >= size-len(rows):
            bit=pool&-pool
            pool^=bit
            x=bit.bit_length()-1
            more=append(rows,x)
            if more is not None:
                visit(more,pool & adj[x] & ~cover(more))
    rows=[]
    for x in seed:
        rows=append(rows,x)
    pool=ALL
    for x in seed:
        pool &= adj[x]
    visit(rows,pool & ~cover(rows))
    return found

def positive(seed,size=9):
    # Independent CRT-based color test. Store the actual positive sums at every old anchor.
    def shared(x,y):
        return any((x-y)%p == 0 for p in (2,5,7))
    def moved(bits,d):
        k=d%420
        return (bits>>(420-k)) | ((bits<<k) % (1<<420))
    def new_anchor(points,x):
        mask=1
        for y in points:
            add=moved(mask,y-x)
            if add & mask:
                return 0
            mask |= add
        return mask
    found=set()
    def visit(points,masks,pool):
        if len(points)==size:
            found.add(tuple(sorted(points)))
            return
        for i,x in enumerate(pool):
            if len(pool)-i<size-len(points):
                break
            updated=[]
            for a,mask in zip(points,masks):
                more=moved(mask,x-a)
                if more&mask:
                    break
                updated.append(mask|more)
            else:
                anchor=new_anchor(points,x)
                if anchor:
                    visit(points+(x,),updated+[anchor],
                          [y for y in pool[i+1:] if shared(x,y)])
    visit(seed,[new_anchor([y for y in seed if y!=x],x) for x in seed],
          [x for x in range(N) if x not in seed and all(shared(x,y) for y in seed)])
    return found

if __name__=='__main__':
    rows=[]
    for seed in seeds:
        start=monotonic()
        a=signed(seed)
        middle=monotonic()
        b=positive(seed)
        assert a==b
        for A in a:
            for x in A:
                points=[y-x for y in A if y!=x]
                assert len({sum(s)%N for k in range(9) for s in combinations(points,k)})==256
        rows.append({'seed':seed,'nineSets':len(a),'examples':sorted(a)[:2],
                     'signedSeconds':round(middle-start,3),'positiveSeconds':round(monotonic()-middle,3)})
        print(rows[-1],flush=True)
    Path(__file__).with_name('ten-searches.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
