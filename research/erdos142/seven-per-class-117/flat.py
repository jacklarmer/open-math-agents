"""Flat exhaustive scan with contiguous sparse-site rows and a packed feasibility table."""
import sys
from time import monotonic

import numpy as np
from numba import njit

import verify_base as base
from run_six import make_cases


@njit(inline="always")
def allowed(bits, value):
    return (bits[value >> 5] >> (value & 31)) & 1


@njit
def choose(bits, forbidden, sites, n, start, need, union, chosen):
    if need == 0:
        for d in range(1,6):
            if chosen & (chosen >> d) & (chosen >> (2*d)) & (chosen >> (3*d)) & (chosen >> (4*d)):
                return -1,-1
        return union,chosen
    for j in range(start,n-need+1):
        new=union | forbidden[j]
        if allowed(bits,new):
            f,selected=choose(bits,forbidden,sites,n,j+1,need-1,new,chosen|(1<<sites[j]))
            if f>=0:
                return f,selected
    return -1,-1


@njit
def scan(edges,A,B,C,bits,n,target):
    F=np.empty(24,np.int32)
    site=np.empty(24,np.int32)
    Z=np.empty(24,np.int32)
    qualifiers=0
    for ai,a in enumerate(A):
        for bi,b in enumerate(B):
            table=np.ascontiguousarray(base.forbidden_table(edges,a,b,n).transpose((1,2,0)))
            for ci,c in enumerate(C):
                c0,c1,c2=c&255,(c>>8)&255,(c>>16)&255
                initial,chosen,start,end,need=0,0,0,n,target
                if n==24:
                    initial=table[0,c0,0]|table[1,c1,0]|table[2,c2,0]|table[0,c0,23]|table[1,c1,23]|table[2,c2,23]
                    if not allowed(bits,initial):
                        continue
                    chosen,start,end,need=(1<<23)|1,1,23,target-2
                active=0
                for s in range(start,end):
                    f=table[0,c0,s]|table[1,c1,s]|table[2,c2,s]
                    F[s]=f
                    active+=allowed(bits,initial|f)
                if active<need:
                    continue
                qualifiers+=1
                count=0
                for s in range(start,end):
                    if allowed(bits,initial|F[s]):
                        site[count],Z[count]=s,F[s]
                        count+=1
                f,chosen=choose(bits,Z,site,count,0,need,initial,chosen)
                if f>=0:
                    return ai,bi,ci,f,chosen,qualifiers
    return -1,-1,-1,-1,-1,qualifiers


def run(index, start=0, end=None, control=False):
    _,s,losses,_=make_cases()[index-1]
    target=6
    if control:
        s,losses,target=2,(0,)*5,2
    dom={r:base.fiber_masks(n,base.CAPACITIES[r]-losses[r],r<2)
         for r,n in enumerate(base.LENGTHS) if r!=s}
    order=sorted(dom,key=lambda r:len(dom[r]))+[s]
    a,b,c,d=(dom[r] for r in order[:4])
    possible=base.possible_forbidden(d,base.LENGTHS[order[3]])
    bits=np.packbits(possible,bitorder="little").view("<u4")
    edges=np.array([[row[r] for r in order] for row in base.CROSSING],np.int64)
    end=len(a) if end is None else min(end,len(a))
    if not 0 <= start < end <= len(a):
        raise ValueError((start,end,len(a)))
    print(f"BEGIN case={index} s={s} losses={losses} A=[{start},{end})/{len(a)}",flush=True)
    t=monotonic()
    ai,bi,ci,f,selected,nq=scan(edges,a[start:end],b,c,bits,base.LENGTHS[s],target)
    if ai>=0:
        fourth=next(int(v) for v in d if not int(v)&f)
        fibers=dict(zip(order,map(int,(a[start+ai],b[bi],c[ci],fourth,selected))))
        witness=sum(1<<x for x in range(117) if (fibers[x%5]>>(x//5))&1)
        base.validate_mask(witness,target+sum(base.CAPACITIES[r]-losses[r] for r in dom))
        print(f"VERIFIED witness={witness:#x}",flush=True)
    elif control:
        raise RuntimeError("control failed")
    print(f"{'FOUND' if ai>=0 else 'PASS'} case={index} A=[{start},{end})/{len(a)} "
          f"triples={(end-start)*len(b)*len(c)} individually_compatible={nq} seconds={monotonic()-t:.3f}",flush=True)
    return ai>=0


if __name__=="__main__":
    base.numba.set_num_threads(1)
    bits=np.array([1],np.uint32)
    empty=np.zeros(6,np.int32)
    for sites,need,initial,expected in [
        ([1,2,3,5],4,(1<<23)|1,True),
        ([1,2,3,4],4,(1<<23)|1,False),
        ([0,1,2,4,6,9],6,0,True),
        ([0,2,4,6,8,9],6,0,False)]:
        f,_=choose(bits,empty,np.array(sites,np.int32),len(sites),0,need,0,initial)
        base.require((f>=0)==expected,"six-site selector control failed")
    print("Six-site controls: short and endpoint-constrained long classes passed positive and negative examples.",flush=True)
    run(0,control=True)
    for arg in sys.argv[1:]:
        if run(*map(int,arg.split(":"))):
            break
