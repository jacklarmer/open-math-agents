"""Construct a signed difference labeling of C4 plus any three odd directed cycles."""
from itertools import combinations_with_replacement
import json
from pathlib import Path

SEED_FILE = Path(__file__).with_name("three_odd_small.json")
CORE = {9: (0,8,2,6,4,1,7,3,5), 11: (0,10,1,5,2,9,4,7,3,8,6)}

def differences(cycles):
    return [y-x for c in cycles for x,y in zip(c, c[1:]+c[:1])]

def verify(cycles, lengths):
    labels=[x for c in cycles for x in c]
    diffs=differences(cycles)
    assert sorted(map(len,cycles))==sorted(lengths)
    assert sorted(labels)==list(range(sum(lengths)))
    assert len(set(diffs))==len(labels)

def insert(cycle, endpoints, inside):
    """Insert a path, reversing it when the marked edge has the other orientation."""
    a,b=endpoints
    for i,x in enumerate(cycle):
        y=cycle[(i+1)%len(cycle)]
        if (x,y)==(a,b):
            return cycle[:i+1]+tuple(inside)+cycle[i+1:]
        if (x,y)==(b,a):
            return cycle[:i+1]+tuple(reversed(inside))+cycle[i+1:]
    raise ValueError("the marked arc is missing")

def core(n):
    """Single odd cycle with a marked extreme arc and no signed unit differences."""
    c=CORE[9 if n%4==1 else 11]
    while len(c)<n:
        size=len(c)
        shifted=tuple(x+2 for x in c)
        c=insert(shifted,(2,size+1),(size+2,1,size+3,0))
    return c

def lengthen(cycles, target, length):
    """Grow a cycle whose marked unit edge initially uses the two highest labels."""
    high=True
    while len(cycles[target])<length:
        size=sum(map(len,cycles))
        if high:
            cycles=[tuple(x+2 for x in c) for c in cycles]
            cycles[target]=insert(cycles[target],(size,size+1),(0,1))
        else:
            cycles[target]=insert(cycles[target],(0,1),(size,size+1))
        high=not high
    return cycles

def construct(odds):
    if len(odds)!=3 or any(x<3 or x%2==0 for x in odds):
        raise ValueError("three odd cycle lengths of at least three are required")
    a,b,n=sorted(odds)
    if n<9:
        table=json.loads(SEED_FILE.read_text(encoding="utf8"))
        return [tuple(c) for c in table[",".join(map(str,(a,b,n)))]]
    c=core(n)
    assert not {-1,1}.intersection(differences([c]))
    two=[tuple(x+1 for x in c),(0,n+1,n+2)]
    two=lengthen(two,1,b)
    assert -1 not in differences(two)
    size=n+b
    circles=[tuple(x+3 for x in c) for c in two]
    circles += [tuple(reversed((0,size+3,2,size+4))),tuple(reversed((1,size+5,size+6)))]
    return lengthen(circles,3,a)

if __name__=="__main__":
    cases=0
    for odds in combinations_with_replacement(range(3,50,2),3):
        verify(construct(odds),(4,*odds))
        cases+=1
    for odds in [(3,17,101),(19,103,105),(101,101,101),(3,3,1001)]:
        verify(construct(odds),(4,*odds))
        cases+=1
    print(f"Verified {cases} concrete constructions including repeated odd lengths.")
