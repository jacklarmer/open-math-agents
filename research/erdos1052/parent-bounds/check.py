"""Exact check of two conditional simple-chain beta improvements in the H2 leaf."""
from fractions import Fraction as Q
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))


def clean_multiplier(m):
    return m % 2 == 0 and all(m % d for d in range(3,223,2) if prime(d))


def check_parent(q, special, cutoff):
    small = [q*m-1 for m in range(1,446) if clean_multiplier(m) and
             q*m < cutoff and (q*m-1)%3 == 1 and prime(q*m-1)]
    assert small == special, (q,small)
    print(f"q={q}, possible p with p+1 < {cutoff}: {small}")


def factor(q):
    return Q(q+1,q)


def cap(q):
    return Q(q+1,q-1)


if __name__=="__main__":
    for q,k in [(63463,31731),(131071,17)]:
        assert prime(q) and k%2==1 and pow(2,k,q)==1
    for q,special,cutoff in ((131071,[4194271],128*131071),(4194271,[],8*4194271),
                             (524287,[1048573],8*524287),(1048573,[],446*1048573)):
        check_parent(q,special,cutoff)
    t131=factor(4194271)*cap(8*4194271-1)
    t524=factor(1048573)*cap(446*1048573-1)
    assert cap(128*131071-1) < t131 < cap(4194271)
    assert cap(8*524287-1) < t524 < cap(1048573)
    roots=(3,5,19,607,7,223,31,3967,7933,63463,131071,524287)
    rest=prod(factor(q) for q in roots)*Q(2**48+1,2**48)*Q(16931658,16931656)
    rest*=Q(6220362,6220360)*Q(1770236922,1770236920)*Q(536870912,536870911)
    rest*=1+Q(1,125000*5000)
    old=rest*cap(4194271)*cap(1048573)
    new=rest*t131*t524
    critical=1-new/2
    assert critical == Q(18601142530070714119777725209064045353020041131,
                         416096235067300612561619700335712141581451904296875)
    base=Q(25000,18749*24999)
    print("old critical D =",1-old/2)
    print("new critical D =",critical,"approximately",float(critical))
    print("gain =", (old-new)/2, "approximately",float((old-new)/2))
    print("residual discount needed =",base-critical,"approximately",float(base-critical))
    print("new master at the uncorrected D =",new/(1-base),"approximately",float(new/(1-base)))
