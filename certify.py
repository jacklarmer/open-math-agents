"""Certify complete divisor-count fibers with an integer bound, using a prime sieve."""
from array import array
from math import isqrt, prod

cases = [(10,9,2,0),(8,22,3,0),(6,31,6,4),(9,31,8,0)]


def ceiling(exponents):
    d = prod(a+1 for a in exponents)
    # tau(t)^3 <= 64*t, so t=tau(c*t) <= d*tau(t) implies t^2 <= 64*d^3.
    return isqrt(64*d**3)


def divisors(limit):
    table = array('I', [1])*(limit+1)
    sieve = bytearray([1])*(limit+1)
    for p in range(2, limit+1):
        if not sieve[p]:
            continue
        if p*p <= limit:
            sieve[p*p:limit+1:p] = bytes((limit-p*p)//p+1)
        q, e = p, 1
        while q <= limit:
            for n in range(q, limit+1, q):
                table[n] = table[n]//e*(e+1)
            q *= p
            e += 1
    return table


def certify(cases):
    max_t = max(map(ceiling, cases))
    tau = divisors(max_t)
    for exps in cases:
        d = prod(a+1 for a in exps)
        vals = []
        bound = ceiling(exps)
        searched = min(bound, d*max(tau[:bound+1]))
        for t in range(d, searched+1):
            if t > d*tau[t]:
                continue
            u = t
            factor = 1
            for p, a in zip((2,3,5,7), exps):
                e = 0
                while u%p==0:
                    u//=p
                    e+=1
                factor *= e+a+1
            if tau[u]*factor==t:
                vals.append(t)
        print(exps, prod(p**a for p,a in zip((2,3,5,7),exps)), len(vals), bound, searched, vals,flush=True)


if __name__=='__main__':
    certify(cases)
