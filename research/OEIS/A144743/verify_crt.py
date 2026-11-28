"""Independent CRT exclusion for the n = 8 case of A144743."""
from functools import cache
from math import gcd, prod, isqrt
from pathlib import Path
import json


def require(test, detail):
    if not test:
        raise ValueError(detail)


data = json.loads(Path(__file__).with_name("crt-primes.json").read_text())


@cache
def prove_prime(p):
    if p == 2:
        return
    require(p > 2, "Bad candidate prime")
    g, factors = data["pratt"][str(p)]
    require(all(2 <= q < p and e > 0 for q,e in factors), "Bad Pratt descent")
    require(prod(q**e for q,e in factors) == p-1, "Wrong factorization")
    require(pow(g,p-1,p) == 1, "Fermat congruence failed")
    for q,_ in factors:
        prove_prime(q)
        require(gcd(pow(g,(p-1)//q,p)-1,p) == 1, "Wrong multiplicative order")


A = 3
for _ in range(8):
    A = A*A-A-1
bound = isqrt((A**3-1)//2)
roots = [0]
modulus = 1
for p in data["primes"]:
    prove_prime(p)
    require(p > 2 and (A*A-1) % p == 0 and gcd(p,modulus)==1, "Bad CRT factor")
    inverse = pow(modulus,-1,p)
    roots = [r + modulus*((sign-r)*inverse % p)
             for r in roots for sign in (1,-1)]
    modulus *= p
require(modulus > bound, "The CRT modulus must exceed the entire search interval")
small = sorted(r for r in roots if r <= bound)
solutions = []
for s in small:
    quotient, remainder = divmod(s*s-1,A*A-1)
    if remainder:
        continue
    c = isqrt(1+quotient)
    if c*c == 1+quotient and 2 <= c and 2*c*c <= A:
        solutions.append((c,s))
require(not solutions, f"Forbidden short partner: {solutions}")
print(f"Index 8: {len(data['primes'])} certified primes, {len(roots)} CRT residues; "
      f"{len(small)} in the allowed interval, no forbidden partner.")
