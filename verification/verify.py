#!/usr/bin/env python3
"""Exact rational bounds and cyclic bit-set certificates. Python 3.10+."""
from fractions import Fraction as F
from math import factorial, prod, gcd
from pathlib import Path
import argparse

def log_interval(x):
    # All arguments satisfy x>1. Bound the omitted tail by a geometric series.
    u = (x - 1) / (x + 1)
    assert 0 < u < 1
    n = 36
    low = sum(2*u**(2*i+1)/(2*i+1) for i in range(n))
    return low, low + 2*u**(2*n+1)/((2*n+1)*(1-u*u))

def tail(x, k):
    lo, hi = log_interval(x)
    def f(t):
        return 1 - sum(t**j/factorial(j) for j in range(k+1))/x
    return f(hi), f(lo)

def scale(label, pair):
    a,b = pair
    assert 0 < a < b < 1
    m = 10**10
    l, h = (a*m).__floor__(), (b*m).__ceil__()
    assert h == l+1
    return f"{label} {l} {h}"

def probabilities():
    lo,hi = log_interval(F(6,5))
    d = (1-5*hi)/162, (1-5*lo)/162
    assert d[0] > F(1,2000)
    yield scale("six",d)
    d = tail(F(36,25),2)
    assert d[0] > F(3,500)
    yield scale("three",d)
    for k in range(2,9):
        d = tail(F(k+1,2),k)
        if k == 2:
            assert F(822,100000) < d[0] < d[1] < F(823,100000)
        else:
            assert d[1] < F(6,1000)
        yield scale(f"cap{k}",d)
    assert F(3,5)**10 < F(7,1000)

def gap_records(z):
    # On a circle of Q odd numbers, bit i represents the residue 2*i+1.
    primes = [d for d in range(3,z+1,2) if all(d%i for i in range(2,d))]
    Q = prod(primes)
    mask = (1 << Q)-1
    v = mask
    for d in primes:
        v &= ~((mask//((1<<d)-1)) << (d//2))
    assert v.bit_count() == prod(d-1 for d in primes)
    survivors = v
    hist = []
    step = 0
    while survivors:
        step += 1
        neighbor = (v >> step) | ((v & ((1<<step)-1)) << (Q-step))
        end = survivors & neighbor
        hist.append(end.bit_count())
        survivors ^= end
    # The last processed distance is maximal. Use its first starting position.
    t = 2*((end & -end).bit_length()-1)+1
    c = pow(t,-1,Q)
    assert sum(hist)==v.bit_count()
    assert sum((i+1)*v_i for i,v_i in enumerate(hist))==Q
    assert all(gcd(2*k*c+1,Q)>1 for k in range(1,step))
    assert gcd(2*step*c+1,Q)==1
    return ' '.join(map(str, ["wheel",z,Q,step-1,t,c,*hist]))

def content():
    lines = list(probabilities())
    lines.extend(gap_records(z) for z in (3,5,7,11,13,17,19,23))
    return '\n'.join(lines)+'\n'

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    p = argparse.ArgumentParser()
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    output = content()
    if args.check:
        assert output == Path(__file__).with_name("certificate.txt").read_text(encoding="ascii")
        print("PASS: 9 probability intervals and 8 complete gap distributions.")
    else:
        print(output,end="")

