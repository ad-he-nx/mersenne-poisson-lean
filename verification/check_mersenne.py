#!/usr/bin/env python3
"""Exact numerical bounds and integer window checks. Python 3, no dependencies."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O so that all proof checks are enabled.")

# log(x) > 2(x-1)/(x+1) for x>1; the derivative of the
# difference is (x-1)^2/(x*(x+1)^2).
def lower(x):
    assert x>1
    return 2*(x-1)/(x+1)
lo=lower(Q(15,11))
assert lo==Q(4,13)
separation=Q(11,15)*lo**3/6
assert separation>Q(1,300)
assert 2*15<31<=32<3*11
assert 2*32<2**11
print("Lower bound using the atom at three:",separation)

# All endpoints used for the explicit logarithmic-weight observable.
beta=Q(2,5)
eta=Q(1,40)
lo=Q(1,3)
hi=beta
tail=2*eta
assert 0<eta<lo<hi==beta
assert 1-beta<Q(5,8)<2*lo==Q(2,3)<2*hi+tail==Q(17,20)<Q(9,10)<1
# For x >= 1, integrate 1/t >= 1/x on [1,x] to get log x >= 1-1/x.
log_lower=1-lo/hi
assert hi/lo==Q(6,5) and log_lower==Q(1,6)
mass=eta/beta*log_lower**2/2*(1-eta/tail)
assert mass==Q(1,2304)>Q(1,2500)
print("Lower bound for the mass test:",mass)

# Direct checks on small prime exponents. These are supplementary to
# the argument for every integer m and are not estimates of densities.
def prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))
def prime_factors(n):
    r=[]
    k=2
    while k*k<=n:
        if n%k==0:
            r.append(k)
            while n%k==0:
                n//=k
        k+=1 if k==2 else 2
    if n>1:
        r.append(n)
    return r
factors={p:prime_factors(2**p-1) for p in range(3,44) if prime(p)}
for p,fs in factors.items():
    assert all(prime(q) and (q-1)%(2*p)==0 for q in fs)
for X in range(10,40):
    for p,fs in factors.items():
        if 10*X<=10*p<=11*X:
            A=isqrt(X)
            small=[q for q in fs if A<=q<=5*X//2]
            big=[q for q in fs if A<=q<=3*X]
            assert small==big and set(small)<={2*p+1}
for m in range(1,80):
    A=2**(11*m)
    B=2**(15*m)
    assert 2*32*m<A<B
    assert B*B<2**(31*m)-1 and A**3>2**(32*m)-1
print("All factor-window checks passed.")
