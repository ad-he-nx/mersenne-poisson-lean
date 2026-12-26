#!/usr/bin/env python3
"""Independent test by an ordinary integer sieve and a different logarithm series."""
from pathlib import Path
from fractions import Fraction as R
from math import gcd, prod
import re
from collections import Counter

def logbounds(num,den):
    u = R(num-den,num)
    # log(num/den)=sum_{j>=1} u^j/j
    s, v = R(0), u
    for j in range(1,221):
        s += v/j
        v *= u
    return s,s+v/(221*(1-u))

def probability(name):
    if name=='six':
        l,h = logbounds(6,5)
        return (1-5*h)/162,(1-5*l)/162
    if name=='three':
        a,b,r = 36,25,2
    else:
        r=int(name[3:])
        a,b=r+1,2
    l,h=logbounds(a,b)
    def f(t):
        v=R(1)
        for i in range(r,0,-1):
            v=1+t*v/i
        return 1-R(b,a)*v
    return f(h),f(l)

def wheel(z,modulus,k,t,c,expected):
    primes = [2,3,5,7,11,13,17,19,23]
    P = prod(q for q in primes if q<=z)
    assert P==2*modulus
    # Sieve all integers (both parities) up to P in blocks. Close the cycle at P+1.
    last, largest, start = 1,0,0
    hist=Counter()
    unit = 1<<20
    for a in range(2,P+2,unit):
        b=min(a+unit,P+2)
        block = bytearray(b-a)
        for q in primes:
            if q>z: break
            j=(-a)%q
            block[j::q]=b'\x01'*len(range(j,b-a,q))
        for m in re.finditer(b'\x00',block):
            v=a+m.start()
            d=v-last
            assert d%2==0
            hist[d//2]+=1
            if d>largest:
                start, largest = last,d
            last=v
    assert last==P+1 and start==t and largest==2*(k+1)
    assert sorted(hist.items())==[(i,x) for i,x in enumerate(expected,1) if x]
    assert len(expected)==k+1
    assert 0<c<modulus and t*c%modulus==1
    assert all(gcd(2*i*c+1,modulus)>1 for i in range(1,k+1))
    assert gcd(2*(k+1)*c+1,modulus)==1

def main():
    data=Path(__file__).with_name('certificate.txt').read_text(encoding="ascii").splitlines()
    labels=['six','three']+['cap'+str(j) for j in range(2,9)]
    assert len(data)==len(labels)+8
    for name,row in zip(labels,data[:len(labels)]):
        key,low,high=row.split()
        assert name==key and int(high)-int(low)==1
        lo,hi=probability(name)
        assert int(low)<10**10*lo<10**10*hi<int(high)
    for z,row in zip([3,5,7,11,13,17,19,23],data[len(labels):]):
        key, *vals=row.split()
        q,Q,k,t,c,*expected=map(int,vals)
        assert key=='wheel' and z==q
        wheel(q,Q,k,t,c,expected)
    print("PASS: rational series and segmented integer sieve agree with certificate.")
if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    main()
