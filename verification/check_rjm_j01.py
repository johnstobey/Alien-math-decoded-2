#!/usr/bin/env python3
"""Independent finite reference checks, not a Lean compilation receipt."""
from itertools import product
from math import gcd
from collections import Counter
import json

counts = Counter()
def check(name, condition):
    if not condition:
        raise AssertionError(name)
    counts[name] += 1

K = range(12)
G = list(product((1, 5, 7, 11), K))
def apply(g, x, n=12): return (g[0]*x + g[1]) % n
def frame(g):
    a,b = g
    return b, (1 if a % 4 == 1 else -1), (1 if a % 3 == 1 else -1)
def from_frame(f):
    b,s,t=f
    return (9*s+4*t)%12,b
def tri(k): return {(k+4*i)%12 for i in range(3)}
def sq(k): return {(k+3*i)%12 for i in range(4)}
check('distinct affine permutations',len({tuple(apply(g,x) for x in K) for g in G})==48)
check('distinct oriented frames',len({frame(g) for g in G})==48)
for k in K:
    check('CRT reconstruction',(9*(k%4)+4*(k%3))%12==k)
    check('triangle-square intersection',tri(k)&sq(k)=={k})
for g in G:
    a,b=g
    check('frame roundtrip',from_frame(frame(g))==g)
    check('three-point reconstruction',((apply(g,4)-apply(g,3))%12,apply(g,0))==g)
    for k in K:
        check('paired orbit preservation',{apply(g,x) for x in tri(k)}==tri(apply(g,k)) and {apply(g,x) for x in sq(k)}==sq(apply(g,k)))
        check('antipodal commutation',apply(g,(k+6)%12)==(apply(g,k)+6)%12)
    for h in G:
        c,d=h
        gh=(a*c%12,(a*d+b)%12)
        for k in K: check('affine composition',apply(gh,k)==apply(g,apply(h,k)))
    def act(mask):
        return sum(1<<j for j in {apply(g,i)%6 for i in range(6) if mask>>i&1})
    masks=[act(c) for c in range(64)]
    for c in range(64):
        full={k for k in K if c>>(k%6)&1}
        target={apply(g,k) for k in full}
        check('affine mask closure',target=={(k+6)%12 for k in target} and target=={k for k in K if masks[c]>>(k%6)&1})
        for d in range(64): check('mask intersection equivariance',masks[c&d]==masks[c]&masks[d])

def encode(s):
    k,aw,fe=s
    e=k%4
    return k%3,(e%2,e//2),aw|(fe<<6)
def decode(q):
    m,(b0,b1),bits=q
    return (9*(b0+2*b1)+4*m)%12,bits&63,bits>>6
for s in product(K,range(64),range(64)):
    check('decodeKeyMask_encodeKeyMask',decode(encode(s))==s)
for m,b0,b1,v in product(range(3),range(2),range(2),range(4096)):
    q=m,(b0,b1),v
    check('encodeKeyMask_decodeKeyMask',encode(decode(q))==q)
for n in (1,2,3):
    N=12**n; E=3**n; M=4**n
    E*=pow(E,-1,M); M*=pow(M,-1,3**n)
    check('CRT idempotents',E%4**n==1 and E%3**n==0 and M%4**n==0 and M%3**n==1 and (E+M)%N==1)
    for x in range(N): check('recursive CRT reconstruction',(E*(x%4**n)+M*(x%3**n))%N==x)
    check('local orbit order',N//gcd(N,N//3)==3 and N//gcd(N,N//4)==4)
    units=[a for a in range(N) if gcd(a,N)==1]
    check('recursive affine cardinality',N*len(units)==48*144**(n-1))
    if n>1:
        old=N//12
        fibers=Counter((a%old,b%old) for a in units for b in range(N))
        check('lift fiber census',len(fibers)==48*144**(n-2) and set(fibers.values())=={144})
for v,a in product((False,True),repeat=2):
    check('admission truth table',(v and a)==(v==True and a==True))
assert sum(counts.values()) == 328805
print(json.dumps({'status':'PASS','scope':'Python finite reference checks only; no Lean compilation', 'checks':dict(counts),'total':sum(counts.values()),'failures':0},indent=2))
