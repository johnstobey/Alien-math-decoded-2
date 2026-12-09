#!/usr/bin/env python3
"""
Independent finite reference check for RJM-J01 (Z/12Z affine frames, closed masks,
KeyMaskCodec). Written from the Corrected RJM-J01.md specification. This is a NEW
implementation, not the inherited check_rjm_j01.py (which is not in the package).
Run with: python3 -I check_rjm_j01.py
"""
from itertools import product

N = 12
K = range(N)
UNITS = [1, 5, 7, 11]
COUNTS = {}
FAILS = {}


def tally(group, ok):
    COUNTS[group] = COUNTS.get(group, 0) + 1
    if not ok:
        FAILS[group] = FAILS.get(group, 0) + 1


def aff(a, b, k):
    return (a * k + b) % N


def inv_param(a, b):
    # a is a unit, a*a = 1 (mod 12), so g^-1 = (a, -a*b)
    return (a, (-a * b) % N)


# Closed masks: C subset of K with k in C iff k+6 in C. Six bits, one per pair {i, i+6}.
def closed_mask_from_bits(bits):
    return frozenset(k for k in K if bits[k % 6])


CLOSED = [closed_mask_from_bits(bits) for bits in product([0, 1], repeat=6)]
assert len(CLOSED) == 64 and len(set(CLOSED)) == 64
for C in CLOSED:
    assert all(((k + 6) % N in C) == (k in C) for k in K)


def image(a, b, C):
    return frozenset(aff(a, b, k) for k in C)


AFFS = [(a, b) for a in UNITS for b in K]
assert len(AFFS) == 48

# 1. Affine composition: f_{a,b} o f_{c,d} = f_{ac, ad+b}, over units a, c and all b, d, k.
for a, c in product(UNITS, UNITS):
    for b, d, k in product(K, K, K):
        lhs = aff(a, b, aff(c, d, k))
        rhs = aff((a * c) % N, (a * d + b) % N, k)
        tally("affine composition", lhs == rhs)

# 2. Affine mask invariance: image of each closed mask under each affine map is closed,
#    and equals the pullback by the inverse map.
for a, b in AFFS:
    ia, ib = inv_param(a, b)
    for C in CLOSED:
        img = image(a, b, C)
        closed_ok = all(((k + 6) % N in img) == (k in img) for k in K)
        pull = frozenset(k for k in K if aff(ia, ib, k) in C)
        tally("affine mask invariance", closed_ok and img == pull)

# 3. Mask intersection equivariance: g[A & B] = g[A] & g[B].
for a, b in AFFS:
    for A, B in product(CLOSED, CLOSED):
        tally("mask intersection equivariance", image(a, b, A & B) == (image(a, b, A) & image(a, b, B)))

# 4. KeyMaskCodec. Carrier S = K x M x M, Coded Q = Fin3 x F2 x F2 x M x M.
def encode(k, aw, fe):
    e = k % 4
    m = k % 3
    b0 = e % 2
    b1 = e // 2
    return (m, b0, b1, aw, fe)


def decode(q):
    m, b0, b1, aw, fe = q
    e = b0 + 2 * b1
    k = (9 * e + 4 * m) % 12
    return (k, aw, fe)


S_ITEMS = list(product(K, CLOSED, CLOSED))
Q_ITEMS = list(product(range(3), (0, 1), (0, 1), CLOSED, CLOSED))
assert len(S_ITEMS) == 49152 and len(Q_ITEMS) == 49152

for s in S_ITEMS:
    tally("decodeKeyMask(encodeKeyMask(s)) = s", decode(encode(*s)) == s)
for q in Q_ITEMS:
    tally("encodeKeyMask(decodeKeyMask(q)) = q", encode(*decode(q)) == q)

# 5. Remaining structural checks (counted separately, not part of the inherited total).
# CRT reconstruction, unit sign reconstruction, frame round trips.
for a in UNITS:
    e4 = a % 4 == 1
    e3 = a % 3 == 1
    s4 = 1 if e4 else -1
    s3 = 1 if e3 else -1
    tally("unit sign reconstruction", (9 * s4 + 4 * s3) % N == a)
for k in K:
    tally("CRT reconstruction", (9 * (k % 4) + 4 * (k % 3)) % N == k)
for a, b in AFFS:
    e4 = a % 4 == 1
    e3 = a % 3 == 1
    s4 = 1 if e4 else -1
    s3 = 1 if e3 else -1
    a2 = (9 * s4 + 4 * s3) % N
    tally("frame roundtrip", a2 == a)
    f0, f3, f4 = aff(a, b, 0), aff(a, b, 3), aff(a, b, 4)
    tally("three-point reconstruction", (f4 - f3) % N == a and f0 == b)

# Summary
total = sum(COUNTS.values())
fails = sum(FAILS.values())
for g in COUNTS:
    print(f"{g:40s} checks={COUNTS[g]:>8d}  failures={FAILS.get(g, 0)}")
print(f"{'TOTAL':40s} checks={total:>8d}  failures={fails}")
print("RESULT:", "PASS" if fails == 0 else "FAIL")
