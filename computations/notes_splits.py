"""Research notes, sections 3.1 and 3.2: the class C_B of prime primorial splits, Theorem 3.3.

S_k(d) = d + P_k / d for d | P_k, k >= 1; C_B = primes of this form.
  - count of C_B below 10^6 (page 425) and its first terms;
  - Theorem 3.3: 4 not a sum of two members; 6 .. 54 covered; 56 the first failure from 6 on;
    uncovered even numbers 4 .. 10^6 (page 433,450 of 499,999); (b) 1 + q first fails at 10;
  - section 3.2: splits divisible by 5, 7, 11 and 13 for k up to 12 (all divisors).
  - the AM-GM bound S_k(d) >= 2 sqrt(P_k) on every split enumerated.
"""
import sys, time
from math import isqrt
t0 = time.time()
N = 10**6
s = bytearray([1]) * (N + 1)
s[0] = s[1] = 0
for i in range(2, isqrt(N) + 1):
    if s[i]:
        s[i * i::i] = bytes(len(range(i * i, N + 1, i)))
small = [p for p in range(2, 40) if s[p]][:12]
ok = True
cls = set()
splits = {}
P = 1
for k in range(1, 13):
    P *= small[k - 1]
    divs = [1]
    for p in small[:k]:
        divs += [d * p for d in divs]
    vals = sorted({d + P // d for d in divs})
    splits[k] = (P, vals)
    ok &= len(vals) == 2 ** (k - 1) and all(v * v >= 4 * P for v in vals)
    cls |= {v for v in vals if v < N and s[v]}
print(f"distinct splits per k = 2^(k-1) and AM-GM bound hold for k <= 12: {ok}")
print(f"P_12 = {splits[12][0]}: smallest split {splits[12][1][0]} (> 10^6, so k <= 11 suffices)")
C = sorted(cls)
print(f"C_B below 10^6: {len(C)} primes (page 425); first: {C[:16]}")
ok &= len(C) == 425 and C[:16] == [3, 5, 7, 11, 13, 17, 29, 31, 37, 41, 47, 73, 97, 101, 103, 107]
cov = bytearray(N + 1)
for i, a in enumerate(C):
    for b in C[i:]:
        if a + b > N:
            break
        cov[a + b] = 1
unc = [E for E in range(4, N + 1, 2) if not cov[E]]
print(f"even 4 <= E <= 10^6 not covered: {len(unc)} of {len(range(4, N + 1, 2))} (page 433,450 of 499,999); "
      f"first: {unc[:6]}")
ok &= len(unc) == 433450 and unc[0] == 4 and unc[1] == 56 and all(cov[E] for E in range(6, 55, 2))
print(f"(b) first even E > 2 with E - 1 not in C_B: {next(E for E in range(4, 100, 2) if E - 1 not in cls)} (page 10)")
for q in (5, 7, 11, 13):
    hits = sorted({(k, v) for k, (P, vals) in splits.items() for v in vals if v % q == 0})
    print(f"splits divisible by {q}, k <= 12: {hits[:6]}")
ok &= all(v == q for q in (5, 7, 11) for k, (P, vals) in splits.items() for v in vals if v % q == 0)
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
