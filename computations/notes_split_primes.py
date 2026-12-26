"""Research notes, section 3.3: how often primorial splits are prime (Problem 3.4).

For k = 1 .. K (K = 20) tests every split S_k(d) = d + P_k/d with d < sqrt(P_k): 2^(k-1) values,
2^20 - 1 = 1,048,575 in all (page: 1,048,575, with 524,288 at k = 20).
Primality: Miller-Rabin with the first 13 prime bases, deterministic below 3.317 * 10^24
(Sorenson and Webster); above that bound (k >= 19, part of the splits) the result is probable-prime.
Prediction (one natural reading of the page's description; the page does not give its formula):
  plain:     sum over d of  1/log S  *  prod_{q | P_k} q/(q-1)
  corrected: plain  *  prod_{q not dividing P_k, q < Y} (1 - w(q)/q) / (1 - 1/q),
             w(q) = number of d mod q with d^2 = -P_k (mod q).
Page: plain ratio between 0.91 and 1.15; corrected within about 1% of 1 for k = 8 .. 20,
for example 0.995 at k = 10 and 0.992 at k = 20.
"""
import sys, time
from math import gcd, isqrt, log
t0 = time.time()
K = int(sys.argv[1]) if len(sys.argv) > 1 else 20
Y = 200000
sv = bytearray([1]) * (Y + 1); sv[0] = sv[1] = 0
for i in range(2, isqrt(Y) + 1):
    if sv[i]:
        sv[i * i::i] = bytes(len(range(i * i, Y + 1, i)))
pr = [p for p in range(2, Y + 1) if sv[p]]
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
def is_prime(n):
    if n < 2:
        return False
    for p in BASES:
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2; r += 1
    for a in BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True
SMALLPROD = 1
for p in pr[:400]:
    SMALLPROD *= p
total = 0
ok = True
P = 1
print(" k  splits  prime  plain_ratio  corrected_ratio")
for k in range(1, K + 1):
    P *= pr[k - 1]
    divs = [1]
    for p in pr[:k]:
        divs += [d * p for d in divs]
    vals = [d + P // d for d in divs if d * d < P]
    total += len(vals)
    ok &= len(vals) == 2 ** (k - 1)
    cnt = 0
    for v in vals:
        if v <= pr[399]:
            cnt += sv[v] if v <= Y else is_prime(v)
        elif gcd(v, SMALLPROD) == 1 and is_prime(v):
            cnt += 1
    base = sum(1 / log(v) for v in vals)
    for q in pr[:k]:
        base *= q / (q - 1)
    corr = 1.0
    for q in pr[k:]:
        r = (-P) % q
        w = 1 + (pow(r, (q - 1) // 2, q) == 1) if q > 2 and r else (1 if r == 0 else 2)
        if q > 2 and r and pow(r, (q - 1) // 2, q) == q - 1:
            w = 0
        corr *= (1 - w / q) / (1 - 1 / q)
    print(f"{k:2d} {len(vals):7d} {cnt:6d}  {cnt / base:10.3f}  {cnt / (base * corr):10.3f}")
print(f"total splits tested for k = 1 .. {K}: {total} (page 1,048,575); every k has a prime split: see column")
ok &= K < 20 or total == 1048575
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
