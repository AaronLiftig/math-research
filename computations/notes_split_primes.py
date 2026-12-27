"""Research notes, section 3.3: how often primorial splits are prime (Problem 3.4).

For k = 1 .. K (K = 20) tests every split S_k(d) = d + P_k/d with d < sqrt(P_k): 2^(k-1) values,
2^20 - 1 = 1,048,575 in all (page: 1,048,575, with 524,288 at k = 20).
Primality: Miller-Rabin with the first 13 prime bases, deterministic below 3.317 * 10^24
(Sorenson and Webster); above that bound (k >= 19, part of the splits) the result is probable-prime.
Prediction used on the page:
  plain:     sum over d of  1/log S  *  prod_{q | P_k} q/(q-1)
  corrected: plain  *  prod_{q not dividing P_k, q <= Y} (1 - w(q)/q) / (1 - 1/q),
             w(q) = number of d mod q with d^2 = -P_k (mod q).
For k = 8 .. 20 the plain ratio is between about 0.91 and 1.15. The corrected
ratio is within about 2.5% of 1, and within about 1% for k = 13 .. 20.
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
CERTIFIED_BELOW = 3317 * 10**21  # Conservative rounding of the published bound.


def passes_prime_test(n):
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
print(" k  splits   prime  probable_only  plain_ratio  corrected_ratio")
for k in range(1, K + 1):
    P *= pr[k - 1]
    divs = [1]
    for p in pr[:k]:
        divs += [d * p for d in divs]
    vals = [d + P // d for d in divs if d * d < P]
    total += len(vals)
    ok &= len(vals) == 2 ** (k - 1)
    prime = probable = 0
    for v in vals:
        if v <= pr[399]:
            prime += sv[v]
        elif gcd(v, SMALLPROD) == 1 and passes_prime_test(v):
            if v < CERTIFIED_BELOW:
                prime += 1
            else:
                probable += 1
    base = sum(1 / log(v) for v in vals)
    for q in pr[:k]:
        base *= q / (q - 1)
    corr = 1.0
    for q in pr[k:]:
        # These q are odd and cannot divide P.
        w = 2 if pow((-P) % q, (q - 1) // 2, q) == 1 else 0
        corr *= (1 - w / q) / (1 - 1 / q)
    count = prime + probable
    print(f"{k:2d} {len(vals):7d} {prime:7d} {probable:14d}  {count / base:10.3f}  {count / (base * corr):10.3f}")
print(f"total splits tested for k = 1 .. {K}: {total}")
ok &= total == 2**K - 1
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
