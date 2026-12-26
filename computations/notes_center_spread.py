"""Research notes, section 5.1: Proposition 5.1 and the minimal-distance heuristic.

  - Proposition 5.1 on every m <= M1 and every d with m - d, m + d both prime: the three
    conditions hold except in the stated exceptional cases (r | m and r | d only for d = 0, m = r;
    d = +-m (mod r) only when one of m -+ d equals r; m, d of opposite parity unless one is 2),
    for primes r <= 50;
  - the minimal distance d(m) = least d >= 0 with m - d and m + d prime, and the ratio
    d * S(m) / (ln m)^2 averaged over 10,000 consecutive m from 10^5 and 10,000 from 10^6
    (page: averages between 0.80 and 0.94; single values from 0 to above 8). The page does not
    say how S(m) is normalized; both S = 2 C_2 prod_{p | m, p > 2} (p-1)/(p-2) and the same
    without the factor 2 C_2 are reported.
"""
import sys, time
from math import log, isqrt
t0 = time.time()
M = 2 * 10**6 + 30000
s = bytearray([1]) * (M + 1); s[0] = s[1] = 0
for i in range(2, isqrt(M) + 1):
    if s[i]:
        s[i * i::i] = bytes(len(range(i * i, M + 1, i)))
ok = True
rs = [r for r in range(2, 51) if s[r]]
bad = 0
for m in range(2, 3001):
    for d in range(0, m):
        if s[m - d] and s[m + d]:
            for r in rs:
                if m % r == 0 and d % r == 0 and not (d == 0 and m == r):
                    bad += 1
                if m % r and (d - m) % r == 0 and m - d != r:
                    bad += 1
                if m % r and (d + m) % r == 0 and m + d != r:
                    bad += 1
            if (m - d) % 2 == 0 and m - d != 2 and m + d != 2:
                bad += 1
print(f"Proposition 5.1, 2 <= m <= 3000, primes r <= 50: violations {bad}")
ok &= bad == 0
C2 = 1.0
for p in range(3, 100000):
    if s[p]:
        C2 *= 1 - 1 / (p - 1) ** 2
def S(m):
    f, n, p = 1.0, m, 3
    while n % 2 == 0:
        n //= 2
    while p * p <= n:
        if n % p == 0:
            f *= (p - 1) / (p - 2)
            while n % p == 0:
                n //= p
        p += 2
    if n > 2:
        f *= (n - 1) / (n - 2)
    return f
for start in (10**5, 10**6):
    r1 = []; r2 = []
    for m in range(start, start + 10000):
        d = 0
        while not (s[m - d] and s[m + d]):
            d += 1
        r1.append(d * 2 * C2 * S(m) / log(m) ** 2)
        r2.append(d * S(m) / log(m) ** 2)
    print(f"m from {start}: mean ratio with 2C_2: {sum(r1) / len(r1):.3f} (max {max(r1):.2f}); "
          f"without 2C_2: {sum(r2) / len(r2):.3f} (max {max(r2):.2f}); min {min(r2):.2f}")
print(f"twin prime constant C_2 = {C2:.6f}")
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
