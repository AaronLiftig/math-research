"""Research notes, section 4: consecutive-power differences, layer identities, the remnant framework.

  - Problem 4.1, k = 3: (n+1)^3 - n^3 = 3n^2 + 3n + 1 is never a perfect r-th power, r >= 3, n < N
    (page: none for n < 10^6); r = 2 solutions (page: n = 7, 104, 1455, ...);
  - Problem 4.1, k = 4 and 5, small n, for comparison;
  - exact identities: 2^3 + 3^4 = 89 and its lift; 5^4 + 7^3 = 11^2 * 2^3 and its lift to z = 5;
    Example 4.7; 1250^3 + 1250^3 = 250^4; Family A 3^(3j) + (2*3^j)^3 = 3^(3j+2); Family B examples;
    T5's identity 7^3 + 13^2 = 8^3;
  - Rules 1 and 2 on every a^x + b^y with 1 <= a, b <= 60 coprime, 2 <= x, y <= 12, gcd(x, y) >= 2,
    that is a prime power p^e (Rule 1: gcd(x, y) a power of 2 unless 1 + 1 = 2 or 1 + 8 = 9; Rule 2: if gcd(x, y)
    = 2^j >= 2 and p is odd then p = 1 mod 2^(j+1)). The page's counts 9,904 and 3,429 have no
    stated range and are not reproduced.
"""
import sys, time
from math import gcd, isqrt
t0 = time.time()
ok = True

def iroot(n, r):
    x = int(round(n ** (1.0 / r)))
    while x ** r > n:
        x -= 1
    while (x + 1) ** r <= n:
        x += 1
    return x

N = 10**6
exps = [3, 4, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
hits = []
sq = []
for n in range(1, N):
    v = 3 * n * n + 3 * n + 1
    r_ = isqrt(v)
    if r_ * r_ == v:
        sq.append(n)
    for r in exps:
        if 2 ** r > v:
            break
        y = iroot(v, r)
        if y ** r == v:
            hits.append((n, r, y))
print(f"Problem 4.1, k = 3, 1 <= n < {N}: solutions with r >= 3: {hits}; with r = 2: n = {sq}")
ok &= not hits and sq[:3] == [7, 104, 1455]
# Pell recurrence (n, y) -> (7n + 4y + 3, 12n + 7y + 6)
n_, y_ = 7, 13
fam = []
for _ in range(6):
    assert 3 * n_ * n_ + 3 * n_ + 1 == y_ * y_
    fam.append(n_)
    n_, y_ = 7 * n_ + 4 * y_ + 3, 12 * n_ + 7 * y_ + 6
print(f"Pell family n -> 7n + 4y + 3, y -> 12n + 7y + 6 from (7, 13): {fam}")
ok &= fam[:4] == [7, 104, 1455, 20272] and all(f in sq for f in fam if f < N)
for k in (4, 5):
    h = []
    for n in range(1, 20000):
        v = (n + 1) ** k - n ** k
        for r in [2] + exps:
            if 2 ** r > v:
                break
            y = iroot(v, r)
            if y ** r == v:
                h.append((n, r, y))
    print(f"Problem 4.1, k = {k}, n < 20000: perfect powers (r >= 2): {h}")

ids = {
    "2^3 + 3^4 = 89": 2**3 + 3**4 == 89,
    "(2*89^8)^3 + (3*89^6)^4 = (89^5)^5": (2 * 89**8)**3 + (3 * 89**6)**4 == (89**5)**5,
    "5^4 + 7^3 = 11^2 * 2^3": 5**4 + 7**3 == 11**2 * 2**3,
    "(5*2^3*11^12)^4 + (7*2^4*11^16)^3 = (2^3*11^10)^5":
        (5 * 2**3 * 11**12)**4 + (7 * 2**4 * 11**16)**3 == (2**3 * 11**10)**5,
    "Example 4.7": (2**28 * 3**10)**4 + (2**23 * 3**8)**5 == (2**16 * 3**6)**7,
    "1250^3 + 1250^3 = 250^4": 1250**3 + 1250**3 == 250**4 and 250 == 2 * 5**3,
    "Family A, j = 0..20": all(3**(3 * j) + (2 * 3**j)**3 == 3**(3 * j + 2) for j in range(21)),
    "7^4 + 7^3 = 14^3": 7**4 + 7**3 == 14**3,
    "19^4 + 38^3 = 57^3": 19**4 + 38**3 == 57**3,
    "7^3 + 13^2 = 8^3": 7**3 + 13**2 == 8**3,
}
g = gcd(gcd((2**28 * 3**10)**4, (2**23 * 3**8)**5), (2**16 * 3**6)**7)
ids["Example 4.7 reduces to 1 + 2^3 = 3^2"] = ((2**28 * 3**10)**4 // g, (2**23 * 3**8)**5 // g,
                                              (2**16 * 3**6)**7 // g) == (1, 8, 9)
g2 = gcd(1250**3, 250**4)
ids["1250 example has core 1 + 1 = 2"] = (1250**3 // g2, 250**4 // g2) == (1, 2)
for name, v in ids.items():
    print(f"identity {name}: {v}")
    ok &= v

# Rules 1 and 2 (exponents with gcd(x, y) >= 2; Rule 1 has nothing to say otherwise)
AB, XY = 60, 12
def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True
def prime_power(n):
    for e in range(1, n.bit_length() + 1):
        r = iroot(n, e) if e > 1 else n
        if r < 2:
            break
        if r ** e == n and is_prime(r):
            return (r, e)
    return None
c1 = c2 = 0
bad1, bad2 = [], []
for x in range(2, XY + 1):
    for y in range(2, XY + 1):
        d = gcd(x, y)
        if d < 2:
            continue
        for a in range(1, AB + 1):
            for b in range(1, AB + 1):
                if gcd(a, b) != 1:
                    continue
                v = a ** x + b ** y
                pe = prime_power(v)
                if not pe:
                    continue
                c1 += 1
                if d & (d - 1) and v not in (2, 9):
                    bad1.append((a, x, b, y, v))
                if not d & (d - 1) and pe[0] % 2:
                    c2 += 1
                    if (pe[0] - 1) % (2 * d):
                        bad2.append((a, x, b, y, v))
print(f"Rule 1: {c1} prime-power values a^x + b^y, 1 <= a, b <= {AB} coprime, 2 <= x, y <= {XY}, gcd(x, y) >= 2; exceptions: {bad1[:5]}")
print(f"Rule 2: {c2} of them with gcd(x, y) = 2^j >= 2 and p odd; exceptions: {bad2[:5]}")
ok &= not bad1 and not bad2
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
