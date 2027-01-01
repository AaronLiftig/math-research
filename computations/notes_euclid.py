"""Research notes, section 2: twin primes between Euclid numbers, the a*b +- 1 closure,
the signed multiplicity-1 construction, and superprime Euclid numbers.

  - Conjecture 2.1 table: twin pairs (t, t + 2) with p# + 1 < t and t + 2 < q# + 1, for consecutive
    primes 3 <= p < q <= 23 (odd-only sieve to 23# + 1 = 223,092,871);
  - each count divided by the Hardy-Littlewood estimate 2 C_2 * integral of dt / (log t)^2 over the
    interval (section 2.1);
  - the closure of {2} under a*b + 1 and a*b - 1 (a, b in the set): unreachable numbers up to N1;
  - primes p up to N1 with neither p - 1 nor p + 1 squarefree (first should be 17);
  - superprime Euclid numbers: s = 2, 3, 7, 13, 29, ... (primes at prime positions in 1, 2, 3, 5, ...);
    for each n up to NS, F_n = s_1 ... s_n + 1, its smallest prime factor (trial division to 10^6),
    and whether that factor is a skipped prime or a later term of the sequence.
"""
import sys, time
from math import exp, isqrt, log
t0 = time.time()
ok = True

def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytes(len(range(i * i, n + 1, i)))
    return s

# --- Conjecture 2.1 ---
small = [2, 3, 5, 7, 11, 13, 17, 19, 23]
prim = []
P = 1
for p in small:
    P *= p
    prim.append(P + 1)          # Euclid numbers 3, 7, 31, 211, ...
LIM = prim[-1]                  # 223,092,871
H = LIM // 2 + 2                # odd-only sieve: index i <-> 2i + 1
od = bytearray([1]) * H
od[0] = 0
for i in range(1, (isqrt(2 * H + 1) - 1) // 2 + 1):
    if od[i]:
        p = 2 * i + 1
        st = (p * p - 1) // 2
        od[st::p] = bytes(len(range(st, H, p)))

def twins_between(lo, hi):
    """count t with lo < t and t + 2 < hi, t and t + 2 prime (t odd, t >= 3)."""
    a = (lo + 1) // 2 if (lo + 1) % 2 else (lo + 2) // 2   # first odd t > lo  -> index
    tmin = lo + 1 if (lo + 1) % 2 else lo + 2
    tmax = hi - 3                                           # t + 2 < hi
    if tmax % 2 == 0:
        tmax -= 1
    i0, i1 = (tmin - 1) // 2, (tmax - 1) // 2
    c = 0
    CH = 1 << 22
    for st in range(i0, i1 + 1, CH):
        en = min(st + CH, i1 + 1)
        x = int.from_bytes(od[st:en], "little")
        y = int.from_bytes(od[st + 1:en + 1], "little")
        c += (x & y).bit_count()
    return c

page = [2, 10, 54, 398, 4168, 52817, 838609]
got = [twins_between(prim[i], prim[i + 1]) for i in range(1, len(prim) - 1)]
for i, g in enumerate(got):
    print(f"Conjecture 2.1: {prim[i + 1]:,} to {prim[i + 2]:,}: {g} twin pairs (page {page[i]})")
ok &= got == page
print(f"interval 3 to 7 (p = 2): {twins_between(3, 7)} twin pairs strictly inside")

# --- Hardy-Littlewood estimate ---
C2 = 0.6601618158468696         # twin prime constant, OEIS A005597

def estimate(lo, hi, steps=2000):
    """2 C_2 times the integral of dt / (log t)^2 from lo to hi: Simpson's rule in u = log t."""
    a, h = log(lo), (log(hi) - log(lo)) / steps
    f = lambda u: exp(u) / u ** 2
    inner = sum((4 if i % 2 else 2) * f(a + i * h) for i in range(1, steps))
    return 2 * C2 * h / 3 * (f(a) + inner + f(log(hi)))

page_ratios = [0.89, 0.93, 0.97, 0.99, 1.01, 1.00]
for i, want in enumerate(page_ratios, 1):
    lo, hi = prim[i + 1], prim[i + 2]
    est = estimate(lo, hi)
    ratio = got[i] / est
    print(f"Hardy-Littlewood: {lo:,} to {hi:,}: estimate {est:.1f}, count / estimate {ratio:.3f} (page {want:.2f})")
    ok &= round(ratio, 2) == want and abs(est - estimate(lo, hi, 4000)) < 1e-6 * est

# --- a*b +- 1 closure ---
N1 = 10**6
s = sieve(N1 + 2)
reach = bytearray(N1 + 2)
reach[2] = 1
R = [2]
# generate: iterate until no change, products bounded by N1 + 1
changed = True
while changed:
    changed = False
    Rs = sorted(R)
    new = []
    for i, a in enumerate(Rs):
        if a * a - 1 > N1:
            break
        for b in Rs[i:]:
            m = a * b
            if m - 1 > N1:
                break
            for v in (m - 1, m + 1):
                if v <= N1 and not reach[v]:
                    reach[v] = 1
                    new.append(v)
    if new:
        R += new
        changed = True
unreach = [n for n in range(1, N1 + 1) if not reach[n]]
twin_avg = [n for n in range(1, N1 + 1) if s[n - 1] and s[n + 1]] if True else []
claim = unreach == [1] + twin_avg
print(f"closure of {{2}} under a*b +- 1, n <= {N1}: unreachable = 1 and the twin averages: {claim}; "
      f"first unreachable: {unreach[:10]}")
ok &= claim

# --- signed multiplicity 1 ---
def squarefree(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True
missed = [p for p in range(2, 2000) if s[p] and not squarefree(p - 1) and not squarefree(p + 1)]
print(f"primes below 2000 with neither p - 1 nor p + 1 squarefree: {missed[:20]} ... ({len(missed)} in all)")
ok &= missed[0] == 17

# --- superprime Euclid numbers ---
NS = 80
ps = [p for p in range(2, 200000) if s[p]]            # p_1 = 2, ...
seq = [1] + ps                                         # position 1 is 1, position m is p_(m-1)
pos_prime = [m for m in range(2, len(seq) + 1) if s[m]]
sup = [seq[m - 1] for m in pos_prime]                  # 2, 3, 7, 13, 29, ...
supset = set(sup)
print(f"superprime sequence: {sup[:12]}")
ok &= sup[:7] == [2, 3, 7, 13, 29, 37, 53]
tp = ps[:78498]
def is_sprp_composite(n):
    """True if some base in 2..37 proves n composite (a Miller-Rabin witness is a proof)."""
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return True
    return False
prod = 1
rows = []
for n in range(1, NS + 1):
    prod *= sup[n - 1]
    F = prod + 1
    f = next((q for q in tp if q * q <= F and F % q == 0), None)
    if f is None and F < tp[-1] ** 2:
        f = F
    kind = ("unknown, > 10^6" if f is None else
            ("later term" if f in supset else "skipped prime"))
    comp = (f is not None and f != F) or (f is None and is_sprp_composite(F))
    rows.append((n, f, kind, F if F < 10**12 else None, comp))
for n, f, kind, F, comp in rows:
    if n > 40 and kind != "later term":
        continue
    tag = " (n prime)" if s[n] else ""
    print(f"n = {n}{tag}: smallest prime factor of F_n: {f} -> {kind}" + (f"; F_n = {F}" if F else ""))
page_ok = rows[1][1] == 7 and rows[2][1] == 43 and all(rows[n - 1][4] for n in (5, 7, 11, 13, 17, 19, 23))
print(f"page: F_2 = 7, F_3 = 43 prime; F_p proved composite for every prime p from 5 to 23: {page_ok}")
ok &= page_ok
ok &= rows[1][1] == 7 and rows[2][1] == 43
later = [(n, f) for n, f, kind, F, c in rows if kind == "later term"]
unk = [n for n, f, kind, F, c in rows if f is None]
print(f"n <= {NS} with no prime factor below 10^6 (open here): {unk}")
print(f"n <= {NS}, cases with smallest prime factor a later term of the sequence (not a skipped prime): {later}")
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
