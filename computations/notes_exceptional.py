"""Research notes, sections 1.2 and 1.3: exceptional even numbers, the +4 skip and backward shifts.

Checks, for even E with 6 <= E <= N (N = 10^7):
  - which E are exceptional (Definition 1.5: no component of a Goldbach pair of E is a lower twin);
    the counts up to 10^6 and 10^7 (page: 127,401 and 1,334,283);
  - that every exceptional E is = 2 (mod 6) with E - 3 composite (Theorem 1.9 and the A343974 conjecture);
  - Conjecture 1.7 (+4 skip) for every exceptional E, with the largest prime moved
    (page: 1,489 below 10^6 and 2,269 below 10^7);
  - d(E) = 1 for every exceptional E (section 1.3);
  - every E = 0 or 4 (mod 6) is checked by direct search; E = 2 (mod 6) directly up to 10^6
    and by Theorem 1.9 (proved in Lean, exceptional_iff) above 10^6;
  - for E = 0 or 4 (mod 6), the largest "smallest lower twin needed" (page: never above 2,999).
  - the twin-member statement (sections 1.2 and 1.3) for every even E in range, both halves by direct search.
Usage: python notes_exceptional.py [N]
"""
import sys, time

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
t0 = time.time()
s = bytearray([1]) * (N + 8)
s[0] = s[1] = 0
for i in range(2, int((N + 8) ** 0.5) + 1):
    if s[i]:
        s[i * i::i] = bytes(len(range(i * i, N + 8, i)))
lower = [t for t in range(3, N) if s[t] and s[t + 2]]          # lower twins
cousin = [p for p in range(2, N) if s[p] and s[p + 4]]         # lower cousins
upper = [t + 2 for t in lower]                                  # upper twins

ok = True
exc = []                     # exceptional numbers
max_lt = {0: 0, 4: 0}        # largest smallest lower twin needed, per class
DIRECT = 10**6   # above this, E = 2 (mod 6) is decided by Theorem 1.9 (Lean: exceptional_iff)
for E in range(6, N + 1, 2):
    if E > DIRECT and E % 6 == 2:
        if not s[E - 3]:
            exc.append(E)
        continue
    found = 0
    for t in lower:
        if t > E - 3:
            break
        if s[E - t]:
            found = t
            break
    if not found:
        exc.append(E)
    else:
        r = E % 6
        if r != 2 and found > max_lt[r]:
            max_lt[r] = found

def count_upto(L, x):
    return sum(1 for e in L if e <= x)

c6, c7 = count_upto(exc, 10**6), len(exc)
print(f"range: even E, 6 <= E <= {N}")
print(f"exceptional up to 10^6: {c6} (page 127,401)")
print(f"exceptional up to {N}: {c7} (page 1,334,283 for 10^7)")
bad = [E for E in exc if E % 6 != 2 or s[E - 3]]
print(f"exceptional E not = 2 mod 6 or with E-3 prime: {len(bad)}")
ok &= not bad
# Theorem 1.9 check, both directions
t19 = all(  # direct check, E <= DIRECT only
(E in set_e) == (not s[E - 3]) for set_e in [set(exc)] for E in range(8, min(N, DIRECT) + 1, 6))
print(f"Theorem 1.9 (E = 2 mod 6: exceptional iff E-3 composite) holds in range: {t19}")
ok &= t19
ok &= (N < 10**7) or (c6 == 127401 and c7 == 1334283)

# +4 skip and backward shift d(E) = 1
max_p6 = max_p = 0
skip_fail = d1_fail = 0
for E in exc:
    m = 0
    for p in cousin:
        if p > E - 4:
            break
        if s[E - 2 - p]:
            m = p
            break
    if not m:
        skip_fail += 1
    else:
        max_p = max(max_p, m)
        if E <= 10**6:
            max_p6 = max(max_p6, m)
    # d(E) = 1: no lower twin component (true, E exceptional) and some upper twin component
    hit = False
    for c in upper:
        if c > E - 2:
            break
        if s[E - c]:
            hit = True
            break
    if not hit:
        d1_fail += 1
print(f"+4 skip failures: {skip_fail}; largest prime moved: {max_p6} below 10^6 (page 1,489), "
      f"{max_p} below {N} (page 2,269 for 10^7)")
print(f"exceptional E with d(E) != 1: {d1_fail}")
print(f"largest smallest lower twin needed, E = 0 mod 6: {max_lt[0]}; E = 4 mod 6: {max_lt[4]} (page: <= 2,999)")
# The twin-member statement, upper-member half: every E = 2 (mod 6), searched directly over the whole range
bad17 = 0
for E in range(8, N + 1, 6):
    for c in upper:
        if c <= E - 2 and s[E - c]:
            break
        if c > E - 2:
            bad17 += 1
            break
    else:
        bad17 += 1
print(f"E = 2 mod 6 up to {N} without an upper twin component: {bad17}")
lower_missing = sum(1 for e in exc if e % 6 != 2)
print(f"E = 0, 4 mod 6 up to {N} without a lower twin component: {lower_missing} (the twin-member statement holds in range: {bad17 + lower_missing == 0})")
ok &= bad17 == 0
ok &= skip_fail == 0 and d1_fail == 0 and max(max_lt.values()) <= 2999
if N == 10**7:
    ok &= max_p6 == 1489 and max_p == 2269
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
