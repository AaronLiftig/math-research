"""Research notes, sections 1.2 and 1.3: counts of Goldbach pairs and related statements.

Items marked * are no longer on the page.

  - Example 1.6 (38) and the cousin rule remark of section 1.2 (first failure 28; failures only at
    E = 4 (mod 6) with E - 3 composite), checked for E <= N1 (direct search, except E = 4 (mod 6)
    above 20,000, where the elementary mod 6 argument decides it);
  - * Conjecture G1: up to N2 = 2,000,000 only 4, 6, 8, 12 have one pair, 68 is the last with
    two and 128 the last with three;
  - * coprime splits (210 and 212);
  - * ratio of mean pair counts, multiples of 6 against other even numbers, E <= N3;
  - shifted pairs (section 1.2): largest multiple of 6 up to N1 without two distinct shifted pairs (4,206);
  - the twin-member statement (sections 1.2 and 1.3) for every even E with 6 <= E <= N1.
"""
import sys, time
from math import gcd
from itertools import takewhile
t0 = time.time()
N1, N2, N3 = 10**6, 2 * 10**6, 40000
M = N2 + 10
s = bytearray([1]) * M
s[0] = s[1] = 0
for i in range(2, int(M ** 0.5) + 1):
    if s[i]:
        s[i * i::i] = bytes(len(range(i * i, M, i)))
primes = [p for p in range(2, M) if s[p]]
ok = True

def pairs(E):
    return [(p, E - p) for p in primes if 2 * p <= E and s[E - p]] if E < 10**5 else None

# Example 1.6
P38 = pairs(38)
ex16 = P38 == [(7, 31), (19, 19)] and all(not s[c + 2] for pq in P38 for c in pq) \
    and s[7] and s[29] and s[11] and 7 + 29 == 36 and 11 + 29 == 40
print(f"Example 1.6: pairs of 38 = {P38}; exceptional and 36 = 7 + 29 -> 40 = 11 + 29: {ex16}")
ok &= ex16

# cousin rule: E has a pair with a component c such that c + 4 is prime
cous = [p for p in primes if p + 4 < M and s[p + 4]]
fails = []
for E in range(6, N1 + 1, 2):
    if E % 6 == 4 and E > 20000:
        # proved: for E = 4 (mod 6) the only possible witnesses are 3 and E - 3, both need E - 3 prime
        if not s[E - 3]:
            fails.append(E)
        continue
    if not any(s[E - c] for c in takewhile(lambda c: c <= E - 2, cous)):
        fails.append(E)
first = fails[0] if fails else None
only = all(E % 6 == 4 and not s[E - 3] for E in fails)
fs = set(fails)
conv = all(E in fs for E in range(10, min(N1, 20000) + 1, 6) if not s[E - 3])
print(f"cousin rule, E <= {N1}: first failure {first} (page 28); every failure has E = 4 mod 6 and E - 3 "
      f"composite: {only}; failures {len(fails)}; E = 4 mod 6 with E - 3 composite always fails (E <= 20000): {conv}")
ok &= first == 28 and only and conv

# G1 counts: number of pairs, capped at 4, for every even E <= N2
def r_capped(E, cap=4):
    c = 0
    for p in primes:
        if 2 * p > E:
            break
        if s[E - p]:
            c += 1
            if c >= cap:
                break
    return c
by = {1: [], 2: [], 3: []}
zero = []
for E in range(4, N2 + 1, 2):
    c = r_capped(E)
    if c == 0:
        zero.append(E)
    elif c < 4:
        by[c].append(E)
print(f"G1, 4 <= E <= {N2}: no pair: {zero}; one pair: {by[1]}; last with two: {by[2][-1]}; last with three: {by[3][-1]}")
ok &= not zero and by[1] == [4, 6, 8, 12] and by[2][-1] == 68 and by[3][-1] == 128

# coprime splits
for n, (cs, gp) in [(210, (24, 19)), (212, (52, 6))]:
    flat = [a for a in range(1, n // 2 + 1) if gcd(a, n) == 1]
    g = [a for a in flat if s[a] and s[n - a]]
    print(f"coprime splits: {n} has {len(flat)} coprime splits, {len(g)} Goldbach ({100 * len(g) / len(flat):.1f}%); page {cs}, {gp}")
    ok &= (len(flat), len(g)) == (cs, gp)

# mean counts
cnt = [0] * (N3 + 1)
pl = [p for p in primes if p <= N3]
for i, p in enumerate(pl):
    for q in pl[i:]:
        if p + q > N3:
            break
        cnt[p + q] += 1
a = [cnt[E] for E in range(N3 // 2, N3 + 1, 2) if E % 6 == 0]
b = [cnt[E] for E in range(N3 // 2, N3 + 1, 2) if E % 6 != 0]
print(f"mean pairs, multiples of 6 / other even, {N3 // 2} <= E <= {N3}: "
      f"{(sum(a) / len(a)) / (sum(b) / len(b)):.4f}")

# shifted pairs
lower = [t for t in primes if t + 2 < M and s[t + 2]]
def shifted(E):
    for p in lower:
        if 2 * p + 4 > E:
            return False
        q = E - p
        if s[q] and s[q - 2] and p + 2 <= q - 2:
            return True
    return False
f16 = [E for E in range(6, N1 + 1, 6) if not shifted(E)]
same_twin_only = not shifted(12) and s[5] and s[7]
print(f"shifted pairs: multiples of 6 up to {N1} without distinct shifted pairs: largest {f16[-1]} (page 4,206); count {len(f16)}")
print(f"12 = 6 + 6 is a repeated twin midpoint and has no distinct shifted pair: {same_twin_only}")
ok &= f16[-1] == 4206 and same_twin_only
ex10 = shifted(10)
print(f"10 = 3 + 7 = 5 + 5 has shifted pairs: {ex10}; E = 4 mod 6 with shifted pairs up to 100: "
      f"{[E for E in range(10, 101, 6) if shifted(E)]}")

# twin-member statement
upper = [t + 2 for t in lower]
bad17 = []
for E in range(6, N1 + 1, 2):
    L = upper if E % 6 == 2 else lower
    if not any(s[E - c] for c in takewhile(lambda c: c <= E - 2, L)):
        bad17.append(E)
print(f"twin-member statement, 6 <= E <= {N1}: failures {bad17}")
ok &= not bad17
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
