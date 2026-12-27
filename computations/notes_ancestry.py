"""Research notes, section 1.1: primary representations and steps back D(E).

Definitions 1.1 and 1.2 with the page's tie-break and an alternative:
  'smallest' chooses the optimal pair with the smallest lower member, 'balanced' the largest.
Reports the distribution of D(E) for 8 <= E <= 204, the even numbers with ties there, record
steps back below 10^4 and 10^5 (and up to N), and the average of D(E) / log E. Also computes
shortest-spread records (min q - p over Goldbach pairs of E) up to N2, for comparison with A065978.
Page values: distribution 1 (38), 2 (25), 3 (27), 4 (4), 6 (3), 7 (2); ties at 10, 18, 24, 76, 82,
90, 102, 106, 110, 136, 148, 180; records 101 below 10^4, 209 below 10^5; maximum 258 at 136,274
in an earlier run to 200,000; record 450 below 10^6. These are finite observations for the stated rule.
"""
import sys, time
from math import log
t0 = time.time()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
N2 = 10**6
M = max(N, N2) + 10
s = bytearray([1]) * M
s[0] = s[1] = 0
for i in range(2, int(M ** 0.5) + 1):
    if s[i]:
        s[i * i::i] = bytes(len(range(i * i, M, i)))

def valid(E, r):
    return 2 <= r <= E // 2 and s[r] and s[E - r]

def run(rule, N, forward=False):
    prim = {6: (3, 3)}
    D = {}
    ties = []
    for E in range(8, N + 1, 2):
        B = None
        opt = set()
        half = E // 2
        for Ei in range(E - 2, 5, -2):
            dl = (E - Ei) // 2              # distance contributed by the sum difference
            if B is not None and dl > B:
                break
            p, q = prim[Ei]
            lo, hi = p, p + (E - Ei)         # r in [lo, hi] costs exactly dl
            emax = None if B is None else B - dl
            found = []
            j = 0
            while (emax is None or j <= emax) and not (forward and j > 0):
                if j == 0:
                    found = [r for r in range(lo, min(hi, half) + 1) if valid(E, r)]
                else:
                    for r in (lo - j, hi + j):
                        if valid(E, r):
                            found.append(r)
                if found:
                    break
                if lo - j < 2 and hi + j > half:
                    break
                j += 1
            if found:
                v = dl + j
                if B is None or v < B:
                    B, opt = v, set(found)
                elif v == B:
                    opt |= set(found)
        r = min(opt) if rule == "smallest" else max(opt)
        prim[E] = (r, E - r)
        D[E] = B
        if len(opt) > 1:
            ties.append(E)
    return D, ties, prim

ok = True
prims = {}
for forward, rule, NN in ((False, "smallest", 20000), (False, "balanced", 20000),
                          (True, "balanced", 20000), (True, "smallest", N)):
    D, ties, prim = run(rule, NN, forward)
    prims[(forward, rule)] = prim
    rule = rule + (", forward moves only" if forward else ", moves in both directions")
    dist = {}
    for E in range(8, 205, 2):
        dist[D[E]] = dist.get(D[E], 0) + 1
    print(f"[{rule}] 8 <= E <= 204: D distribution {dict(sorted(dist.items()))}")
    print(f"[{rule}] ties (several optimal pairs) up to 204: {[e for e in ties if e <= 204]}")
    for lim in (10**4, 10**5, 2 * 10**5, NN):
        if lim <= NN:
            mx = max(D[E] for E in range(8, lim, 2))
            at = [E for E in range(8, lim, 2) if D[E] == mx][0]
            print(f"[{rule}] record steps back below {lim}: {mx} (first at {at})")
    for lo_, hi_ in ((8, 1000), (8, NN)):
        es = range(lo_, hi_ + 1, 2)
        print(f"[{rule}] {lo_} <= E <= {hi_}: mean D = {sum(D[E] for E in es) / len(es):.2f}, "
              f"share with D = 1: {sum(1 for E in es if D[E] == 1) / len(es):.3f}")
    tail = range(NN // 2, NN + 1, 2)
    print(f"[{rule}] share with D = 1 times log E, {NN // 2} <= E <= {NN}: "
          f"{sum(1 for E in tail if D[E] == 1) * log(NN * 0.75) / len(tail):.2f} (page: about 2.2)")
    print(f"[{rule}] mean D / log E for {NN // 2} <= E <= {NN}: {sum(D[E] / log(E) for E in tail) / len(tail):.3f}")
    # check: D(E) = 1 exactly when a component of the primary pair of E - 2 is a lower twin
    c13 = all((D[E] == 1) == any(s[c] and s[c + 2] for c in prim[E - 2]) for E in range(8, NN + 1, 2))
    print(f"[{rule}] D(E) = 1 iff a component of the primary pair of E - 2 is a lower twin: {c13}")
    ok &= c13
    if forward and rule == "smallest":
        mx = max(D.values()); at = [E for E in D if D[E] == mx][0]
        print(f"[{rule}] maximum up to {NN}: {mx} at {at} (page, earlier run: 258 at 136,274)")
        ok &= dist == {1: 38, 2: 25, 3: 27, 4: 4, 6: 3, 7: 2}
        ok &= [e for e in ties if e <= 204] == [10, 18, 24, 76, 82, 90, 102, 106, 110, 136, 148, 180]
a, b = prims[(True, "smallest")], prims[(True, "balanced")]
first100 = list(range(6, 206, 2))
print(f"forward moves: primary pairs differing between the two tie-breaks among the first 100 even numbers "
      f"(6 to 204): {sum(1 for E in first100 if a[E] != b[E])} (page: 46)")
# OEIS A065978, https://oeis.org/A065978, entries through 1,000,000.
oeis_records = [
    4, 8, 16, 44, 92, 242, 256, 272, 292, 476, 530, 572, 682, 688, 1052,
    1808, 2228, 3382, 3472, 3502, 3562, 4952, 6194, 7102, 10262, 17008,
    20684, 37052, 45128, 49552, 80144, 137414, 251806, 349826, 362534, 742856,
]
rec, best = [], -1
for E in range(4, N2 + 1, 2):
    h = E // 2
    d = 0
    while not (s[h - d] and s[h + d]):
        d += 1
    if 2 * d > best:
        best = 2 * d
        rec.append((E, 2 * d))
print(f"shortest-spread records (E, q - p) up to {N2}: {rec}")
matches_oeis = [E for E, _ in rec] == oeis_records
print(f"shortest-spread record positions agree with OEIS A065978 through {N2}: {matches_oeis}")
ok &= matches_oeis
print(f"time {time.time() - t0:.1f} s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
