"""Examples, tables and counts of the permutation notes and of docs/DETAILS.md.

Range: brute force from the definitions for n <= 8; peak rows for n <= 15 and pinnacle rows for
n <= 12 by the recursions in permutations_common.py. Run: python computations/permutations_rows.py
"""
from math import comb, factorial

from permutations_common import *

check = Report()

# --- the page's example, and length as the fewest adjacent swaps ---
w = (2, 5, 1, 4, 3)
check("2 5 1 4 3: peak set, pinnacle set, length", (peaks(w), pinnacles(w), length(w)) == ((2, 4), (4, 5), 5))
inverted = {(w[i], w[j]) for i in range(5) for j in range(i + 1, 5) if w[i] > w[j]}
check("its inversions are 21, 51, 54, 53, 43", inverted == {(2, 1), (5, 1), (5, 4), (5, 3), (4, 3)})
good = True
for n in range(1, 8):
    dist, layer = {tuple(range(1, n + 1)): 0}, [tuple(range(1, n + 1))]
    while layer:
        new = []
        for v in layer:
            for i in range(n - 1):
                u = v[:i] + (v[i + 1], v[i]) + v[i + 2:]
                if u not in dist:
                    dist[u] = dist[v] + 1
                    new.append(u)
        layer = new
    good &= len(dist) == factorial(n) and all(d == length(v) for v, d in dist.items())
check("length = fewest adjacent swaps (breadth-first search, n <= 7)", good)
check("n! for n = 4, 5, 10", (factorial(4), factorial(5), factorial(10)) == (24, 120, 3628800))

# --- the recursions agree with brute force and with each other ---
PEAK = peak_rows(15)
PIN = [None] + [pinnacle_rows(n) for n in range(1, 13)]
good = True
for n in range(1, 9):
    a, b = brute(n)
    good &= a == PEAK[n] and b == PIN[n]
check("recursions = brute force, n <= 8", good)
check("two peak recursions agree, n <= 15",
      all(glue_row(n, s) == r for n in range(1, 16) for s, r in PEAK[n].items()))
check("rows add up to n!", all(sum(sum(digits(r, n)) for r in PEAK[n].values()) == factorial(n) for n in range(1, 16))
      and all(sum(sum(digits(r, n)) for r in PIN[n].values()) == factorial(n) for n in range(1, 13)))

# --- small rows ---
check("n = 4 peak rows", {s: digits(r, 4) for s, r in PEAK[4].items()} ==
      {(): [1, 1, 1, 2, 1, 1, 1], (2,): [0, 1, 2, 2, 2, 1, 0], (3,): [0, 1, 2, 2, 2, 1, 0]},
      {s: digits(r, 4) for s, r in PEAK[4].items()})
check("n = 4 pinnacle rows", {s: digits(r, 4) for s, r in PIN[4].items()} ==
      {(): [1, 1, 1, 2, 1, 1, 1], (3,): [0, 1, 1, 0, 1, 1, 0], (4,): [0, 1, 3, 4, 3, 1, 0]})
members = [v for v in permutations(range(1, 5)) if pinnacles(v) == (3,)]
check("members of pinnacle set {3}, n = 4, with lengths",
      {v: length(v) for v in members} == {(1, 3, 2, 4): 1, (2, 3, 1, 4): 2, (4, 1, 3, 2): 4, (4, 2, 3, 1): 5})
bad = [(n, p) for n in range(1, 5) for p, r in PIN[n].items() if not unimodal(digits(r, n))]
check("the only non-unimodal pinnacle row with n <= 4 is {3}, n = 4", bad == [(4, (3,))])
for s in [(2,), (2, 5), (3,), (2, 4)]:
    print("      n = 6, peak set", set(s), digits(PEAK[6][s], 6))
check("n = 6: K({2}) + K({2,5}) = K({3})", PEAK[6][(2,)] + PEAK[6][(2, 5)] == PEAK[6][(3,)])
check("n = 6: K({2,4}) is palindromic and unimodal",
      palindromic(digits(PEAK[6][(2, 4)], 6)) and unimodal(digits(PEAK[6][(2, 4)], 6)))
check("row counts in the sheet, n = 3 to 10: 85 peak, 272 pinnacle",
      (sum(len({canon(n, s) for s in PEAK[n]}) for n in range(3, 11)), sum(len(PIN[n]) for n in range(3, 11))) == (85, 272))
check("264 non-empty pinnacle sets for n = 3 to 10", sum(len(PIN[n]) - 1 for n in range(3, 11)) == 264)

# --- equal rows ---
def coincidences(n):
    groups = {}
    for s, r in PEAK[n].items():
        groups.setdefault(r, set()).add(canon(n, s))
    return sorted(tuple(sorted(g)) for g in groups.values() if len(g) > 1)


check("mirror-image peak sets have the same row, n <= 15",
      all(r == PEAK[n][mirror(n, s)] for n in range(1, 16) for s, r in PEAK[n].items()))
check("smallest n with two peak sets sharing a row is 4, sets {2} and {3}",
      len(set(PEAK[3].values())) == len(PEAK[3]) and PEAK[4][(2,)] == PEAK[4][(3,)])
check("no non-mirror coincidence for n <= 8", all(not coincidences(n) for n in range(1, 9)))
check("n = 9: exactly {2,4,7} and {2,5,7}", coincidences(9) == [((2, 4, 7), (2, 5, 7))], coincidences(9))
check("n = 10: exactly {2,4,8} and {2,6,8}", coincidences(10) == [((2, 4, 8), (2, 6, 8))], coincidences(10))
check("n = 11: {2,4,7,10} and {2,5,7,10} share a row", PEAK[11][(2, 4, 7, 10)] == PEAK[11][(2, 5, 7, 10)])

# --- sum relations ---
def relations(n, rows=None):
    classes = {}
    for s, r in (rows or PEAK[n]).items():
        classes.setdefault(r, set()).add(canon(n, s))
    values = list(classes)
    full, distinct = [], 0
    for i, x in enumerate(values):
        for y in values[i:]:
            if x + y in classes:
                distinct += 1
                pairs = {frozenset((a, b)) for a in classes[x] for b in classes[y]}
                full += [(p, c) for p in pairs for c in classes[x + y]]
    return set(full), distinct


TABLE = {5: (5, 4, 4, 1, 1), 6: (8, 5, 5, 1, 1), 7: (13, 9, 9, 3, 3), 8: (21, 12, 12, 5, 5),
         9: (34, 21, 20, 11, 9), 10: (55, 30, 29, 19, 17), 11: (89, 51, 47, 45, 31),
         12: (144, 76, 70, 77, 51), 13: (233, 127, 111, 191, 87), 14: (377, 195, 169, 347, 156),
         15: (610, 322, 267, 806, 254)}
REL = {}
for n in range(1, 16):
    REL[n], d = relations(n)
    row = (len(PEAK[n]), len({canon(n, s) for s in PEAK[n]}), len(set(PEAK[n].values())), len(REL[n]), d)
    if n in TABLE:
        check(f"table row n = {n}", row == TABLE[n], row)
    else:
        print("      n =", n, row)
check("different rows for n = 1 to 15", [len(set(PEAK[n].values())) for n in range(1, 16)] ==
      [1, 1, 2, 2, 4, 5, 9, 12, 20, 29, 47, 70, 111, 169, 267])
fib = [0, 1]
while len(fib) < 20:
    fib.append(fib[-1] + fib[-2])
check("peak sets of n letters are counted by Fibonacci numbers", all(len(PEAK[n]) == fib[n] for n in range(1, 16)))

def by_peaks(n, k):
    return len({canon(n, s) for s in PEAK[n] if len(s) == k})


check("peak sets up to reversal by number of peaks, n = 4 to 12: 1, 2 and 3 peaks",
      [[by_peaks(n, k) for n in range(4, 13)] for k in (1, 2, 3)] ==
      [[1, 2, 2, 3, 3, 4, 4, 5, 5], [0, 1, 2, 4, 6, 9, 12, 16, 20], [0, 0, 0, 1, 2, 6, 10, 19, 28]])

# relations that follow from Proposition 2: (c), and (a) applied to a relation among sets containing 2
def direct(n):
    out = set()
    for s in PEAK[n]:
        if 2 in s and s[-1] <= n - 3:
            out.add((frozenset((canon(n, s), canon(n, s + (n - 1,)))), canon(n, tuple(i + 1 for i in s))))
    return out


def shifted(n, known):
    out = set()
    for pair, c in known:
        a, b = tuple(pair) if len(pair) == 2 else tuple(pair) * 2
        for x in {a, mirror(n - 1, a)}:
            for y in {b, mirror(n - 1, b)}:
                for z in {c, mirror(n - 1, c)}:
                    if 2 in x and 2 in y and 2 in z:
                        out.add((frozenset(canon(n, tuple(i + 1 for i in t)) for t in (x, y)),
                                 canon(n, tuple(i + 1 for i in z))))
    return out


known = {4: direct(4)}
for n in range(5, 16):
    known[n] = direct(n) | shifted(n, known[n - 1])
    assert known[n] <= REL[n]
print("      relations explained by Proposition 2:", {n: len(k) for n, k in known.items()})
check("n = 5 to 8: ten relations, seven of them instances of 2(c)",
      (sum(len(REL[n]) for n in range(5, 9)), sum(len(direct(n)) for n in range(5, 9))) == (10, 7))
for n in range(5, 9):
    for pair, c in sorted(REL[n], key=lambda t: (sorted(t[0]), t[1])):
        print(f"      n = {n}: {' + '.join(str(set(s)) for s in sorted(pair))} = {set(c)}",
              "2(c)" if (pair, c) in direct(n) else "not 2(c)")
check("n = 15: 89 relations follow from Proposition 2, directly or by shifting", len(known[15]) == 89, len(known[15]))


# the general identity sum_relation_general: r = max R, r + 5 <= n:
# K(R + {n-1}) + K(R + {r+2, n-1}) = K(R + {r+3})
def general(n):
    return {(frozenset((canon(n, s + (n - 1,)), canon(n, s + (s[-1] + 2, n - 1)))), canon(n, s + (s[-1] + 3,)))
            for s in PEAK[n] if s and s[-1] + 5 <= n}


more = {4: direct(4) | general(4)}
for n in range(5, 16):
    more[n] = direct(n) | general(n) | shifted(n, more[n - 1])
check("the general identity gives true relations, n <= 15", all(more[n] <= REL[n] for n in more))
check("all ten relations for n = 5 to 8 follow from it and Proposition 2", all(more[n] == REL[n] for n in range(5, 9)))
print("      relations explained with it:", {n: len(r) for n, r in more.items()})

# --- pinnacle rows ---
def shape(row, n):
    c = digits(row, n)
    if unimodal(c):
        return "unimodal"
    mid = (len(c) - 1) // 2
    i = mid
    while c[i] == c[mid]:
        i -= 1
    return "peak" if c[i] < c[mid] else "valley"


SHAPES = {3: (2, 1, 0, 0), 4: (3, 1, 0, 1), 5: (6, 2, 1, 2), 6: (10, 2, 2, 5), 7: (20, 5, 6, 8),
          8: (35, 9, 10, 15), 9: (70, 18, 22, 29), 10: (126, 36, 41, 48), 11: (252, 76, 80, 95),
          12: (462, 138, 146, 177)}
for n, want in SHAPES.items():
    kinds = [shape(r, n) for p, r in PIN[n].items() if p]
    got = (len(PIN[n]),) + tuple(kinds.count(k) for k in ("unimodal", "peak", "valley"))
    check(f"pinnacle shapes n = {n}", got == want, got)
check("pinnacle sets are counted by C(n-1, floor((n-1)/2))",
      all(len(PIN[n]) == comb(n - 1, (n - 1) // 2) for n in range(1, 13)))
check("shapes named under the sheet errors: n=7 {3} not unimodal",
      not unimodal(digits(PIN[7][(3,)], 7)), digits(PIN[7][(3,)], 7))
print("      n = 9 {4,6,8}:", shape(PIN[9][(4, 6, 8)], 9), "; {5,6,9}:", shape(PIN[9][(5, 6, 9)], 9))
# the 35 totals of Table 3 of arXiv:2001.07325, copied from that table
T3 = {(): 128, (3,): 64, (4,): 192, (5,): 448, (6,): 960, (7,): 1984, (8,): 4032, (3, 5): 32, (3, 6): 96,
      (3, 7): 224, (3, 8): 480, (4, 5): 96, (4, 6): 288, (4, 7): 672, (4, 8): 1440, (5, 6): 576, (5, 7): 1376,
      (5, 8): 2976, (6, 7): 2400, (6, 8): 5280, (7, 8): 8640, (3, 5, 7): 16, (3, 5, 8): 48, (3, 6, 7): 48,
      (3, 6, 8): 144, (3, 7, 8): 288, (4, 5, 7): 48, (4, 5, 8): 144, (4, 6, 7): 144, (4, 6, 8): 432,
      (4, 7, 8): 864, (5, 6, 7): 288, (5, 6, 8): 864, (5, 7, 8): 1728, (6, 7, 8): 2880}
check("n = 8 totals = the paper's table", {p: sum(digits(r, 8)) for p, r in PIN[8].items()} == T3)
# 'Correct' column of the table of sheet errors
z = lambda s: digits(PEAK[10][s], 10)[:4]
print("      n = 10 peak {2,4,7,9}, {2,4,6,9}, {2,5,7,9}, first entries:", z((2, 4, 7, 9)), z((2, 4, 6, 9)), z((2, 5, 7, 9)))
print("      n = 6 pinnacle {4,6}:", digits(PIN[6][(4, 6)], 6))
print("      n = 9 pinnacle {4,6,8,9}:", digits(PIN[9][(4, 6, 8, 9)], 9))
cells = sum((n * (n - 1) // 2 + 1) * (len({canon(n, s) for s in PEAK[n]}) + len(PIN[n])) for n in range(3, 11))
check("12,945 table cells in the 85 + 272 rows, 19 of them wrong leave 12,926", (cells, cells - 19) == (12945, 12926), cells)
# The sheet itself is not read here. Column B is length 0, so D, E are lengths 2, 3, and so on.
wrong = dict(PEAK[10])
for s, extra in {(2, 4, 7, 9): (1 << 2 * B) + (4 << 3 * B), (2, 4, 6, 9): 1 << 3 * B}.items():
    for t in {s, mirror(10, s)}:
        wrong[t] += extra
r, d = relations(10, wrong)
check("n = 10 relation counts with the listed entry errors: 12 and 10", (len(r), d) == (12, 10), (len(r), d))
row = digits(PIN[7][(3,)], 7)
row[1], row[3], row[18], row[20] = 0, 1, 1, 0
check("n = 7 {3} with the listed entry errors looks unimodal", unimodal(row), row)
check.done()
