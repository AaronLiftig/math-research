"""Propositions 1 to 5 and Conjectures A, B, C of docs/DETAILS.md.

Range: every peak set with n <= 20; every pinnacle set with n <= 12; the pinnacle sets with largest
element at most 9 for n <= 20. Run: python computations/permutations_patterns.py
"""
from permutations_common import *

N = 20
check = Report()
K = peak_rows(N)
Q = [None] + [pinnacle_rows(n) for n in range(1, 13)]
k = lambda n, s: K[n].get(tuple(sorted(s)), 0)
up = lambda s: tuple(i + 1 for i in s)
centred = lambda c: c == c[::-1]

check("Gaetz-Gao: peak rows palindromic about n(n-1)/4, n <= 20",
      all(centred(digits(r, n)) for n in range(1, N + 1) for r in K[n].values()))
check("Proposition 1, n <= 12", all(centred(digits(r, n)) for n in range(1, 13) for r in Q[n].values()))
a = b = c = 0
good = True
for n in range(3, N + 1):
    for s, r in K[n - 1].items():
        if 2 in s:
            a += 1
            good &= k(n, up(s)) == brackets(n) * r
        if not s or s[-1] <= n - 3:
            b += 1
            good &= k(n, s) + k(n, s + (n - 1,)) == brackets(n) * r
            if 2 in s:
                c += 1
                good &= k(n, s) + k(n, s + (n - 1,)) == k(n, up(s))
check("Proposition 2 (a), (b), (c), n <= 20", good, f"{a}, {b}, {c} cases")
cases, good = 0, True
for n in range(5, N + 1):
    for s in K[n]:
        if 2 in s and n - 2 in s:
            cases += 1
            good &= k(n, s) == k(n, {2, n - 2} | {n - m for m in s if m not in (2, n - 2)})
check("Proposition 3, n <= 20", good, f"{cases} sets")
good, cases = True, 0
for n in range(4, N + 1):
    for s, r in K[n].items():
        if s and s[-1] == n - 2:
            cases += 1
            old = k(n - 1, s)
            d = r - old
            good &= r == brackets(n) * old and d == (brackets(n - 1) * old) << B and palindromic(digits(d, n))
check("Proposition 4, largest element n - 2", good, f"{cases} sets")


def product(top):
    out = 1
    for j in range(1, top + 1):
        out += out << (B * j)
    return out


check("Proposition 4, empty set and {2}, n <= 20", all(
    k(n, ()) == product(n - 1) and k(n, (2,)) == (brackets(n - 2) * product(n - 2)) << B
    and k(n, (2,)) - k(n - 1, (2,)) == (brackets(n - 1) * product(n - 3)) << (B * (n - 2)) for n in range(3, N + 1)))
check("Proposition 5, 2 <= n <= 12", all(
    Q[n][p] == r + (r << (B * (n - 1))) for n in range(2, 13) for p, r in Q[n - 1].items()))
print("      at n = 1 Proposition 5 would give 1 + q^0 = 2 times the row of n = 0; the true row is 1")

check("Conjecture A, 7 <= n <= 20", all(
    k(n, (2, n - 1)) + k(n, (2, 4, n - 1)) == k(n, (2, 5)) for n in range(7, N + 1)))
check("general identity: r = max R, r + 5 <= n, K(R,n-1) + K(R,r+2,n-1) = K(R,r+3), n <= 20", all(
    k(n, s + (n - 1,)) + k(n, s + (s[-1] + 2, n - 1)) == k(n, s + (s[-1] + 3,))
    for n in range(7, N + 1) for s in K[n] if s and s[-1] + 5 <= n))
# Both are proved in Lean. An independent check of a second proof: with x = q^n and
# D(n) = (1+q)...(1+q^(n-5)), each row in Conjecture A is D(n) times a polynomial in x of degree at
# most 4, so five values determine it. Interpolate from n = 7..11 modulo a prime at a fixed q and
# compare n = 12..20.
PRIME, q0 = (1 << 127) - 1, 3
value = lambda row, n: sum(d * pow(q0, i, PRIME) for i, d in enumerate(digits(row, n))) % PRIME


def D(n):
    out = 1
    for j in range(1, n - 4):
        out = out * (1 + pow(q0, j, PRIME)) % PRIME
    return out


good = True
for f in (lambda n: k(n, (2, n - 1)), lambda n: k(n, (2, 4, n - 1)), lambda n: k(n, (2, 5))):
    ys = {n: value(f(n), n) * pow(D(n), -1, PRIME) % PRIME for n in range(7, N + 1)}
    for n in range(12, N + 1):
        total = 0
        for i in range(7, 12):
            t = ys[i]
            for j in range(7, 12):
                if j != i:
                    t = t * (q0 ** n - q0 ** j) * pow(q0 ** i - q0 ** j, -1, PRIME) % PRIME
            total += t
        good &= total % PRIME == ys[n]
check("each row in Conjecture A over (1+q)...(1+q^(n-5)) has degree <= 4 in q^n (at q = 3 mod 2^127 - 1)", good)

exceptions, marked = [], []
for n in range(4, N + 1):
    for s, old in K[n - 1].items():
        if s:
            p = palindromic(digits_signed) if (digits_signed := [x - y for x, y in zip(
                digits(k(n, s), n), digits(old, n))]) else False
            if n <= 10:
                marked.append((n, s, p))
            if p != (s[-1] == n - 2 or s == (2,)):
                exceptions.append((n, s))
check("Conjecture B, 4 <= n <= 20 (and its converse)", not exceptions, exceptions)
fails = {n: {s for s, r in K[n].items() if not log_concave(digits(r, n))} for n in range(1, N + 1)}
check("Conjecture C: all unimodal, n <= 20", all(unimodal(digits(r, n)) for n in range(1, N + 1) for r in K[n].values()))
check("Conjecture C: log-concave except possibly {}, {2}, {n-1}", all(f <= {(), (2,), (n - 1,)} for n, f in fails.items()),
      {n: sorted(f) for n, f in fails.items() if n < 7})
check("for 6 <= n <= 20 exactly those three fail", all(fails[n] == {(), (2,), (n - 1,)} for n in range(6, N + 1)))
check("empty row begins 1, 1, 1, 2 for 4 <= n <= 20", all(digits(k(n, ()), n)[:4] == [1, 1, 1, 2] for n in range(4, N + 1)))
check("empty row unimodal for n <= 20", all(unimodal(digits(k(n, ()), n)) for n in range(1, N + 1)))
print("      row of {2} begins", digits(k(8, (2,)), 8)[:7], "at n = 8,", digits(k(20, (2,)), 20)[:7], "at n = 20")
good = True
for n in range(4, 9):
    count = {}
    for w in permutations(range(1, n + 1)):
        if w[-1] != n:
            count[peaks(w)] = count.get(peaks(w), 0) + (1 << (B * length(w)))
    good &= all(count.get(s, 0) == r - k(n - 1, s) for s, r in K[n].items())
check("K_n(S) - K_(n-1)(S) counts permutations not ending in n, n <= 8", good)

never, always, table = [], [], {}
for p in sorted(Q[9], key=lambda p: (len(p), p)):
    if p:
        m, row, flags = p[-1], Q[p[-1]][p], []
        for n in range(m, N + 1):
            if n > m:
                row += row << (B * (n - 1))
            flags.append(unimodal(digits(row, n)))
        table[p] = flags
        if not any(flags):
            never.append(p)
        if all(flags):
            always.append(p)
check("69 non-empty pinnacle sets with largest element <= 9", len(table) == 69)
check("34 of them are never unimodal for n <= 20", len(never) == 34, len(never))
check("only {5,8} and {6,9} are always unimodal", always == [(5, 8), (6, 9)], always)


def shape(c):
    if unimodal(c):
        return "u"
    mid = (len(c) - 1) // 2
    i = mid
    while c[i] == c[mid]:
        i -= 1
    return "p" if c[i] < c[mid] else "v"


runs = []
for p in table:
    row, word = Q[p[-1]][p], ""
    for n in range(p[-1], N + 1):
        if n > p[-1]:
            row += row << (B * (n - 1))
        word += shape(digits(row, n))
    best = cur = 1
    for x, y in zip(word, word[1:]):
        cur = cur + 1 if x != y else 1
        best = max(best, cur)
    runs.append(best)
print("      sets whose shape (unimodal, peak, valley) changes at every step over at least 5 consecutive n:",
      sum(b >= 5 for b in runs), "of 69")
check.done()
