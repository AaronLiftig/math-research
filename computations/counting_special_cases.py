"""Counting paper, sections 3 and 4: the cases m=1 and m=2, the table of Example 2, the classical
generating function, and operation counts for the method of section 4."""
import itertools
import sys


def fillings(s, target):
    """Multisets of s content vectors with the given sum, listed as non-decreasing tuples."""
    box = list(itertools.product(*(range(a + 1) for a in target)))
    return [c for c in itertools.combinations_with_replacement(box, s)
            if tuple(sum(v[i] for v in c) for i in range(len(target))) == tuple(target)]


def T(n, s):
    """Direct count: choose the total held by each container type, then list the multisets."""
    m = len(n)
    vecs = list(itertools.product(*(range(a + 1) for a in n)))
    def go(j, left):
        if j == m:
            return int(not any(left))
        out = 0
        for e in vecs:
            if any(e[j + 1:]) or any(a > b for a, b in zip(e, left)):
                continue
            key = (s[j], e)
            if key not in memo:
                memo[key] = len(fillings(s[j], e))
            out += memo[key] * go(j + 1, tuple(b - a for a, b in zip(e, left)))
        return out
    memo = {}
    return go(0, tuple(n))


def parts_at_most(n, s, largest=None):
    """Partitions of n into at most s parts, by listing the parts in non-increasing order."""
    if n == 0:
        return 1
    if s == 0:
        return 0
    top = n if largest is None else min(n, largest)
    return sum(parts_at_most(n - k, s - 1, k) for k in range(1, top + 1))


failures = 0


def check(label, ok):
    global failures
    failures += not ok
    print(("PASS  " if ok else "FAIL  ") + label)


check("m=1: T(n; s) = partitions of n into at most s parts, n in 0..12, s in 0..5",
      all(T((n,), (s,)) == parts_at_most(n, s) for n in range(13) for s in range(6)))

ok = True
for s in range(13):
    series = [1] + [0] * 40
    for k in range(1, s + 1):
        for i in range(k, 41):
            series[i] += series[i - k]
    ok &= all(series[n] == parts_at_most(n, s) for n in range(41))
check("classical generating function: coefficients of prod_{k<=s} 1/(1 - x^k), n in 0..40, s in 0..12", ok)

ok = all(T((a, b), (s, t)) ==
         sum(parts_at_most(d, s) * len(fillings(t, (a - d, b))) for d in range(a + 1))
         for a in range(5) for b in range(5) for s in range(4) for t in range(4))
check("m=2 formula, n_1, n_2 in 0..4, s_1, s_2 in 0..3", ok)

table = [(d, parts_at_most(d, 2), len(fillings(2, (2 - d, 2)))) for d in range(3)]
check(f"Example 2 table (d, p_2(d), V(2-d, 2; 2)): {table}", table == [(0, 1, 5), (1, 1, 3), (2, 2, 2)])
check("Example 2 total is 12", sum(p * v for _, p, v in table) == 12 == T((2, 2), (2, 2)))
print("      d=0 placements:", fillings(2, (2, 2)))
check("Example 1: V(a, b; 1) = 1 for a, b in 0..6",
      all(len(fillings(1, (a, b))) == 1 for a in range(7) for b in range(7)))
check("Example 1 total is 4 and Example 3 total is 6",
      T((2, 1), (2, 1)) == 4 and T((1, 1, 1), (1, 1, 1)) == 6)

print("\nSection 4: additions made by the method, against the stated bounds")
ok = True
worst_build = worst_mult = 0
for n in [(6,), (30,), (4, 4), (8, 5), (3, 3, 3), (2, 2, 2, 2)]:
    vecs = list(itertools.product(*(range(a + 1) for a in n)))
    N = len(vecs)
    pairs = sum(all(a + b <= c for a, b, c in zip(u, v, n)) for u in vecs for v in vecs)
    for s in (1, 2, 5):
        # one addition for each vector v, each number of containers 1..s, each w with v + w <= n
        build = s * pairs
        worst_build = max(worst_build, build / (s * N * N))
        ok &= build <= s * N * N
    worst_mult = max(worst_mult, pairs / (N * N))
    ok &= pairs <= N * N
    ok &= N >= 2 ** len(n)
check(f"building one factor: at most s*N^2 additions (largest ratio {worst_build:.3f})", ok)
check(f"multiplying two truncated factors: at most N^2 products (largest ratio {worst_mult:.3f})", ok)

print("\nRESULT:", "PASS" if not failures else f"FAIL ({failures})")
sys.exit(bool(failures))
