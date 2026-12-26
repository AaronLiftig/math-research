"""Counting paper: direct enumeration against Theorem 1 and the multiset form.

Three separate computations of T(n; s):
  brute     every way to put the objects into labeled containers, then containers of one type are
            made interchangeable by sorting their contents, and the distinct results are counted
  theorem   the coefficient in Theorem 1: a sum over partitions with weights 1/z, exact fractions
  multiset  the coefficient in the product over content vectors v of 1/(1 - t x^v)

allowed[j] is the set of object types that a container of type j may hold; the paper's hierarchy is
allowed[j] = {0, ..., j}. Types are numbered from 0 here.
"""
import itertools
import sys
from fractions import Fraction
from math import factorial


def compositions(total, slots):
    """All tuples of `slots` non-negative integers with the given sum."""
    if slots == 0:
        if total == 0:
            yield ()
        return
    for first in range(total + 1):
        for rest in compositions(total - first, slots - 1):
            yield (first,) + rest


def brute(n, s, allowed):
    m = len(n)
    boxes = [j for j in range(len(s)) for _ in range(s[j])]
    choices = []
    for i in range(m):
        open_to_i = [b for b, j in enumerate(boxes) if i in allowed[j]]
        options = []
        for c in compositions(n[i], len(open_to_i)):
            row = [0] * len(boxes)
            for b, k in zip(open_to_i, c):
                row[b] = k
            options.append(row)
        choices.append(options)
    seen = set()
    for rows in itertools.product(*choices):
        contents = [tuple(row[b] for row in rows) for b in range(len(boxes))]
        seen.add(tuple(tuple(sorted(c for c, k in zip(contents, boxes) if k == j))
                       for j in range(len(s))))
    return len(seen)


def partitions(n, largest=None):
    if largest is None:
        largest = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def vectors(n):
    return list(itertools.product(*(range(a + 1) for a in n)))


def multiply(a, b, n):
    out = {}
    for u, x in a.items():
        for v, y in b.items():
            w = tuple(p + q for p, q in zip(u, v))
            if all(p <= q for p, q in zip(w, n)):
                out[w] = out.get(w, 0) + x * y
    return out


def theorem_factor(s, allow, n):
    """H_j^(s), truncated to exponents at most n."""
    zero = tuple(0 for _ in n)
    total = {}
    for lam in partitions(s):
        z = 1
        for r in set(lam):
            z *= r ** lam.count(r) * factorial(lam.count(r))
        term = {zero: Fraction(1, z)}
        for k in lam:
            f = {v: 1 for v in vectors(n)
                 if all(e % k == 0 and (e == 0 or i in allow) for i, e in enumerate(v))}
            term = multiply(term, f, n)
        for w, x in term.items():
            total[w] = total.get(w, 0) + x
    return total


def multiset_factor(s, allow, n):
    """Coefficient of t^s in the product over v of 1/(1 - t x^v), truncated; one vector at a time."""
    zero = tuple(0 for _ in n)
    table = [dict() for _ in range(s + 1)]
    table[0][zero] = 1
    for v in vectors(n):
        if any(e and i not in allow for i, e in enumerate(v)):
            continue
        for used in range(1, s + 1):
            for w, x in table[used - 1].items():
                u = tuple(p + q for p, q in zip(w, v))
                if all(p <= q for p, q in zip(u, n)):
                    table[used][u] = table[used].get(u, 0) + x
    return table[s]


def coefficient(factor, n, s, allowed, cache={}):
    prod = {tuple(0 for _ in n): 1}
    for j in range(len(s)):
        key = (factor.__name__, s[j], frozenset(allowed[j]), n)
        if key not in cache:
            cache[key] = factor(s[j], allowed[j], n)
        prod = multiply(prod, cache[key], n)
    return prod.get(tuple(n), 0)


def hierarchy(m):
    return [set(range(j + 1)) for j in range(m)]


failures = 0


def check(label, ok):
    global failures
    failures += not ok
    print(("PASS  " if ok else "FAIL  ") + label)


def compare(cases):
    count = zero = 0
    for n, s, allowed in cases:
        a = brute(n, s, allowed)
        b = coefficient(theorem_factor, n, s, allowed)
        c = coefficient(multiset_factor, n, s, allowed)
        if not a == b == c:
            print("  mismatch", n, s, allowed, a, b, c)
            return False, count, zero
        count += 1
        zero += a == 0
    return True, count, zero


print("Theorem 1 and the multiset form against direct enumeration (hierarchical constraint)")
total = 0
for m, max_n, max_s in [(1, 8, 5), (2, 4, 3), (3, 2, 2), (4, 1, 2)]:
    cases = ((n, s, hierarchy(m)) for n in itertools.product(range(max_n + 1), repeat=m)
             for s in itertools.product(range(max_s + 1), repeat=m))
    ok, count, zero = compare(cases)
    total += count
    check(f"m={m}, every n_i in 0..{max_n}, every s_j in 0..{max_s}: "
          f"{count} cases, {zero} of them with count 0", ok)
print(f"cases in all: {total}")

print("\nArbitrary constraints (section 5)")
for m, max_n, max_s in [(2, 3, 2), (3, 1, 1)]:
    subsets = [set(c) for r in range(m + 1) for c in itertools.combinations(range(m), r)]
    cases = ((n, s, allowed) for allowed in itertools.product(subsets, repeat=m)
             for n in itertools.product(range(max_n + 1), repeat=m)
             for s in itertools.product(range(max_s + 1), repeat=m))
    ok, count, zero = compare(cases)
    check(f"m={m}, every family of sets A_j, n_i in 0..{max_n}, s_j in 0..{max_s}: "
          f"{count} cases, {zero} of them with count 0", ok)

print("\nExamples")
for n, s, want in [((2, 1), (2, 1), 4), ((2, 2), (2, 2), 12), ((1, 1, 1), (1, 1, 1), 6)]:
    h = hierarchy(len(n))
    got = (brute(n, s, h), coefficient(theorem_factor, n, s, h), coefficient(multiset_factor, n, s, h))
    check(f"T{n + s} = {want}: enumeration, Theorem 1, multiset form give "
          f"{got[0]}, {got[1]}, {got[2]}", got == (want,) * 3)

print("\nRESULT:", "PASS" if not failures else f"FAIL ({failures})")
sys.exit(bool(failures))
