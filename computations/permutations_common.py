"""Shared definitions and independent ways to compute the rows of the permutation notes.

A row is stored as one Python integer: the number of permutations of length k is its k-th digit in
base 2^64. All counts here are below 20! < 2^62, so digits never overflow. Multiplying by q^k is a
shift by 64k bits. Positions and values count from 1.

1. brute(n): straight from the definitions, over all permutations.
2. peak_rows(N): build a permutation letter by letter from the left. The state is the rank of the
   last letter and whether the last step went up; the only choice is the rank of the next letter.
3. glue_row(n, S): S has largest element m. Cut a permutation after position m - 1. The left part has
   peak set S - {m} and the right part has no peak exactly when the whole has peak set S - {m}, S or
   S - {m} with m - 1 added, so those three rows add up to
   [n choose m-1]_q K_(m-1)(S - {m}) K_(n-m+1)(empty).
4. pinnacle_rows(n): place the values 1, 2, ..., n in turn on n positions. A value is a pinnacle
   exactly when both neighbouring positions are already filled.
"""
from functools import lru_cache
from itertools import permutations

B = 64
MASK = (1 << B) - 1


def digits(row, n):
    return [(row >> (B * k)) & MASK for k in range(n * (n - 1) // 2 + 1)]


def encode(coeffs):
    return sum(c << (B * k) for k, c in enumerate(coeffs))


def brackets(n):
    """1 + q + ... + q^(n-1)"""
    return encode([1] * n)


def length(w):
    return sum(w[i] > w[j] for i in range(len(w)) for j in range(i + 1, len(w)))


def peaks(w):
    return tuple(i + 1 for i in range(1, len(w) - 1) if w[i - 1] < w[i] > w[i + 1])


def pinnacles(w):
    return tuple(sorted(w[i - 1] for i in peaks(w)))


def brute(n):
    peak, pin = {}, {}
    for w in permutations(range(1, n + 1)):
        one = 1 << (B * length(w))
        s, p = peaks(w), pinnacles(w)
        peak[s] = peak.get(s, 0) + one
        pin[p] = pin.get(p, 0) + one
    return peak, pin


def peak_rows(top):
    """rows[n][S] = K_n(S) for every n up to top and every peak set S."""
    rows = [{} for _ in range(top + 1)]

    def go(n, s, up, down):
        # up[r], down[r]: words of n letters, last letter of rank r + 1, last step up or down
        rows[n][s] = sum(up) + sum(down)
        if n == top:
            return
        # new last letter of rank b + 1 among n + 1: n - b inversions; it went up iff old rank < b
        def step(vec, rising):
            out, total = [0] * (n + 1), 0
            if rising:
                for b in range(n + 1):
                    out[b] = total << (B * (n - b))
                    if b < n:
                        total += vec[b]
            else:
                for b in range(n, -1, -1):
                    if b < n:
                        total += vec[b]
                    out[b] = total << (B * (n - b))
            return out
        rise = [a + b for a, b in zip(step(up, True), step(down, True))]
        go(n + 1, s, rise, step(down, False))
        if n >= 2:  # up then down: position n is a peak
            fall = step(up, False)
            if any(fall):
                go(n + 1, s + (n,), [0] * (n + 1), fall)

    # one letter: call it "down", so that a following descent makes no peak at position 1
    go(1, (), [0], [1])
    return rows


@lru_cache(None)
def q_binomial(n, k):
    if k < 0 or k > n:
        return 0
    if k in (0, n):
        return 1
    return q_binomial(n - 1, k - 1) + (q_binomial(n - 1, k) << (B * k))


@lru_cache(None)
def empty_row(n):
    out = 1
    for k in range(1, n):
        out += out << (B * k)
    return out


@lru_cache(None)
def glue_row(n, s):
    if not s:
        return empty_row(n)
    m, rest = s[-1], s[:-1]
    if m < 2 or m > n - 1 or (rest and rest[-1] == m - 1):
        return 0
    return (q_binomial(n, m - 1) * glue_row(m - 1, rest) * empty_row(n - m + 1)
            - glue_row(n, rest) - glue_row(n, rest + (m - 1,)))


def pinnacle_rows(n):
    level = {0: {(): 1}}
    for v in range(1, n + 1):
        new = {}
        for mask, table in level.items():
            for pos in range(n):
                bit = 1 << pos
                if mask & bit:
                    continue
                shift = B * (mask >> (pos + 1)).bit_count()
                pinnacle = 0 < pos < n - 1 and mask >> (pos - 1) & 1 and mask >> (pos + 1) & 1
                target = new.setdefault(mask | bit, {})
                for p, row in table.items():
                    key = p + (v,) if pinnacle else p
                    target[key] = target.get(key, 0) + (row << shift)
        level = new
    return level[(1 << n) - 1]


def mirror(n, s):
    return tuple(sorted(n + 1 - i for i in s))


def canon(n, s):
    return min(s, mirror(n, s))


def trimmed(c):
    c = list(c)
    while c and c[-1] == 0:
        c.pop()
    while c and c[0] == 0:
        c.pop(0)
    return c


def palindromic(c):
    c = trimmed(c)
    return c == c[::-1]


def unimodal(c):
    i = 0
    while i + 1 < len(c) and c[i] <= c[i + 1]:
        i += 1
    while i + 1 < len(c) and c[i] >= c[i + 1]:
        i += 1
    return i + 1 >= len(c)


def log_concave(c):
    return all(c[i] ** 2 >= c[i - 1] * c[i + 1] for i in range(1, len(c) - 1))


class Report:
    def __init__(self):
        self.ok = True

    def __call__(self, name, good, note=""):
        self.ok &= bool(good)
        print(f"{'PASS' if good else 'FAIL'}  {name}{': ' + str(note) if note != '' else ''}", flush=True)

    def done(self):
        print("PASS" if self.ok else "FAIL")
        raise SystemExit(0 if self.ok else 1)
