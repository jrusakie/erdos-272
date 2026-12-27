"""Test the inequalities of section "Large omitters" on random legal families.

usage: bridge.py COUNT

Each family has 15..24 sites, rows of size at least four, and a site whose omitters have size at
least eight. For each site and both orientations the program tests eq:sitepairs, eq:sitetriples,
eq:half, 2F - X' <= Delta(w) and eq:jointprice with the bounds for the ordinary rows, for the
contacts and for the other pitches. This is a sample.
"""
import random
import sys
from functools import lru_cache
from math import comb, gcd

from legal import crooked_or_not, greedy, is_ap, progression
from walk import intrinsic_max, stock

CHECKS = {}  # name: [tests, violated, least slack]


def test(name, left, right):
    entry = CHECKS.setdefault(name, [0, 0, 10 ** 9])
    entry[0] += 1
    entry[1] += left > right
    entry[2] = min(entry[2], right - left)


def D3(j):
    return intrinsic_max(j) if j > 0 else 0


def new_triples(i, j):
    return i + j - 1 - ((i + j) % 2 == 0) if i * j > 0 else 0


def phi(v):
    return sum(gcd(v, x) == 1 for x in range(1, v))


@lru_cache(None)
def R(A, B, k):
    return sum(1 + i + j >= k for i in range(A) for j in range(B))


@lru_cache(None)
def price(n, l):
    """t and D_0."""
    N, m = n - 1, l - 1
    primes = [p for p in range(2, n) if phi(p) == p - 1]
    t = comb(m, 2)
    for k in range(2, N - 1):
        a, U = max(l, k + 2), comb(k, 2) - sum(comb(-(-k // p), 2) for p in primes if p < k)
        t = min(t, max((a - k) * U, (a - 1) * (a - k) - (a - 2)))
    shortfall, loss = 0, [0, 0]
    for g in range(2, m + 1):
        loss.append(max(0, t - sum(gcd(i, j) < g for j in range(g, g + m) for i in range(g, j))))
    for d in range(1, N // (m - 1) + 1):
        H = N // d
        b, rho = min(m - 1, H + 1 - m), H // (m - 1)
        if b >= 2:
            p = loss[b] if b == m - 1 else 0
            shortfall += 2 * b * p * min(3, rho)
            shortfall += 2 * min(2, rho) * sum(max(0, max(loss[j:b + 1]) - p) for j in range(1, b + 1))
        if d % 2 == 0:
            shortfall += m // 2 * (2 * N // d - 1)
    return t, shortfall


@lru_cache(None)
def A(i, j):
    return sum(gcd(u, v) == 1 for u in range(1, i + 1) for v in range(1, j + 1))


def M(i, j):
    return A(i, i) // 2 + A(j, j) // 2 + A(i, j)


@lru_cache(None)
def Delta(N, w):
    total = 0
    for d in range(1, N // 3 + 1):
        H, r, best = N // d, -(-w // d), 0
        for j in range(r, H + 1):
            for i in range(H - j + 1):
                less = A(r - 1, j) - A(r - 1, r - 1) - 1 if r >= 2 else 0
                best = max(best, 2 * R(i + 1, j + 1 - r, 4 - r) - M(i, j) + less)
        total += best
    return total


@lru_cache(None)
def contact_gain(g):
    """Gamma(g)."""
    divisors = [x for x in range(1, g + 1) if g % x == 0]
    return min(g - 1, sum(x % y != 0 and y % x != 0 for x in divisors for y in divisors))


@lru_cache(None)
def grid_reward(N, d, w, q, h, t, rooted):
    """eq:gridreward."""
    H, r = N // d, -(-w // d)

    def triples(k):
        return sum((k + 1 - v) * min(phi(v), t - h) for v in range(3, k + 1))

    known = max(M(i, s - i) for s in range(q + 1) for i in range(s + 1)) if rooted else 0
    return max([0] + [t * stock(k - r + 1, max(1, 4 - r)) - h * max(0, min(M(i, k - i) for i in range(k + 1)) - known)
                      - max(0, triples(k) - triples(q)) for k in range(max(3, r), H + 1)])


def random_family(n, z):
    pivot = z + random.randint(0, n - 1 - z) if random.random() < .8 else z
    pull, other, omitter, pool = random.random(), random.choice([0, .3, .8]), random.choice([8, 8, 9]), []
    for d in range(1, (n - 1) // 3 + 1):
        for a in range(n):
            for k in range(4, (n - 1 - a) // d + 2):
                x = progression(a, d, k)
                if x >> z & 1 or k >= omitter:
                    pool.append((random.random() - pull * (1 if d == 1 else other) * (a <= pivot <= a + (k - 1) * d), x))
    for _ in range(3000):
        x = crooked_or_not(n, [1, 1, 1, 2, 2, 3], 12, [1, 1, 2, 2, 3])
        rooted, k = x >> z & 1, x.bit_count()
        if k >= 4 and rooted or k >= omitter:
            pool.append((random.random() - .5 * random.random() - .4 * random.random() * (not rooted), x))
    return greedy(pool)


def ordinary_score(ordinary, w, l, t, h, J):
    """(score, gaps in the ordinary union, right extent beyond w, left extent of the rooted rows)"""
    rooted = [(a, b) for a, b, _ in ordinary if a <= 0 <= b]
    if not ordinary:
        return 0, 0, 0, 0
    j = max(b for _, b, _ in ordinary) - w
    if not rooted:
        i = w - min(a for a, _, _ in ordinary)
        slots = sum(max(0, t - new_triples(u, v)) for u in range(i + 1) for v in range(j + 1) if 1 + u + v >= l)
        return slots - D3(i + 1) - D3(j + 1), i + j, j, 0
    a, b = -min(a for a, _ in rooted), max(b for _, b in rooted)

    def reward(u, v):
        return max(0, t - new_triples(w - u, v - w) - h * (u < 0 and v > w))

    score = sum(reward(u, v) for u in range(-a, 1) for v in range(w, b + 1) if v - u >= 3)
    score += sum(reward(u, v) for u in range(1, w + 1) for v in range(w, w + j + 1) if v - u + 1 >= l)
    score -= D3(a + w + 1) + D3(j + 1) + h * (comb(a, 2) + comb(b, 2) + a * w)
    left = [J * (a + w - 2 - contact_gain(g)) if g <= a else 0 for g in range(1, a + 2)]
    left = [x + sum(reward(-i, w) for i in range(1, g) if i + w >= 3) for g, x in enumerate(left, 1)]
    right = [J * (b - 2 - contact_gain(g)) if g <= b else 0 for g in range(w + 1, b + 2)]
    right = [x + sum(reward(0, v) for v in range(w, g) if v >= 3) for g, x in enumerate(right, w + 1)]
    saved = max(0, min(left)) + max(0, min(right))
    if w:
        saved = min(saved, J * max(0, a + b - 1 - max(contact_gain(g) for g in range(1, w + 1))))
    return score - saved, a + w + j, j, a


def other_pitches(n, w, L, l, t, h, gaps, extent, rooted, avoid):
    """The smaller of the two bounds for the nonordinary reward."""
    N, first, second = n - 1, 0, 0
    for d in range(2, N // 3 + 1):
        H, r = N // d, -(-w // d)
        missing = stock(H + 1, l)

        def slots(sites):
            return max(0, 1 + sites // d - r)

        def omitting(sites):
            return R(w // d, slots(sites), l - (w % d != 0))

        def combine(u, v):
            return v if avoid and d % 2 == 0 else u if d == 2 else max(u, v)

        reward = grid_reward(N, d, w, gaps // d, h, t, rooted) + t * omitting(N - extent)
        first += combine(min(reward, t * stock(H + 1, 4)), t * missing)
        second += t * combine(R(1 + L // d, slots(N - L), 4 - r) + omitting(N - L), missing)
    return min(first, second)


def check(n, z, rows):
    """All inequalities for the rows, translated so that the given site is 0."""
    N, omitters = n - 1, [len(x) for x in rows if 0 not in x]
    if not omitters or min(omitters) < 8:
        return
    l = min(omitters)
    genuine = [(x[0], x[-1], x[1] - x[0]) for x in rows if is_ap(sum(1 << s - x[0] for s in x))]
    C = sum(0 in x and not is_ap(sum(1 << s - x[0] for s in x)) for x in rows)
    y = len(rows) - len(genuine) - C
    t, shortfall = price(n, l)
    W, V, base = comb(N, 2) + 3 * N // 4, l * (n - 2) - comb(l, 2), D3(n) + shortfall
    X, Y = set(), set()
    for a, b, d in genuine:
        sites = range(a, b + 1, d)
        if 0 in sites:
            X.update((u, v) for u in sites for v in sites if u < v and u and v)
        Y.update((u, v, x) for u in sites for v in sites if v > u for x in sites if x > v and v - u != x - v)
    test("C <= V", C, V)
    test("2C + X <= W", 2 * C + len(X), W)
    test("ty + Y <= D3 + D0", t * y + len(Y), base)
    test("3C + ty + Y <= D3 + D0 + 2N", 3 * C + t * y + len(Y), base + 2 * N)
    ordinary = [g for g in genuine if g[2] == 1]
    omitting = [g for g in ordinary if not g[0] <= 0 <= g[1]]
    F, O = sum(0 in range(a, b + 1, d) for a, b, d in genuine), len(omitting)
    for w in range(max([0] + [g[0] for g in genuine]), min(g[1] for g in genuine) + 1 if genuine else 1):
        Lambda, enclosing = 0, set()
        if O:
            p, q = min(g[0] for g in omitting), max(g[1] for g in omitting)
            Lambda = R(w - p, q - w, l) + 2 * (q - p + 1)
            enclosing = {(u, v) for a, b, _ in omitting for u in range(p, a) for v in range(b + 1, q + 1)}
        rest = len(X - enclosing)
        test("2(C + O) + X' <= W + min(2O, Lambda)", 2 * (C + O) + rest, W + min(2 * O, Lambda))
        test("2F - X' <= Delta", 2 * F - rest, Delta(N, w))
        avoid = any(d == 2 and a % 2 for a, _, d in genuine)
        for h in {(t - 3) // 2, 0, t * 10 // 100, t * 25 // 100, t * 35 // 100}:
            if 2 * h > t - 3:
                continue
            J = t - 3 - 2 * h
            score, gaps, _, extent = ordinary_score(ordinary, w, l, t, h, J)
            rooted = any(a <= 0 <= b for a, b, _ in ordinary)
            bound = score + other_pitches(n, w, z, l, t, h, gaps, extent, rooted, avoid) + J * V
            test("t(P + G') - hX - Y + JC", t * len(genuine) - h * len(X) - len(Y) + J * C, bound)
            test("t |F|, joint price", t * len(rows), base + 2 * N + h * W + bound)


if __name__ == '__main__':
    random.seed(1)
    for _ in range(int(sys.argv[1])):
        n = random.randint(15, 24)
        z = random.randrange(n)
        family = [[i for i in range(n) if x >> i & 1] for x in random_family(n, z)]
        check(n, z, [[i - z for i in x] for x in family])
        check(n, n - 1 - z, [[z - i for i in reversed(x)] for x in family])
    for name, (tests, violated, slack) in CHECKS.items():
        print(f'{name}: {tests} tests, {violated} violated, least slack {slack}')
    sys.exit(1 if any(violated for _, violated, _ in CHECKS.values()) else 0)
