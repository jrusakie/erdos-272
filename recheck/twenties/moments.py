"""five:quartet and five:pair (five/moments.tex), orders 20 to 27: the final arithmetic.

Exact rational arithmetic, written from the text. The bounds PHI are those of the article; the
program occupancy.cpp recomputes them. The names u, v, lambda, mu, Z, A, K, L, e are those of
the article.
"""
from fractions import Fraction as F
from math import comb


def B(n):
    return comb(n, 2) + (n + 3) // 4


def D(n):
    """Triples that are not APs."""
    return comb(n, 3) - (n - 1) ** 2 // 4


# n: (Q, bound for Phi)
QUARTET = {20: (48, 425), 21: (41, 476), 22: (32, 519), 23: (21, 563)}
# n: (u, v, lambda, mu, Z, strict bound for Phi, Q)
PAIR = {24: (17, 5, F(19, 50), F(2861, 50), 579, 1481, 22),
        25: (17, 5, F(19, 56), F(388, 7), 604, 1611, 19),
        26: (21, 6, F(7, 18), F(337, 6), 578, 1739, 19),
        27: (8, 0, F(4, 17), F(992, 17), 841, 1765, 0)}
failed = []


def report(n, **results):
    print(n, ', '.join(f'{name} {"yes" if value else "NO"}' for name, value in results.items()))
    if not all(results.values()):
        failed.append(n)


def quartet(n, Q, phi):
    total = D(n) + phi
    report(n, inequality=total < 9 * (B(n) + 1) - 6 * Q,
           common_pair=3 * B(n) + 2 + 2 * (n - 2) - 2 * Q < 3 * (B(n) + 1),
           no_quartet=total // 9 <= B(n) - 1)


def largest_discount(n, lam, mu, k):
    """The largest (mu h - lambda e)/16 for 9 D0 < h <= nA/4, or None if every h is excluded."""
    d0 = n - 2
    A = 5 * d0
    K, L = F(A * A, 2 * d0), 2 * (A - 5) - 5 * d0
    assert L > 0
    best = None
    for h in range(9 * d0 + 1, n * A // 4 + 1):
        right = ((K * h - 40 * d0) ** 2 / (4 * L) + 25 * (n * (n + 4) * d0 + 9 * k)
                 + 100 * d0 * k + (A * A - 250 * d0 - 625) * h)             # five:moment
        e = h * h - right / K - d0 * (d0 - 10)
        if e <= (3 * d0 + 3) * h:
            value = (mu * h - lam * e) / 16
            best = value if best is None else max(best, value)
    return best


def pair(n, u, v, lam, mu, Z, phi, Q):
    d0 = n - 2
    rows = [(1, 48, 3 + 9 * t) for t in range(3)] if n < 27 else []        # quartets
    rows.append((1, 48 - u, 3 * d0 + 3))                                   # with a core
    rows += [(2, 96 - v * max(0, t - 1), 12 + 8 * t) for t in range(5)]    # without a core
    discounts = [largest_discount(n, lam, mu, k) for k in ((0,) if n == 27 else (0, d0))]

    def bound(q, g):
        """A strict upper bound for 15|F| with q quartets, g of them genuine."""
        base = D(n) + 9 * q + 3 * g
        if n == 26:   # for h <= 9 D0 the quartets are removed and restored
            return max(base + phi + Z, D(n) + 1561 + 648 + 12 * q + 3 * g)
        return base + phi + max(Z, 27 * d0)

    target = 15 * (B(n) + 1)
    few = max(bound(q, g) for q in range(Q + 1) for g in range(q + 1))
    shared = max(bound(q, g) for q in range(n - 1) for g in range(min(q, 6) + 1))
    print(n, 'largest discount at h > 9 D0:',
          ', '.join(f'{float(x):.4f}' for x in discounts), 'against Z =', Z)
    report(n, row_inequalities=all(F(c, w) + lam * a <= mu for w, c, a in rows),
           coefficients=max(a for _, _, a in rows) <= 3 * d0 + 3,
           no_common_site=(n - 1) * d0 // 3 <= 9 * d0,
           discount=all(x is None or x <= Z for x in discounts),
           few_quartets=few <= target,
           common_pair=n == 27 or shared <= target,
           no_quartet=bound(0, 0) <= 15 * B(n))


for order, values in QUARTET.items():
    quartet(order, *values)
for order, values in PAIR.items():
    pair(order, *values)
raise SystemExit(1 if failed else 0)
