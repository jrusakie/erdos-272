"""The joint correction for deletion distances one and two (large:two), from the article.

The list contains all rows that are an AP of k sites with one or two further sites and have fewer
intrinsic triples than their price. certificates.py compares two_refund with the checker.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, lcm

from walk import ap_triples, two_fee


def is_ap(sites):
    s = sorted(sites)
    return len(s) < 3 or all(b - a == s[1] - s[0] for a, b in zip(s, s[1:]))


def full_triples(row):
    """The triples of the row whose hull it contains."""
    return sum(all(u in row for u in range(x, z + 1, gcd(y - x, z - x))) for x, y, z in combinations(sorted(row), 3))


@lru_cache(None)
def shapes(k, extra):
    """{row: its full triples that are not in the core} for the cores 0..k-1 with `extra` further sites
    that the article lists, scaled to integers, and their reflections."""
    core, rows = [Fraction(i) for i in range(k)], []

    def halves(a, b):
        return [Fraction(2 * i + 1, 2) for i in range(a, b)]

    if extra == 1:
        rows = [(-h,) for h in range(2, k)] + [(x,) for x in halves(0, k - 1)]
    else:
        for h in range(2, k):
            rows += [(-h, y) for r in range(h, 2 * k - 1) for y in (-r, k - 1 + r) if y != -h]
            rows += [(-h, x) for x in halves(-h, k - 1)]
        rows += combinations(halves(1 - k, 2 * k - 2), 2)
        rows += [(i + Fraction(r, 3), i + Fraction(2 * r, 3)) for r in range(1, k) if r % 3 for i in range(k - r)]
    result = {}
    for more in rows:
        row = core + [Fraction(x) for x in more]
        scale = lcm(*(x.denominator for x in row))
        row = frozenset(int(x * scale) for x in row)
        count = full_triples(row) - comb(k, 3)
        for image in (row, {-x for x in row}):
            result[frozenset(x - min(image) for x in image)] = count
    return result


@lru_cache(None)
def steps(m, first, last, price, full):
    """The excess of all rows at one site and one pitch, as steps (width, amount)."""
    excess = {}

    def add(k, extra, amount):
        for row, count in shapes(k, extra).items():
            value = amount(count)
            if value > 0:
                excess[row] = max(excess.get(row, 0), value)

    for k in range(m - 1, 22):
        if price:
            fee = min(price, comb(k, 2) if full else ap_triples(k))
            add(k, 1, lambda count: fee - comb(k, 2) + count)
    for k in range(first, last + 1):
        add(k, 2, lambda count: two_fee(k) - k * k + count)
    # Two rows of one class may not occur together: their intersection is not an AP. The classes
    # are formed greedily, with rows in decreasing order of excess.
    top = max(map(max, excess), default=0)
    rooted = [(e, max(row), sum(1 << x - u + top for x in row)) for row, e in excess.items() for u in range(max(row) + 1)]
    classes = []

    @lru_cache(None)
    def compatible(common):
        return common != 0 and is_ap([i for i in range(common.bit_length()) if common >> i & 1])

    for item in sorted(rooted, reverse=True):
        for group in classes:
            if not any(compatible(item[2] & other[2]) for other in group):
                group.append(item)
                break
        else:
            classes.append([item])
    result = []
    for group in classes:
        most = 0
        for width in range(1, top + 1):
            now = max([most] + [e for e, w, _ in group if w == width])
            if now > most:
                result.append((width, now - most))
            most = now
    return result


def two_refund(n, m, first, last, price, full=False):
    return sum((n - 1) // width * amount for width, amount in steps(m, first, last, price, full))
