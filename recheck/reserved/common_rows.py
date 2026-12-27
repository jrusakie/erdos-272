"""pairs.tex, "Paying for the common rows": the inequality for a reserved row, for gaps g <= 78.

For every divisor-closed set D of divisors of g that contains xi = g/2 or g/3 (when 2d <= g), with
bd(D) the least divisors outside D and C_u(xi) the cover number after the choice of xi,

    |bd D| + 2 sum_{u in D} C_u(xi)  <=  sum_{b in D, b > 1} phi(b).

C_u(xi) counts the multiples r of u in D with gcd(r,xi) = u, plus a least vertex cover of the
pairs of the remaining ones with gcd u. Written from the text of the article.
"""
from itertools import combinations
from math import gcd, lcm


def phi(b):
    return sum(gcd(i, b) == 1 for i in range(1, b + 1))


def closed_sets(divisors):
    """All divisor-closed subsets that contain 1."""
    found = [frozenset([1])]
    for b in divisors[1:]:
        below = [q for q in divisors if q < b and b % q == 0]
        found += [D | {b} for D in found if all(q in D for q in below)]
    return found


def cover_number(edges):
    vertices = sorted({v for e in edges for v in e})
    for k in range(len(vertices) + 1):
        for chosen in combinations(vertices, k):
            if all(a in chosen or b in chosen for a, b in edges):
                return k


def cost(D, xi):
    """The sum of C_u(xi) over u in D."""
    total = 0
    for u in D:
        above = [r for r in D if r % u == 0 and r != u]
        forced = {r for r in above if gcd(r, xi) == u}
        edges = [(a, b) for a, b in combinations(above, 2)
                 if gcd(a, b) == u and a not in forced and b not in forced]
        total += len(forced) + cover_number(edges)
    return total


def main():
    cases, least = 0, None
    for g in range(4, 79):
        divisors = [i for i in range(1, g + 1) if g % i == 0]
        orders = {g // d for d in (2, 3) if g % d == 0 and 2 * d <= g}
        for D in closed_sets(divisors) if orders else ():
            span = lcm(*D)
            boundary = [b for b in divisors if span % b == 0 and b not in D
                        and all(q in D for q in divisors if q < b and b % q == 0)]
            for xi in orders & D:
                margin = sum(phi(b) for b in D if b > 1) - len(boundary) - 2 * cost(D, xi)
                cases += 1
                least = margin if least is None else min(least, margin)
                if margin < 0:
                    print('violated:', g, xi, sorted(D), margin)
    print(f'{cases} cases, least margin {least}')
    return 0 if least >= 0 else 1


if __name__ == '__main__':
    raise SystemExit(main())
