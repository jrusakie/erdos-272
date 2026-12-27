"""repeat:smalllinear (repeat.tex): small rows that miss x and contain the pair {0,6}.

S is the set of sites off the pair that are repeated among these rows; it contains the hull of the
pair with each of its sites. The rows are the pair and a set D of two or three sites of S. The
program finds the largest value of (number of compatible sets D) - |S|, which must be at most 5.
"""
from itertools import combinations
from math import gcd

PAIR = {0, 6}
SITES = (-12, -6, -3, 2, 3, 4, 9, 12, 18)


def hull(sites):
    first, *rest = sorted(sites)
    g = 0
    for x in rest:
        g = gcd(g, x - first)
    return set(range(first, rest[-1] + 1, g))


def closed(sites):
    return all(hull(PAIR | {z}) - PAIR <= set(sites) for z in sites)


rows = [frozenset(D) for k in (2, 3) for D in combinations(SITES, k) if closed(D)]
compatible = {(a, b): hull(PAIR | a & b) == PAIR | a & b for a in rows for b in rows}


def largest(todo):
    if not todo:
        return 0
    first, *rest = todo
    return max(largest(rest), 1 + largest([b for b in rest if compatible[first, b]]))


sets = [set(S) for k in range(10) for S in combinations(SITES, k) if closed(S)]
excess = max(largest([D for D in rows if D <= S]) - len(S) for S in sets)
print(f'{len(rows)} rows, {len(sets)} sets S, largest excess {excess}')
raise SystemExit(0 if excess <= 5 else 1)
