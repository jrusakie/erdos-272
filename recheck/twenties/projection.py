"""repeat:projection (repeat.tex): the final inequality, for all degree lists on a quartet.

d runs through the degrees of the four sites, at most 13, with d1+d2+d3+d4-3 >= 21. The value is
twelve times (left side - right side) at pair degrees one, less the largest possible decreases.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement

WEIGHT = dict(zip(range(1, 14), (0, 0, 2, 3, 3, 4, 4, 4, 6, 6, 7, 7, 7)))


def margin(d):
    size = sum(d) - 3
    w = [x * WEIGHT[x] for x in d]
    total = sum(WEIGHT[x] for x in d) ** 2
    pairs = [a * b for a, b in combinations(w, 2)]
    value = 12 * (sum(x * WEIGHT[x] ** 2 for x in d) + 2 * sum(pairs) - size * total)
    decreases = [Fraction(24 * p, r * (r + 1)) - 12 * total for p in pairs for r in (1, 2, 3)]
    decreases = sorted((x for x in decreases if x > 0), reverse=True)
    return value - sum(decreases[:size - 21])


cases = [d for d in combinations_with_replacement(range(1, 14), 4) if sum(d) >= 24]
least = min((margin(d), d) for d in cases)
print(f'{len(cases)} cases, least value {least[0]} at degrees {least[1]}')
raise SystemExit(0 if least[0] > 0 else 1)
