"""twenties:labels (twenties/supports.tex): the case d = 2, on 27 sites.

T is an AP triple contained in exactly two quartets and P the pair of their fourth sites. Every small
row missing T contains P. For each P and each set A of sites repeated among these rows the
program adds

  - the largest total gain of compatible rows inside P + A,
  - 8 for each of the 22 - |A| other sites,
  - for each site z outside P + A the largest gain over 8 of a quintuple P + {z,u,v}, u, v in A.

The maximum must be at most 257. It also checks that a crooked quintuple gains at most ten.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd

N = 27


@lru_cache(None)
def hull(sites):
    first, *rest = sorted(sites)
    g = 0
    for x in rest:
        g = gcd(g, x - first)
    return frozenset(range(first, rest[-1] + 1, g)) if rest else sites


def is_ap(sites):
    return hull(sites) == sites


@lru_cache(None)
def gain(row):
    """Price 5 for a quartet, 14 for a quintuple, less the triples whose hull is missing."""
    missing = sum(not hull(frozenset(t)) <= row for t in combinations(row, 3))
    return (5 if len(row) == 4 else 14) - missing


def heaviest(rows):
    """The largest total gain of a compatible family."""
    if not rows:
        return 0
    first, *rest = rows
    return max(heaviest(rest), gain(first) + heaviest([r for r in rest if is_ap(first & r)]))


def bound(P, A):
    rows = [P | set(D) for k in (2, 3) for D in combinations(A, k)
            if all(hull(P | {z}) <= P | set(D) for z in D)]
    rows = sorted((r for r in rows if gain(r) > 0), key=gain, reverse=True)
    pairs = [(u, v) for u, v in combinations(A, 2)]
    extra = 0
    for z in set(range(N)) - P - set(A):
        mixed = [P | {z, u, v} for u, v in pairs]
        extra += max([0] + [gain(r) - 8 for r, (u, v) in zip(mixed, pairs)
                            if hull(P | {u}) <= r and hull(P | {v}) <= r])
    return heaviest(rows) + 8 * (22 - len(A)) + extra


def main():
    crooked = max(gain(r) for r in (frozenset((0,) + c) for c in combinations(range(1, 19), 4))
                  if not is_ap(r))
    print('largest gain of a crooked quintuple', crooked)
    best = 0
    for pair in combinations(range(N), 2):
        if sum(pair) > N - 1:                              # reflection
            continue
        P = frozenset(pair)
        near = [z for z in range(N) if z not in P and len(hull(P | {z})) <= 4]
        for k in range(len(near) + 1):
            for A in combinations(near, k):
                if all(hull(P | {z}) <= P | set(A) for z in A):
                    best = max(best, bound(P, A))
    print('largest total', best)
    return 0 if crooked <= 10 and best <= 257 else 1


if __name__ == '__main__':
    raise SystemExit(main())
