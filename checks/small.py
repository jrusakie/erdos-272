#!/usr/bin/env python3
"""Exhaustive check of t(n) = C(n,2) + ceil(n/4) for small n, from the definition alone.

usage: python3 checks/small.py [N]      (default 9, a few seconds)

Vertices are the subsets of {1,...,n}. Two different subsets are adjacent if their intersection is a nonempty
arithmetic progression. A family as in the problem is a clique, so t(n) is the clique number. It is found by a
complete branch and bound: a branch is left only if a proper colouring of its candidates has too few colours.
The program also checks Szabo's family, member by member, for every n up to 25.
It shares no code with the rest of the package.
"""
import sys
from itertools import combinations

def progression(s):
    """Is the set of integers s a nonempty arithmetic progression?"""
    s = sorted(s)
    return len(s) > 0 and all(s[i+1] - s[i] == s[1] - s[0] for i in range(len(s) - 1))

def value(n):
    return n*(n - 1)//2 + (n + 3)//4

def clique_number(n):
    sets = [frozenset(i + 1 for i in range(n) if m >> i & 1) for m in range(2**n)]
    size = len(sets)
    adjacent = [0]*size
    for i, j in combinations(range(size), 2):
        if progression(sets[i] & sets[j]):
            adjacent[i] |= 1 << j
            adjacent[j] |= 1 << i
    best, nodes, witness = 0, 0, []
    def colour(candidates):
        """Vertices in order of colour, with the number of colours used up to each of them."""
        out, k = [], 0
        while candidates:
            k += 1
            free = candidates
            while free:
                v = free.bit_length() - 1
                out.append((v, k))
                candidates &= ~(1 << v)
                free &= ~(1 << v) & ~adjacent[v]
        return out
    def extend(clique, candidates):
        nonlocal best, nodes, witness
        nodes += 1
        if len(clique) > best:
            best, witness = len(clique), list(clique)
        for v, k in reversed(colour(candidates)):
            if len(clique) + k <= best:
                return
            extend(clique + [v], candidates & adjacent[v])
            candidates &= ~(1 << v)
    extend([], (1 << size) - 1)
    return best, nodes, [sorted(sets[v]) for v in witness]

def szabo(n):
    """The family of the lower bound, on the integers -a..b with a = (n-1)//2, b = n-1-a."""
    a = (n - 1)//2
    others = [x for x in range(-a, n - a) if x]
    family = {frozenset({0})} | {frozenset({0, x}) for x in others} | {frozenset({0, x, y}) for x, y in combinations(others, 2)}
    for d in range(1, (n - 1)//4 + 1):
        family -= {frozenset({-2*d, 0, d}), frozenset({-d, 0, 2*d})}
        family |= {frozenset({-2*d, -d, 0, d}), frozenset({-d, 0, d, 2*d}), frozenset({-2*d, -d, 0, d, 2*d})}
    return family

if __name__ == '__main__':
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    ok = True
    for n in range(1, top + 1):
        found, nodes, family = clique_number(n)
        assert all(progression(set(x) & set(y)) for x, y in combinations(family, 2)) and len(family) == found
        ok &= found == value(n)
        print(f'n={n}  exhaustive maximum {found}  formula {value(n)}  nodes {nodes}  {"ok" if found == value(n) else "DIFFERENT"}', flush=True)
    for n in range(1, 26):
        family = szabo(n)
        assert len(family) == value(n) and all(progression(x & y) for x, y in combinations(family, 2)), n
    print('Szabo family checked member by member for n = 1..25')
    if not ok: sys.exit(1)
    print('PASS small orders')
