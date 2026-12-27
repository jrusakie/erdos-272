"""Brute force against the counts of positions in section "Minimum size four" (article, four.tex).

usage: geometry.py counts        F, O, G' of the author's four/geometry.py, for 1500 random positions
       geometry.py weights       D_h of the same file, for every h at n = 24, 28, 37
       geometry.py covered       its deduction for ordinary rows through h, for 6000 random families
       geometry.py quartets      the bound E of colour.cpp, for 14 random positions on 30 sites
       geometry.py control       "covered" with the deduction raised by one: violations are required

Written from the text; whether before or after reading the author's program was not recorded.
"""
import random
import sys
from itertools import combinations
from math import gcd

from boxes import pair_weight
from tools import Server, verdict

from common import launch                   # noqa: E402  the author's modules
from four import geometry                   # noqa: E402


def counts():
    def brute(n, m, c, h, s, z):
        s = max(s, m)
        F = O = larger = 0
        for d in range(1, (n - 1) // (m - 1) + 1):
            most = 0
            for r in range(d):
                if d > 1 and z < 6 and (r - z) % gcd(d, 6):
                    continue
                count = 0
                for i in range(r, c + 1, d):
                    for j in range(i + d * (m - 1), n, d):
                        if j < c:
                            continue
                        contains, long = i <= h <= j and (h - i) % d == 0, (j - i) // d + 1 >= s
                        count += contains or long
                        if d == 1:
                            F += contains
                            O += long and not contains
                most = max(most, count)
            if d > 1:
                larger += most
        return F, O, larger

    random.seed(3)
    for _ in range(1500):
        n, m = random.choice((20, 24, 28, 33)), random.choice((4, 5, 6))
        x = n, m, random.randrange(n), random.randrange(n), random.randrange(m, 12), random.randrange(7)
        assert brute(*x) == geometry.inventory(*x), x
    print('counts: 1500 positions, equal')


def weights():
    for n in (24, 28, 37):
        for kind in (0, 4, 5, 6):
            pairs = {(a, b): pair_weight(kind, a, b) for a, b in combinations([x for x in range(-n, n) if x], 2)}
            for h in range(n):
                inside = [(pair, v) for pair, v in pairs.items() if -h <= pair[0] and pair[1] < n - h]
                total = sum(v + (kind == 0 and v == 0) for _, v in inside)
                assert total == geometry.capacity(n, h, kind), (n, kind, h)
    print('weights: 12 tables, equal')


def covered(raised=0):
    random.seed(4)
    tables, least, tested = {}, None, 0
    for _ in range(6000):
        n, m = random.choice((18, 24, 28)), random.choice((4, 5, 6))
        kind = random.choice((0, 4)) if m == 4 else m
        w = random.randrange(n // 2)
        h = random.randrange(n - w)
        if (n, kind) not in tables:
            tables[n, kind] = [(max(0, -a), max(0, b), pair_weight(kind, a, b))
                               for a, b in combinations([x for x in range(-n, n) if x], 2)]
        rows = [(x, y) for x in range(h + 1) for y in range(w, n - h) if x + y + 1 >= m]        # [-x,y]
        if not rows:
            continue
        if random.random() < .6:
            a, b = random.choice(rows)
            rows = [(x, y) for x, y in rows if x <= a and y <= b]
        family = random.sample(rows, random.randint(1, len(rows)))
        reach = [max((y for x, y in family if x >= i), default=-1) for i in range(n)]
        weight = sum(v for x, y, v in tables[n, kind] if x < n and reach[x] >= y)
        margin = weight - geometry.protected(n, m, kind, w)[len(family)] - raised
        least = margin if least is None else min(least, margin)
        tested += 1
    print(f'covered: {tested} families, least margin {least}')
    return least >= 0


def quartets():
    def is_ap(x):
        x = sorted(x)
        return len(x) > 0 and len({b - a for a, b in zip(x, x[1:])}) <= 1

    def colour(x):
        return ((x > 0) + (x & -x).bit_length() - 1) % 2

    random.seed(5)
    n, server, values = 30, Server('colour'), []
    for _ in range(14):
        c, z = random.randrange(8, 22), random.randrange(6)
        h, s = random.randrange(max(0, c - 6), min(n, c + 7)), random.choice((5, 6, 8))
        p, g = random.choice((0, 70, 100, 130, 150)), random.choice((0, 25, 60, 80))
        genuine = {}
        for d in range(1, n // 3 + 1):
            for r in range(d):
                if (r - z) % gcd(d, 6) == 0:
                    line = range(r, n, d)
                    genuine[d, r] = [set(line[i:j]) for i in range(len(line)) for j in range(i + 4, len(line) + 1)
                                     if line[i] <= c <= line[j - 1] and (h in line[i:j] or j - i >= s)]
        equal, opposite, equal_of_two = set(), set(), set()
        for triple in combinations([x for x in range(n) if x != h], 3):
            row = {*triple, h}
            aps = [pair for pair in combinations(triple, 2) if is_ap((*pair, h))]
            if is_ap(row) or not min(row) <= c <= max(row) or not aps:
                continue
            compatible = {x: sum(is_ap(row & other) for other in rows) for x, rows in genuine.items()}
            larger = sum(max(v for (e, _), v in compatible.items() if e == d) for d in range(2, n // 3 + 1))
            if compatible[1, 0] < p or larger < g:
                continue
            same, = [x for x in combinations(triple, 2) if colour(x[0] - h) == colour(x[1] - h)]
            equal.add(same)
            if len(aps) == 1:
                opposite.update(x for x in combinations(triple, 2) if x != same and x not in aps)
            else:
                equal_of_two.add(same)
        own = min(len(equal), len(opposite) + len(equal_of_two))
        server.ask('position', n, 4, c, z)
        assert server.ask('quartets', s, h, p, g) == (own, n, 4, c, z)
        values.append(own)
    server.close()
    print(f'quartets: 14 positions, equal: {values}')


def main(words):
    if words == ['control']:
        return 0 if covered(1) else 1
    if len(words) != 1 or words[0] not in ('counts', 'weights', 'covered', 'quartets'):
        raise SystemExit(__doc__)
    good = globals()[words[0]]()
    launch.finish()
    return 1 if good is False else 0


if __name__ == '__main__':
    raise SystemExit(verdict(main(sys.argv[1:])))
