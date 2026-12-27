"""Prices for rows of size at least six (article, six.tex, 37 <= n <= 79).

usage: pricing.py gains        U_d of six:pitch: against all downsets (360 cases), and the author's pitch.rs (160)
       pricing.py families     six:pitch on random legal families of genuine rows, 20 <= n <= 33
       pricing.py debits       three catalogues of section 20.1 against the receipts of the checker; eight
                               debits E(n,k,p,q) against the author's; the sum 292 of six:gain6
       pricing.py prefix       the three lines of six:prefix, 50 <= n <= 79
       pricing.py control      with the price raised by one, "families" must find a violation

Written from the text; whether before or after reading the author's program was not recorded. The author's
modules in ../../checker/check are used for the comparisons, and in "prefix" also for the bound on J of
labels:bound (large.labels.upper) and for the catalogues of its three debits.
"""
import hashlib
import json
import random
import sys
from functools import cache
from itertools import combinations
from math import comb, gcd

import tools
from tools import CHECK, bill, crooked_triples, is_ap, shapes, sites, stock, target, verdict

from common import launch                   # noqa: E402  the author's modules
from large.labels import upper              # noqa: E402
from six import prices                      # noqa: E402


def gains():
    small = [(t, k, u, d) for t in (6, 8, 9) for k in (4, 5, 6, 7) for u in (1, 5, 9, 15, 33) for d in range(1, 7)]
    assert tools.gains(small) == tools.gains(small, 'brute')
    print(f'gains: the recurrence and all downsets agree in {len(small)} cases')
    large = [(1 + 78 // d, k, u, d) for d in range(1, 14) for k in (6, 7, 8, 9) for u in (0, 3, 8, 15, 21, 33, 42, 67)
             if (d + k + u) % 3 == 0 or d == 1]
    own = tools.gains(large)
    assert all(row == prices.table(k, d, u, 79) for row, (_, k, u, d) in zip(own, large))
    print(f'gains: equal to pitch.rs in {len(large)} cases on 79 sites')


def families(raised=0, number=1200):
    """The left side sum of max_u (u P_d - U_d(u)) is at most the number of crooked triples in rows' hulls."""
    random.seed(7)
    least, tested = None, 0
    for n, k in ((20, 5), (24, 6), (28, 5), (28, 6), (33, 7)):
        prices_u, steps = range(2 * n + 1), range(1, 1 + (n - 1) // (k - 1))
        values = tools.gains([(1 + (n - 1) // d, k, u, d) for d in steps for u in prices_u])
        U = {(d, u): values[i * len(prices_u) + u][-1] for i, d in enumerate(steps) for u in prices_u}
        hulls = []
        for x, y, z in combinations(range(n), 3):
            g = gcd(y - x, z - x)
            if (z - x) // g > 2:
                hulls.append(sum(1 << u for u in range(x, z + 1, g)))
        aps = [(d, sum(1 << x + d * i for i in range(size))) for d in steps
               for size in range(k, 1 + (n - 1) // d + 1) for x in range(n - d * (size - 1))]
        for _ in range(number):
            centred, site = random.random() >= .4, random.randrange(n // 4, 3 * n // 4 + 1)
            weight = {d: random.choice((0, .2, 1, 1, 3)) for d in steps}
            order = [(random.random()**(1 / weight[d]), d, row) for d, row in aps
                     if weight[d] and (not centred or row >> site & 1)]
            order.sort(reverse=True)
            limit = random.choice((5, 20, 60, 400))
            if random.random() < .5:
                order.sort(key=lambda t: -t[2].bit_count() + 4 * random.random())
            family = []
            for _, d, row in order:
                if len(family) < limit and all(row & x and is_ap(row & x) for _, x in family):
                    family.append((d, row))
            count = {d: sum(e == d for e, _ in family) for d, _ in family}
            covered = sum(any(row & hull == hull for _, row in family) for hull in hulls)
            bound = sum(max(u * c - U[d, u] for u in prices_u) + raised * c for d, c in count.items())
            tested += 1
            least = min(least, covered - bound) if tested > 1 else covered - bound
    print(f'families: {tested}, least margin {least}')
    return least >= 0


def longest_run(mask):
    """The size of a longest AP in the set."""
    x = sites(mask)
    best = 1
    for i, a in enumerate(x):
        for b in x[i + 1:]:
            size = 2
            while mask >> b + (size - 1) * (b - a) & 1:
                size += 1
            best = max(best, size)
    return best


@cache
def catalogue(n, k, p):
    """(R, f(R), distance to an AP) for the crooked sets with f(R) < p, up to translation."""
    found = [(row, f, row.bit_count() - longest_run(row)) for row, f in shapes(n, k, p) if f]
    return sorted(found)


def exceptions():
    """The sum of six:gain6 for the rows of at least 7 sites at distance at least two, on 49 sites."""
    normal = set()
    for row, f, distance in catalogue(49, 7, 21):
        if distance >= 2:
            x = sites(row)
            assert len(x) == 7
            normal.add((21 - f, tuple(y // gcd(*x) for y in x)))
    bounds = []
    for g in range(1, 49):
        last = 48 // g
        rows = sorted((r for r in normal if r[1][-1] <= last), reverse=True)
        if not rows:
            break
        best = 0
        for gain, x in rows:
            fixed, classes, total = sum(1 << y for y in x), [], gain
            for value, y in rows:
                for shift in range(last - y[-1] + 1):
                    row = sum(1 << z + shift for z in y)
                    if row == fixed or not is_ap(row & fixed):
                        continue
                    for group in classes:
                        if not any(is_ap(row & other) for other in group):
                            group.append(row)
                            break
                    else:
                        classes.append([row])
                        total += value
            best = max(best, total)
        bounds.append(best)
    return len(normal), bounds


def short_rows(n, k, a):
    """X(n,k,a) of (six:short): rows of sizes a, ..., k-1 that share a pair."""
    if a == k:
        return 0
    return n - 2 + max(sum(max(0, min(j - g // d, 2 + (n - 1) // d - j))
                           for d in range(1, g + 1) if g % d == 0 for j in range(a, k)) for g in range(1, n))


def debits():
    receipts = json.loads((CHECK / 'common' / 'receipts.json').read_text())
    for domain in ((49, 7, 21), (79, 6, 15), (79, 7, 21)):
        rows = catalogue(*domain)
        body = ''.join('%d %d %d\n' % row for row in rows).encode()
        count, digest, *_ = receipts['%d %d %d' % domain]
        assert (count, digest) == (len(rows), hashlib.sha256(body).hexdigest())
        print(f'debits: catalogue {domain}: {len(rows)} sets, as in the receipt')
    for n in (49, 61, 72, 79):
        for k, p, q in ((7, 21, 15), (6, 15, 10)):
            own = bill(catalogue(79, k, p), n, p, q)
            assert own == prices.extra(n, k, p, q)
            print(f'debits: E({n},{k},{p},{q}) = {own}, as in the checker')
    number, bounds = exceptions()
    assert (number, bounds) == (38, [88, 88, 60, 30, 14, 12])
    margins = [21 * (target(n) - short_rows(n, 7, 4)) - crooked_triples(n) - 5213 - sum(bounds) for n in range(37, 50)]
    late = [15 * target(n) - crooked_triples(n) - u for n, u in ((37, 2151), (38, 2517))]
    print(f'debits: {number} exceptions, {bounds}, sum {sum(bounds)}, least margin {min(margins)}; at price 15 {late}')
    assert min(margins) == 27 and late == [558, 99]


def prefix():
    for first, last, k, p, q, shortest, debit in ((50, 65, 8, 32, 21, 4, 915), (66, 79, 9, 40, 28, 4, 1129),
                                                  (66, 72, 8, 33, 21, 8, 1860)):
        assert bill(prices.catalogue(prices.executable('shapes'), 79, k, p), last, p, q) == debit
        ordinary = tools.gains([(last, k, u, 1) for u in range(max(p, 2 * last) + 1)])
        larger = {d: tools.gains([(1 + (last - 1) // d, k, p, d)])[0] for d in range(2, 1 + (last - 1) // (k - 1))}
        least = None
        for n in range(first, last + 1):
            family = target(n) - short_rows(n, k, shortest)
            others = sum(larger[d][(n - 1) // d] for d in range(2, 1 + (n - 1) // (k - 1)))
            for low in range(0, stock(n, k) + 1, 10):           # at least low and at most high ordinary rows
                high = min(stock(n, k), low + 9)
                own = min(ordinary[u][n - 1] + (p - u) * (high if u <= p else low) for u in range(max(p, 2 * n) + 1))
                margin = (p * family - crooked_triples(n) - debit - (p - q) * upper(n, k, low, 15, k, 0, 1)
                          - own - others)
                least = min(least or (margin, n, low), (margin, n, low))
        print(f'prefix: {first} <= n <= {last}, k {k}, prices {p} {q}, debit {debit}: least margin %d at n = %d, P >= %d' % least)
        assert least[0] > 0


def main(words):
    if words == ['control']:
        return 0 if families(raised=1, number=100) else 1
    if len(words) != 1 or words[0] not in ('gains', 'families', 'debits', 'prefix'):
        raise SystemExit(__doc__)
    good = globals()[words[0]]()
    launch.finish()
    return 1 if good is False else 0


if __name__ == '__main__':
    raise SystemExit(verdict(main(sys.argv[1:])))
