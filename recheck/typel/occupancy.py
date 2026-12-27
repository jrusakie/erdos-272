"""Certificates for occupied hulls: lemma five:six, and the quintuples at order 28 (article, five.tex,
five/occupancy.tex and five/quintuples.tex).

usage: occupancy.py six [N ...]        the bounds U of five:six on the given orders
       occupancy.py quintuples         the 68 certificates for n = 28 (section "Prices for the quintuples")
       occupancy.py control            the first bound of five:six must fail when U is lowered by one

Written from the text; whether before or after reading the author's program was not recorded. The files
rows<n>.xz and prices28.xz in ../../checker/check/five are read as certificates only. The rows, their
gains, the hulls and every inequality are generated and checked here. "quintuples" takes from the
article lemma five:105 (a simple collection of 105 quintuples has a common site), of which simple.cpp
checks only the finite data.
"""
import lzma
import sys
from collections import defaultdict, namedtuple
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, floor, gcd, lcm

from tools import CHECK, crooked_triples, is_ap, pitch, rows, sites, target, verdict

# n: price, U
BOUNDS = {28: (14, 1381), 29: (14, 1558), 30: (14, 1698), 31: (14, 1896), 32: (14, 1640), 33: (14, 1793),
          34: (14, 1756), 35: (15, 2273), 36: (15, 2208), 37: (15, 2151), 38: (15, 2517), 49: (21, 5213)}
Certificate = namedtuple('Certificate', 'test key a b p q extra scale records')
CONFLICT, ALL_OWNERS, RESIDUE, STEP = 1, 2, 3, 4        # kinds of inequalities; 0 depends on the lists


def read(name):
    data = lzma.decompress((CHECK / 'five' / name).read_bytes())
    at = 0

    def number():
        nonlocal at
        value = shift = 0
        while True:
            byte = data[at]
            at += 1
            value |= (byte & 127) << shift
            shift += 7
            if byte < 128:
                return value

    def increasing():
        last, result = 0, []
        for _ in range(number()):
            last += number()
            result.append(last)
        return result

    while at < len(data):
        test, *head, count = [number() for _ in range(9)]
        records = []
        for _ in range(count):
            times, kind = number(), number()
            assert kind <= 4
            first = increasing() if kind <= 2 else [number()] if kind == STEP else []
            records.append((times, kind, first, increasing() if kind <= 2 else []))
        yield Certificate(test, *head, records)


def progressions(n):
    """The APs of at least four terms, with their steps."""
    found = {}
    for first in range(n):
        for d in range(1, n):
            mask = 0
            for x in range(first, n, d):
                mask |= 1 << x
                if mask.bit_count() >= 4:
                    found[mask] = d
    return found


def triples(n):
    """The triples that are not APs, with their hulls."""
    for x, y, z in combinations(range(n), 3):
        g = gcd(y - x, z - x)
        if (z - x) // g > 2:
            yield 1 << x | 1 << y | 1 << z, sum(1 << u for u in range(x, z + 1, g))


def occupancy(n, aps, gain, cost, item, fixed=0, unique=lambda hull: False, special=None):
    """An upper bound for Phi of five:occupancy, by (five:residue), after checking each inequality.

    gain: positive gains p_R - f(R) of the candidate rows. cost: weights u_H of the hulls. The variables
    are the rows (their masks), the hulls (negative masks) and the residues (from 1 << n on), in
    increasing order. With `fixed`, at least two of the quintuples containing this four-term AP belong
    to the family, and rows missing it share two sites. unique(H): at most one quintuple contains H.
    special: the list of all four-term APs, if `fixed` has the largest number of quintuples.
    """
    a, b, scale = item.a, item.b, item.scale
    assert scale > 0 and 0 <= a <= b < n
    top = 1 << n
    own = {row: g for row, g in gain.items() if min(sites(row)) <= b and max(sites(row)) >= a}
    period = lcm(1, *(aps[row] for row in own if row in aps))
    rest = {row: g * scale for row, g in own.items()}
    rest.update({-hull: -c * scale for hull, c in cost.items()})
    rest.update({top + j: 0 for j in range(period)})
    names = sorted(rest)
    owners = {row for row in own if fixed and row & fixed == fixed and row.bit_count() == 5}
    if fixed:
        assert all(fixed | 1 << x in gain for x in range(n) if not fixed >> x & 1)

    def conflict(x, y):
        common = abs(x) & abs(y)
        if x < 0 or y < 0:
            return (x > 0 or y > 0) and common != 0 and not is_ap(common)
        if not is_ap(common) or (fixed and not x & fixed and not y & fixed and common.bit_count() < 2):
            return True
        return x.bit_count() == 5 == y.bit_count() and common.bit_count() == 4 and unique(common)

    def exclusive(terms):
        assert len(set(terms)) == len(terms) and all(x < top for x in terms)
        assert all(conflict(x, y) for x, y in combinations(terms, 2))

    paid = 0
    for times, kind, first, second in item.records:
        assert times > 0
        left, right = [names[i] for i in first], [names[i] for i in second]     # sum(left) - sum(right) <= bound
        if kind == CONFLICT:
            assert not right
            exclusive(left)
            paid += times
        elif kind == ALL_OWNERS:                                                # -sum(owners) <= -2
            assert fixed and not left and set(right) == owners and len(right) == len(owners)
            paid -= 2 * times
        elif kind == RESIDUE:
            left = [top + j for j in range(period)]
            paid += times
        elif kind == STEP:
            row, = left
            assert row in own and row in aps
            right = [top + j for j in range(period) if (j - max(sites(row))) % aps[row] == 0]
        elif len(right) == 1 and right[0] < 0:                                  # conflicting rows in a hull
            exclusive(left)
            assert left and all(abs(x) & -right[0] == -right[0] for x in left)
        elif special and right and set(right) == owners and len(right) == len(owners):
            # Quintuples with a common four-term AP are at most as many as those with `fixed`.
            assert left and len(set(left)) == len(left) and all(x in own and x.bit_count() == 5 for x in left)
            common = top - 1
            for x in left:
                common &= x
            assert any(common & hull == hull for hull in special)
        else:                                                                   # 2 x_R <= compatible owners
            row = left[0]
            assert fixed and row in own and set(left) == {row}
            possible = {x for x in owners if x == row or is_ap(x & row)}
            if len(possible) < 2:
                assert len(left) == 1 and not right
            else:
                assert len(left) == 2 and set(right) == possible and len(right) == len(possible)
        for x in left:
            rest[x] -= times
        for x in right:
            rest[x] += times
    return Fraction(paid + sum(v for v in rest.values() if v > 0), scale)


def rows_of_size_six(n, lower=0):
    price, bound = BOUNDS[n]
    aps = progressions(n)
    cost = dict.fromkeys(aps, 0)
    for _, hull in triples(n):
        cost[hull] += 1
    assert sum(cost.values()) == crooked_triples(n)
    gain = {}
    for row, f in rows(n, 6 if n < 49 else 7, price):
        if n < 49 or row in aps or any(is_ap(row ^ 1 << x) for x in sites(row)):
            gain[row] = price - f
    covered, values = set(), []
    for item in read(f'rows{n}.xz'):
        assert item.test == 6
        value = occupancy(n, aps, gain, cost, item)
        if value >= bound - lower + 1:
            return f'n {n} U {bound - lower} not proved on pivots {item.a}..{item.b}'
        values.append(f'{item.a}..{item.b}: {floor(value)}')
        covered.update(range(item.a, item.b + 1))
    assert covered >= set(range((n + 1) // 2))
    print(f'n {n} rows {len(gain)} triples {crooked_triples(n)} pivots and bounds {", ".join(values)}; U {bound}', flush=True)


def quintuples():
    n = 28
    family = target(n) - 1                  # B(n)
    aps, crooked = progressions(n), list(triples(n))

    def reflect(mask):
        return sum(1 << n - 1 - x for x in sites(mask))

    fours = [hull for hull in aps if hull.bit_count() == 4]
    special = set()                         # the list E
    for d, count in ((1, 5), (2, 2)):
        for i in range(count):
            hull = sum(1 << i + d * j for j in range(4))
            special |= {hull, reflect(hull)}

    def regular(row):
        return not any(hull & row == hull for hull in special)

    def degree(c):                          # d(n,c)
        return (n - 2) // 3 if c == 0 else (n - 2 - c + comb(c, 2)) // 2

    def completions(x, y):
        return sum(0 <= z < n for z in {2 * x - y, 2 * y - x} | ({(x + y) // 2} if (x + y) % 2 == 0 else set()))

    through_one_site = max(sum(degree(completions(x, y)) for y in range(n) if y != x) // 4 for x in range(n))
    assert through_one_site == 82           # C_*

    @cache
    def private(row):
        """Triples of the row whose hull is not in it."""
        found = []
        for x, y, z in combinations(sites(row), 3):
            if any(not row >> u & 1 for u in range(x, z, gcd(y - x, z - x))):
                found.append(1 << x | 1 << y | 1 << z)
        return found

    def touching(row, F):
        return sum(1 for t in private(row) if t & F)

    @cache
    def from_site(x):
        """Rows of at least five sites with fewer than five private triples through x."""
        order = [*range(x - 1, -1, -1), *range(x + 1, n)]
        found = []

        def extend(row, start, f):
            if row.bit_count() >= 5:
                found.append(row)
            for i in range(start, len(order)):
                z = order[i]
                larger, more = row | 1 << z, 0
                for y in sites(row ^ 1 << x):
                    low, high = min(x, y, z), max(x, y, z)
                    more += any(not larger >> u & 1 for u in range(low, high, gcd(y - x, z - x)))
                if f + more < 5:
                    extend(larger, i + 1, f + more)

        extend(1 << x, 0, 0)
        return found

    def omitted(F, a, b, p, q):
        """V: the allowance for the quintuples that miss F."""
        saving = p - q
        value = max(4 * p, saving * (through_one_site - 104))
        for k, many in ((2, (n + 1) // 2), (3, (n - 3) // 2)):
            groups = defaultdict(list)
            for row in aps:
                if row.bit_count() == 5 and not row & F and min(sites(row)) <= b and max(sites(row)) >= a:
                    for labels in combinations(sites(row), k):
                        common = sum(1 << x for x in labels)
                        if k == 2 or is_ap(common):
                            groups[common].append((row, k * (p - 10) - ((k - 1) * saving if regular(row) else 0)))

            def best(group, i, chosen):
                if i == len(group):
                    return 0
                row, gain = group[i]
                value = best(group, i + 1, chosen)
                if all((row & x).bit_count() != 4 or not is_ap(row & x) or row & x in special for x in chosen):
                    value = max(value, gain + best(group, i + 1, chosen + [row]))
                return value

            genuine = max(best(g, 0, []) if len(g) <= 18 else sum(v for _, v in g) for g in groups.values())
            value = max(value, ((10 * k - saving) * many + genuine) // k)
        return value

    few = list(rows(n, 5, 23))
    unit = dict.fromkeys(aps, 0)
    for _, hull in crooked:
        unit[hull] += 1
    simple = 10 * 104 + 4 * sum(min(5, (n - 1) // u - 3) for u in range(1, (n - 1) // 4 + 1))
    covered, margins, number, last = defaultdict(set), {}, 0, None
    for item in read('prices28.xz'):
        number += 1
        F, p, q = item.key, item.p, item.q
        if item.test == 0:                  # the quintuples are simple; price 14 from size six on
            gain = {row: 14 - f for row, f in few if row.bit_count() >= 6 and f < 14}
            value = occupancy(n, aps, gain, unit, item)
            margin = 14 * family - len(crooked) - floor(value) - simple
        elif item.test == 2:                # two quintuples contain F; price 5, triples that meet F
            assert F in aps and F.bit_count() == 4
            if last != F:
                last = F
                near = {row for x in sites(F) for row in from_site(x)} | {F | 1 << x for x in range(n) if not F >> x & 1}
                gain = {row: 5 for row in aps if row.bit_count() >= 5 and not row & F}
                for row in near:
                    if is_ap(row & F) and (touching(row, F) < 5 or (row & F == F and row.bit_count() == 5)):
                        gain[row] = 5 - touching(row, F)
                cost = dict.fromkeys(aps, 0)
                for t, hull in crooked:
                    cost[hull] += t & F != 0
            value = occupancy(n, aps, gain, cost, item, F)
            margin = 5 * family - sum(cost.values()) - floor(value) - 5 * (n - 7)
        else:                               # F has the largest number of quintuples; weights 3 and 1
            assert item.test == 3 and p == 23 and q in (18, 19) and F in special
            gain = {}
            for row, f in few:
                five = row.bit_count() == 5
                if row & F:
                    if not is_ap(row & F):
                        continue
                    weight, price = f + 2 * touching(row, F), q if five and regular(row) else p
                elif five:
                    continue
                else:
                    weight, price = f, 14 if f else p
                if price > weight:
                    gain[row] = price - weight
            cost = dict.fromkeys(aps, 0)
            for t, hull in crooked:
                cost[hull] += 3 if t & F else 1
            value = occupancy(n, aps, gain, cost, item, F, lambda hull: hull not in special, fours)
            allowance = 104 * (p - q) + (p - 14) * (n - 7) + omitted(F, item.a, item.b, p, q)
            margin = p * family - sum(cost.values()) - floor(value) - allowance
        assert margin > 0, (item[:8], margin)
        margins[item.test] = min(margins.get(item.test, margin), margin)
        covered[0 if item.test == 0 else F].update(range(item.a, item.b + 1))
    assert covered[0] >= set(range((n + 1) // 2))
    for F in fours:                         # each F or its reflection, at every pivot
        assert covered[F] | {n - 1 - x for x in covered[reflect(F)]} == set(range(n))
    print(f'n {n} certificates {number} four-term APs {len(fours)} least margins: simple {margins[0]}, '
          f'fixed AP {margins[2]}, maximal AP {margins[3]}')


def main(words):
    if words[:1] == ['six']:
        problems = [problem for n in words[1:] or BOUNDS if (problem := rows_of_size_six(int(n)))]
    elif words == ['quintuples']:
        problems = quintuples()
    elif words == ['control']:
        problems = [rows_of_size_six(28, 1)]
    else:
        raise SystemExit(__doc__)
    if problems:
        print(*problems, sep='\n')
    return 1 if problems else 0


if __name__ == '__main__':
    raise SystemExit(verdict(main(sys.argv[1:])))
