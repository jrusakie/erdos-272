"""Two finite statements of section 22, by enumeration and on random rows.

usage: weights.py RANDOM_ROWS

large:pivot, "Prices at the removed sites": every crooked row through the site 0 has weight at
least 2 in deficient pairs, also after the reductions for one residue class of the even steps or of
the steps divisible by 3. With the additional tags, a row with at least five sites has weight 3.

large:two: every row with an AP of k sites as its longest and two further sites has at least
two_fee(k) intrinsic triples or is in the list. Cores of 5..9 sites, step at most 6.
"""
import random
import sys
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd

from two import is_ap, shapes
from walk import two_fee

FOUR = ((1, 4), (1, 6), (-1, 2))
FIVE = ((-2, 3), (-1, 4), (1, 6), (3, 4))


def has_ratio(x, y, ratios):
    return any(e % a == 0 and f == e // a * b for a, b in ratios for e, f in ((x, y), (y, x)))


@lru_cache(None)
def deficient_pairs(row):
    """(x, y, weight, further weight) for the pairs whose hull with 0 is not in the row."""
    found = []
    for x, y in combinations([r for r in row if r], 2):
        if any(z not in row for z in range(min(0, x, y), max(0, x, y) + 1, gcd(x, y))):
            found.append((x, y, 1 + has_ratio(x, y, FOUR), has_ratio(x, y, FIVE)))
    return found


def anchors(rows):
    """Test the weights of these rows; the least weight after each reduction, and the counts."""
    least, tested, reduced, failed = defaultdict(lambda: 99), 0, 0, 0
    for row in rows:
        row = tuple(sorted(row))
        if is_ap(row):
            continue
        pairs = deficient_pairs(row)
        tested += 1
        weight = sum(w for _, _, w, _ in pairs)
        failed += weight < 2 or len(row) >= 5 and weight + sum(v for *_, v in pairs) < 3
        for a in {0} | {1 - x for x in row if x < 0}:              # an ordinary row [-a, b]: only its
            for b in {0, row[-1]} | {x - 1 for x in row if x > 0}:  # trace on the crooked row matters
                trace = [x for x in row if -a <= x <= b]
                if not is_ap(trace):
                    continue
                for divisors in ((4,), (3,), (4, 3)):
                    if not all(any(x % (2 if q == 4 else 3) for x in trace) for q in divisors):
                        continue
                    lost = {x for x in trace if x and any(x % q == 0 for q in divisors)}
                    weight = sum(w for x, y, w, _ in pairs if x not in lost and y not in lost)
                    reduced += 1
                    failed += weight < 2
                    least[divisors] = min(least[divisors], weight)
    print(f'{tested} rows, {reduced} reductions, least weight {min(least.values())}, {failed} failures')
    return failed


def random_row():
    d, k = random.choice([1, 1, 2, 3, 4, 5, 6]), random.randint(3, 14)
    i = random.randrange(k)
    row = {(j - i) * d for j in range(k)}
    for _ in range(random.randint(1, 3)):
        near = random.choice(sorted(row)) + random.randint(-2 * d, 2 * d)
        row.add(random.randint(-90, 90) if random.random() < .5 else near)
    return row


def longest(row, largest):
    best = 1
    for s in range(1, largest):
        for z in row:
            if z - s not in row:
                k = 1
                while z + k * s in row:
                    k += 1
                best = max(best, k)
    return best


def list_of_shapes(k):
    """Rows with a core of k sites, two further sites and few intrinsic triples, outside the list."""
    known, enough, missing, tested = shapes(k, 2), k * k - two_fee(k), 0, 0
    for step in range(1, 7):
        core = {step * i for i in range(k)}
        for x, y in combinations([z for z in range(-3 * k * step, 4 * k * step) if z not in core], 2):
            if gcd(x, y, step) != 1:
                continue
            tested += 1
            row = core | {x, y}
            triples = {tuple(sorted((new, a, b))) for new in (x, y) for a, b in combinations(row - {new}, 2)}
            full = 0
            for a, b, c in triples:
                h = gcd(b - a, c - a)
                full += (c - a) // h <= k + 2 and all(u in row for u in range(a, c + 1, h))
            if full > enough and longest(row, 4 * k * step) <= k:
                missing += frozenset(z - min(row) for z in row) not in known
    print(f'core {k}: {tested} rows, {missing} outside the list')
    return missing


if __name__ == '__main__':
    random.seed(5)
    near = [x for x in range(-7, 10) if x]
    small = [q + (0,) for size in (3, 4, 5) for q in combinations(near, size)]
    problems = anchors(small)
    problems += anchors([row for row in (random_row() for _ in range(int(sys.argv[1]))) if len(row) >= 4])
    problems += sum(map(list_of_shapes, range(5, 10)))
    sys.exit(1 if problems else 0)
