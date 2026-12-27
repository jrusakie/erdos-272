"""Test the inequalities of section 22 on random legal families.

usage: families.py COUNT

Each family has 28..44 sites and rows of size at least four. Its sizes and its numbers of genuine
rows are known, so the left side of an inequality is known too and must not exceed the price that
the checker computes. The keys are taken from the certificates `lower` and `middle`. This is a
sample. It cannot confirm the prices, and some kinds of keys never apply to such families.
"""
import random
import sys
from collections import Counter, defaultdict

from legal import crooked_or_not, greedy, is_ap, progression
from record import CHECK, ranges

sys.path.insert(0, str(CHECK))
from common import launch  # noqa: E402
from large import bounds, pivot, profiles  # noqa: E402


def keys():
    """{kind: keys}: the keys of every sixth tree. Key 9 is an assumption, not an inequality."""
    found = defaultdict(set)

    def search(node):
        if not isinstance(node, list):
            return
        if len(node) == 2 and type(node[1]) is int and isinstance(node[0], list) and node[0]:
            if all(type(v) is int for v in node[0]):
                found[node[0][0]].add(tuple(node[0]))
        for child in node:
            search(child)

    for name in ('lower', 'middle'):
        for _, _, tree in ranges(name, 80, 249)[::6]:
            search(tree)
    found.pop(9, None)
    return {kind: sorted(group) for kind, group in sorted(found.items())}


def distance(x):
    """|x| less the length of a longest AP in x."""
    sites = [i for i in range(x.bit_length()) if x >> i & 1]
    longest = 1
    for i, a in enumerate(sites):
        for b in sites[i + 1:]:
            k = 2
            while a + k * (b - a) in sites:
                k += 1
            longest = max(longest, k)
    return len(sites) - longest


def random_family(n):
    center, least, pull = n // 2 + random.randint(-n // 5, n // 5), random.choice([4, 4, 4, 5, 5, 6]), random.random()
    pool = []
    for d in range(1, (n - 1) // (least - 1) + 1):
        for a in range(n):
            for k in range(least, (n - 1 - a) // d + 2):
                x = progression(a, d, k)
                near = pull * (a <= center < a + k) if d == 1 else 0.3 * (x >> center & 1)
                pool.append((random.random() - near, x))
    for _ in range(6000):
        x = crooked_or_not(n, [1, 1, 1, 2, 2, 3, 4, 5], 9, [1, 1, 1, 2, 2, 3, 4])
        if x.bit_count() >= least:
            pool.append((random.random() - 0.4 * random.random() * (x >> center & 1), x))
    return sorted(greedy(pool), key=int.bit_count)


def box_of(n, family):
    """The exact box, or None if the family has a common site."""
    common, pair = (1 << n) - 1, None
    for x in family:
        common &= x
        if pair is None and common.bit_count() <= 1:
            pair = x.bit_count()
        if common == 0:
            genuine = [x // (x & -x) for x in family if is_ap(x)]
            P = sum(x & (x + 1) == 0 for x in genuine)
            N, least, s = len(genuine) - P, family[0].bit_count(), x.bit_count()
            return bounds.Box(n, least, least, pair, pair, s, s, P, P, N, N)
    return None


def left_side(box, key, crooked, P, N):
    columns = bounds.columns(box.m, box.a, box.l)
    row = bounds.coefficients(box.m, box.a, box.l, key)
    weight, sizes = dict(zip(columns, row)), sorted({t for t, _ in columns})
    total = row[-2] * (P - box.p) + row[-1] * (N - box.g)
    for (t, j), times in crooked.items():
        size = max(x for x in sizes if x <= t)
        total += times * weight[size, min(j, size - 2, 5)]
    return total


def main(count):
    random.seed(1)
    available, results, done = keys(), defaultdict(Counter), 0
    slack = defaultdict(lambda: 10 ** 9)

    def test(kind, left, right):
        results[kind]['tests'] += 1
        results[kind]['violated'] += left > right
        slack[kind] = min(slack[kind], right - left)

    while done < count:
        n = random.randint(28, 44)
        family = random_family(n)
        box = box_of(n, family)
        if box is None:
            continue
        done += 1
        P, N = box.p, box.g
        crooked = Counter((x.bit_count(), min(5, distance(x))) for x in family if not is_ap(x))
        wider = box._replace(p=max(0, P - random.randint(0, 20)), h=P + 5, g=max(0, N - random.randint(0, 20)), G=N + 5)
        for kind, group in available.items():
            for key in random.sample(group, min(len(group), 12)):
                for z in (box, wider):
                    try:
                        price = bounds.price(z, key, {})
                    except (AssertionError, IndexError, ValueError, KeyError, StopIteration):
                        results[kind]['not applicable'] += 1
                        continue
                    test(kind, left_side(z, key, crooked, P, N), price)
        if n < P <= (n + 1) ** 2 // 4 - 6:
            sizes = 2 if box.m >= 5 else 1 if box.a >= 5 else 3 if box.l >= 5 else 0
            test('pivot', len(family) - P, pivot.cap(n, P, sizes, N, N, 1, profiles.vertex(n, box.m, box.s, 1)))
    launch.finish()
    print(count, 'families')
    for kind, r in results.items():
        least = f', least slack {slack[kind]}' if r['tests'] else ''
        print(f'key {kind}: {r["tests"]} tests, {r["violated"]} violated, {r["not applicable"]} not applicable{least}')
    return sum(r['violated'] for r in results.values())


if __name__ == '__main__':
    sys.exit(1 if main(int(sys.argv[1])) else 0)
