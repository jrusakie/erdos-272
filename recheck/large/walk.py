"""Walk the certificates of section 22.8 with rules written from large.tex.

A certificate is a tree. A node splits the box of parameters, proves an upper bound for the family
from a nonnegative combination of inequalities, or derives a new fact that its subtree may use.
The values of the inequalities come from `values`, the record of the checker, and are requested with
the arguments that the article prescribes: if the checker used others, the walk stops with KeyError.
The coefficients are tested for every size from m to n.
"""
import subprocess
from collections import Counter, namedtuple
from functools import lru_cache
from math import comb, gcd

# Proposition four:tariff: intrinsic triples of a row with 4..31 sites and deletion distance 1..5.
TARIFF = (
    (2, 4, 0, 0, 0), (4, 7, 10, 0, 0), (6, 11, 14, 20, 0), (11, 14, 21, 26, 35), (14, 24, 31, 32, 44),
    (19, 30, 44, 48, 52), (22, 44, 50, 64, 64), (31, 46, 72, 87, 90), (34, 70, 78, 108, 120),
    (45, 72, 114, 114, 157), (50, 96, 120, 154, 177), (57, 106, 160, 172, 219), (64, 128, 170, 228, 230),
    (79, 132, 212, 238, 292), (84, 174, 216, 302, 316), (101, 174, 278, 306, 399), (108, 212, 282, 392, 408),
    (119, 224, 348, 398, 515), (128, 258, 358, 490, 524), (149, 262, 420, 500, 555), (156, 316, 426, 594, 620),
    (175, 322, 510, 598, 737), (186, 366, 514, 716, 737), (203, 382, 596, 714, 737), (214, 432, 606, 749, 749),
    (241, 434, 700, 810, 810), (248, 510, 698, 755, 755), (175, 322, 510, 598, 737))
# The least size of a witness without a common site, less one (lem:bridge).
OMITTER = ((129, 15), (140, 16), (151, 17), (249, 27), (379, 29), (450, 31), (575, 33), (675, 47))

# n sites; bounds for the least size, the first sizes without a common pair and without a common
# site, the number of ordinary rows and the number of other genuine rows.
Box = namedtuple('Box', 'n m M a b l s p h g G')
Facts = namedtuple('Facts', 'charge vacancies ceilings')  # W_q >= w; H_0; the bounds U_d


def target(n):
    return 1 + comb(n, 2) + (n - 1) // 4


def tariff(t, j):
    return TARIFF[min(t, 31) - 4][j - 1]


def ap_triples(k):
    return comb(k, 2) - k // 2


def intrinsic_max(n):
    return comb(n, 3) - (n - 1) ** 2 // 4


@lru_cache(None)
def two_fee(k):
    """The least number of intrinsic triples of an AP with k sites and two further sites."""
    def pairs(h):
        return sum(gcd(i + h, j + h) >= h for j in range(k) for i in range(j)) + (2 * h >= k)
    return k * k - max(k // 2 + 1, max(map(pairs, range(2, k))))


@lru_cache(None)
def stock(n, k):
    return sum(min(j, n + 1 - j) for j in range(max(k, 1), n + 1))


@lru_cache(None)
def shorter(n, m, x):
    """The most ordinary rows with sizes m..x-1."""
    return sum(min(j - 1, n + 1 - j) for j in range(m, x))


@lru_cache(None)
def coefficients(n, m, a, l, key):
    """The least coefficient that a charge gives to each crooked row (t sites, deletion distance j,
    where 5 stands for at least 5), then the coefficients of P - p and N - g."""
    kind, *q = key

    def weight(t, j):
        if kind == 1:                       # all rows, first contacts
            return min(j, q[0])
        if kind == 2:                       # rows with a common pair
            return min(j, q[0]) if t < a else 0
        if kind in (3, 11):                 # rows with a common site
            return min(j, q[0]) if t < l else 0
        if kind in (7, 8, 9, 23):           # rows of size at least q[0]
            return min(j, q[1]) if t >= q[0] else 0
        if kind in (4, 26):                 # one-deletion labels
            return int(j == 1 and t >= q[0])
        if kind == 5:                       # few deletions, number of rows or of labels
            least, most, u, labels = q
            return (j if labels else 1) if least <= t and (most == 0 or t <= most) and j <= u else 0
        if kind in (6, 10):                 # intrinsic triples
            return max(tariff(t, j), min(q[-1], ap_triples(t - 1)) if j == 1 else 0)
        if kind == 12:                      # rows through the common site
            return int(t < l and q[0] != 2)
        if kind in (13, 21):                # intrinsic triples with the joint correction
            price, first, last = q[3:]
            if j == 1:
                fee = min(price - 101, comb(t - 1, 2)) if price > 100 else min(price, ap_triples(t - 1))
            else:
                fee = two_fee(t - 2) if j == 2 and first and first <= t - 2 <= last else 0
            return max(tariff(t, j), fee)
        if kind == 20:                      # intrinsic triples with the catalogue
            least, _, _, two, one = q
            return max(tariff(t, j), (one if j == 1 else two) if t >= least else 0)
        if kind in (16, 25):                # one class of rows
            return int(t == q[0] and j >= q[1])
        if kind == 17:                      # a common site, charges 17, 18 and 24
            return q[0] if t < l else min(j, q[0])
        if kind == 18:
            fee = q[0] * (2 + min(j, 2))
            return fee if t < l else min(fee, 4 * min(j, q[0]))
        if kind == 24:
            return min(j, q[0])
        if kind == 19:                      # the strip refinement
            return 0 if t < q[0] else min(j, 2) if q[4] == 0 else 2 + (q[0] - 4) * min(j, 2)
        assert kind == 0
        return 0

    rows = [weight(t, j) for t in range(m, n + 1) for j in range(1, min(t - 2, 5) + 1)]
    if kind == 0:
        excess = (1 - q[0], q[0])
    elif kind == 12:
        excess = (int(q[0] != 2), int(q[0] != 1))
    elif kind == 6:
        excess = (q[0], q[1])
    elif kind in (10, 13, 17, 18, 20, 21, 24):
        excess = (q[1], q[2])
    else:
        excess = (0, 0)
    return (*rows, *excess)


class Walk:
    def __init__(self, binary, values):
        self.values, self.used, self.count = values, set(), Counter()
        self.server = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.answers = {}

    def value(self, name, *args):
        self.used.add((name, args))
        return self.values[name, args]

    def own(self, name, *args):
        """A value computed by values.cpp."""
        if (name, args) not in self.answers:
            self.server.stdin.write(f'{name} {len(args)} {" ".join(map(str, args))}\n')
            self.server.stdin.flush()
            self.answers[name, args] = int(self.server.stdout.readline())
        return self.answers[name, args]

    def trim(self, z):
        n, m, M, a, b, l, s, p, h, g, G = z
        a, b = max(a, m), min(b, s)
        l, M = max(l, a), min(M, b)
        if m > M or a > b or l > s:
            return None
        h, G = min(h, self.own('ordinary_max', n, m, a)), min(G, self.own('nonunit_max', n, m, a))
        return None if p > h or g > G else Box(n, m, M, a, b, l, s, p, h, g, G)

    # ---- Ordinary rows of size at least x: a bound for x <= a, and one for every x

    @staticmethod
    def long_rows(z, x):
        return max(0, z.p - shorter(z.n, z.m, x))

    @staticmethod
    def longer_rows(z, x):
        return max(0, z.p - stock(z.n, z.m) + stock(z.n, x))

    # ---- Small classes with few intersection sizes

    def class_with_cores(self, z, t, j, facts):
        """Charge 16: rows of size t with deletion distance at least j."""
        assert 4 <= t <= 30 and 2 * t <= z.n
        n, sizes = z.n, set(range(2, t - 1))
        for (k, q), w in facts.charge.items():
            if max(t, z.b) + max(t, z.s) + k <= n:
                sizes = {i for i in sizes if self.value(
                    'profiles.overlap', n, k, z.b, z.s, self.longer_rows(z, k), q, t, t, i) >= w}
        small = [i for i in sizes if i <= t - j]
        if t < z.a and j >= 2 and not small:
            return 1
        if t < z.a and not sizes and j == 1:
            for (k, q), w in facts.charge.items():
                if max(t, z.s) + max(z.b, t) + k > n:
                    continue
                blocks = tuple((i, 1, z.b - 1 if i else z.s) for i in range(t - 1)) + ((0, 1, 1),)
                if self.value('profiles.lists', n, k, q, self.longer_rows(z, k), blocks) < w:
                    return max(t + 1, z.s)
        if not sizes:
            return n
        assert j >= 2
        if not small:
            return n
        square = (2 * t - 3) ** 2
        assert max(small) == 2 and square > n
        return n * (square - 1) // (square - n)

    def class_by_sites(self, z, t, j, facts):
        """Charge 25: the same, counted at the sites of an omitter."""
        assert 6 <= t <= min(30, z.b)
        n, u, sizes = z.n, z.s, set(range(2, t - j + 1))
        for (k, q), w in facts.charge.items():
            if t + u + k > n:
                continue
            p = self.long_rows(z, k)
            sizes = {i for i in sizes if self.value('tight.distinguished', n, k, z.b, u, p, q, t, i) >= w
                     and self.value('profiles.overlap', n, k, z.b, u, p, q, t, t, i) >= w}
        if not sizes:
            return u + (t - 1) * (z.b - 1)
        assert max(sizes) == 2
        d = (n - 2) // (t - 2)
        return max((u - 1) * (u * (u - 1) + (t - 1) * (t - 2)) // (u - 2), (u + 1) * d, 2 * (t - 1) ** 2 + d)

    # ---- The right side of an inequality

    def price(self, z, key, facts, pending):
        n, m, M, a, b, l, s, p, h, g, G = z
        kind, *q = key
        value = self.value

        def spare(x):  # missing ordinary intervals of size at least x
            return max(0, facts.vacancies.get(x, 0) - comb(x, 2))

        def short_rows(x, u, v):
            return (p - shorter(n, m, x)) * u + (g - self.own('through', n, m, x)) * v

        if kind == 0:
            return (h - p, G - g)[q[0]]
        if kind == 1:
            assert M + s + m <= n
            return value('profiles.total', n, m, M, b, s, p, q[0])
        if kind == 2:
            return n - 2 + self.own('maxcorr', n, q[0])
        if kind == 3:
            return value('profiles.vertex', n, m, s, q[0])
        if kind == 4:
            if q[1] < 0:
                return value('profiles.cheap_label', n, m, p, s, q[0])
            return value('labels.upper', n, m, p, s, q[0], g, q[1])
        if kind == 5:
            return value('near.cap', n, q[0], self.longer_rows(z, q[0]), q[2], q[1] or n)[q[3]]
        if kind == 6:
            return (value('triples.affine', n, m, q[0], q[1]) + value('triples.refund', n, m, q[2])
                    - p * q[0] - g * q[1])
        if kind == 7:
            assert m <= q[0] and M + s + q[0] <= n
            return value('profiles.total', n, q[0], M, b, s, self.longer_rows(z, q[0]), q[1])
        if kind == 8:
            return value('profiles.easy', n, q[0], M, b, s, q[1])
        if kind == 9:  # the assumption W_q <= w - 1 that the node refutes
            assert key == pending
            return q[2] - 1
        if kind == 10:
            x, u, v, c = q
            assert m <= x <= a
            return value('triples.affine', n, x, u, v) + value('triples.refund', n, m, c) - short_rows(x, u, v)
        if kind == 11:
            return self.own('rough', n, s, q[0])
        if kind == 12:
            assert m <= l <= s
            return value('root.bounds', n, m, l, s)[q[0]] - (p if q[0] != 2 else 0) - (g if q[0] != 1 else 0)
        if kind == 16:
            return self.class_with_cores(z, *q, facts)
        if kind == 25:
            return self.class_by_sites(z, *q, facts)
        if kind in (17, 18, 24):
            assert b < l and n <= 249 and (kind != 24 or n <= 200 and m >= 5 and q[0] == 2)
            return value('sites.bound', tuple(z), key)
        if kind == 19:
            x, p0, L, step, mode = q
            assert m <= x <= a and 5 <= x <= 9 and n <= 200
            assert 0 <= p0 <= self.long_rows(z, x) and x <= L <= max(x, l)
            return value('marks.profile', n, x, p0, step, L)[mode]
        if kind == 23:
            assert m <= q[0] <= a and b < l
            return value('profiles.common', n, q[0], M, b, l, s, self.long_rows(z, q[0]), q[1])
        if kind == 26:
            return value('labels.occupied', n, m, p, s, q[0], g, q[1], spare(a))
        assert kind in (13, 20, 21)
        x, u, v, c, first = q[:5]
        assert m <= x <= a
        gain = value('ceiling_t', n, x, u, v, facts.ceilings.get(x, ()), kind != 13)
        if kind == 20:
            extra = value('prices.extra', (n + 9) // 10 * 10, x, c, first)
        elif c > 100:
            extra = value('two.refund', n, m, first, q[5], c - 101, True)
        elif first:
            extra = value('two.refund', n, m, first, q[5], c)
        else:
            extra = value('triples.refund', n, m, c)
        return intrinsic_max(n) + gain + extra - short_rows(x, u, v) - u * spare(x)

    def combine(self, z, receipt, facts, pending=None):
        """An upper bound for the size of the family from a positive combination of inequalities."""
        self.count['combinations'] += 1
        right, left = 0, None
        for key, times in receipt:
            key = tuple(key)
            assert type(times) is int and times > 0
            right += times * self.price(z, key, facts, pending)
            row = coefficients(z.n, z.m, z.a, z.l, key)
            left = [x * times for x in row] if left is None else [x + y * times for x, y in zip(left, row)]
        if right < 0:
            return 0
        assert min(left) > 0
        return z.p + z.g + right // min(left)

    # ---- The tree

    def visit(self, z, node, goal, facts):
        if z is None:
            assert node == []
            return
        if type(node[0]) is int:
            i, v, low, high = node
            assert i in (1, 3, 5, 7, 9) and z[i] <= v < z[i + 1]
            self.visit(self.trim(z._replace(**{Box._fields[i + 1]: v})), low, goal, facts)
            self.visit(self.trim(z._replace(**{Box._fields[i]: v + 1})), high, goal, facts)
            return
        kind, *data = node
        if kind == 's':  # excluded by lem:bridge
            assert 152 <= z.n <= 249 and z.l >= 28 and goal >= target(152)
            self.count['omitters'] += 1
        elif kind == 'n':  # the two orders of a range
            assert not any(facts) and goal == target(z.n - 1)
            self.visit(self.trim(z._replace(n=z.n - 1)), data[0], goal, facts)
            self.visit(z, data[1], target(z.n), facts)
        elif kind == 'p':
            assert self.combine(z, data[0], facts) <= goal
        elif kind == 'v':
            sizes = 2 if z.m >= 5 else 1 if z.a >= 5 else 3 if z.l >= 5 else 0
            ray = self.value('profiles.vertex', z.n, z.m, z.s, 1)
            assert self.value('pivot.cap', z.n, z.p, sizes, z.G, z.g, data[0], ray) + z.h <= goal
            self.count['pivots'] += 1
        elif kind == 'c':  # W_q >= w bounds the genuine rows of other steps
            charge, p, level, receipt, child = data
            _, x, q, w = charge
            assert self.combine(z, receipt, facts, tuple(charge)) <= goal
            assert z.m <= x <= z.a and 1 <= q <= 5 and 0 <= p <= self.longer_rows(z, x)
            self.count['centers'] += 1
            lost = self.value('centers.losses', z.n, x, z.b, z.s, p, q, w, level)
            most = self.own('genuine', z.n, x) + self.own('through', z.n, z.m, x) - sum(lost)
            assert most < z.G
            self.visit(self.trim(z._replace(G=most)), child, goal, facts)
        else:
            assert kind == 'w'
            self.implication(z, data, goal, facts)

    def implication(self, z, data, goal, facts):
        """Retain W_q >= w on the rows of size at least x, with its consequences."""
        charge, receipt, method, level, step, child = data
        _, x, q, w = charge
        assert self.combine(z, receipt, facts, tuple(charge)) <= goal
        assert z.m <= x <= z.a and 1 <= q <= 5 and 0 <= method <= 3 and w >= 1
        self.count['implications'] += 1
        facts = Facts(*map(dict, facts))
        facts.charge[x, q] = max(w, facts.charge.get((x, q), 0))
        n, p = z.n, self.long_rows(z, x)
        if method & 1:  # vacancies (six:holes)
            assert q == 2 and (x >= 5 and n <= 200 or x >= 9 and n <= 240)
            facts.vacancies[x] = max(facts.vacancies.get(x, 0), self.value('vacant.raw', n, min(x, 9), p, w, step))
            if p + facts.vacancies[x] > (n + 1) ** 2 // 4:
                return self.visit(None, child, goal, facts)
        if method & 2:  # losses on each step
            credit = max(0, facts.vacancies.get(x, 0) - comb(x, 2))
            if p + credit > stock(n, x):
                return self.visit(None, child, goal, facts)
            top = [stock((n - 1) // d + 1, x) for d in range(2, (n - 1) // (x - 1) + 1)]
            lost = self.value('centers.losses', n, x, z.b, z.s, p, q, w, level, credit)
            old = facts.ceilings.get(x, top)
            facts.ceilings[x] = tuple(min(o, t - y) for o, t, y in zip(old, top, lost))
            z = self.trim(z._replace(G=min(z.G, self.own('through', n, z.m, x) + sum(facts.ceilings[x]))))
        self.visit(z, child, goal, facts)

    def run(self, ranges):
        for first, n, tree in ranges:
            s = 29 if 152 <= n <= 249 else next(v for top, v in OMITTER if n <= top)
            assert all(next(v for top, v in OMITTER if x <= top) <= s for x in range(first, n + 1))
            self.visit(self.trim(Box(n, 4, s, 4, s, 4, s, 0, n * n, 0, n * n)), tree, target(first), Facts({}, {}, {}))
            self.count['ranges'] += 1
        self.server.stdin.close()
        assert self.server.wait() == 0
        return self.count
