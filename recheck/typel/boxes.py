"""Minimum size four at one order, 28 <= n <= 79 (article, four.tex): the boxes of (P,G') that are left by
steps 1 and 2 of the section "Combining the bounds for minimum size four".

usage: boxes.py N ...            the boxes that stay open, and the same numbers for the author's program
       boxes.py N control        n = 79: with the target lowered by 40, boxes must stay open

Written from the text; whether before or after reading the author's program was not recorded.
Computed here: the lists of the cases A, B, N, U, V, D, F, S, K, the charges x_q, y_q, b_q, the weights at h, all
positions of the pivot c and of h, (four:cap) and (four:triple).
Imported from ../../checker/check: lem:grid and lem:blocks (common.grids, common.blocks), labels:bound
and large:corners (large.labels), five:marks and five:native (five.marks, five.native), the bounds for
large ordinary counts and for triples (large.pivot, large.triples), and the table of prices (four.tariff).
"""
import sys
from functools import cache
from math import comb, isqrt

from tools import stock, target, verdict

from common import blocks, grids, launch    # noqa: E402  the author's modules
from five import marks, native              # noqa: E402
from four import contacts, meter, tariff    # noqa: E402
from large import labels, pivot, triples    # noqa: E402

INFINITE = 10**7
MINIMUM = {'A': 4, 'U': 4, 'V': 4, 'B': 5, 'N': 5, 'D': 5, 'F': 5, 'S': 6, 'K': 6}      # k, retained size
T5 = [(-2, 3, 1), (-1, 4, 1), (1, 4, 1), (1, 6, 2), (3, 4, 1)]                         # five:tariff
T6 = [(-2, 3, 1), (-1, 4, 3), (-1, 9, 1), (1, 6, 4), (3, 8, 1), (3, 10, 2), (4, 9, 1), (7, 12, 1),
      (-2, 3, 1), (2, 9, 1)]                                                           # six:root


def ap_with_zero(a, b):
    return a + b == 0 or a == 2 * b or b == 2 * a


def pair_weight(kind, a, b):
    """The weight at h = 0 of the pair a, b. Kinds: 0 for U, else the minimum 4, 5 or 6."""
    if ap_with_zero(a, b):
        return 0
    table = T6 if kind == 6 else T5 + ([(-1, 2, 1)] if kind == 4 else [])
    pairs = {(a, b), (-a, -b), (b, a), (-b, -a)}
    # a, b is a multiple of (i, j) up to order and sign
    return 1 + sum(v for i, j, v in table if any(x * j == y * i and x * i > 0 for x, y in pairs))


def rectangle(a, b, z, k):
    """Intervals of at least k sites with a possible starts and b possible ends; the shortest has z."""
    def tau(u):
        return max(0, u) * (max(0, u) + 1) // 2
    return 0 if min(a, b) <= 0 else a * b - tau(k - z) + tau(k - z - a) + tau(k - z - b) - tau(k - z - a - b)


def small_root(p):
    """H(p) of the ordinary saving."""
    return isqrt(4 * p - 1) if p > 0 else 0


class Order:
    def __init__(self, n, lower=0):
        self.n, self.last, self.target = n, n - 1, target(n) - lower
        self.gap12 = max([0] + [grids.base(n, 12, 2, ideal) - 1 for ideal in grids.ideals(12)])     # epsilon_n
        self.visited = 0

    # ---- Step 1: cases, lists and charges ----------------------------------------------------------

    def cases(self):
        n = self.n
        largest = 9 if n <= 30 else 13 if n <= 60 else 14 if n <= 70 else 15
        yield 'A', 4
        yield 'B', 4
        for s in range(5, largest + 1):
            for case in 'NUVD':
                yield case, s
            if n >= 37:
                yield 'F', s
            if n >= 38 and s >= 6:
                yield 'S', s
                yield 'K', s

    def lists(self, case, s):
        """(Q, A_0, blocks after the first list, lambda, whether the sites 2 and 3 may be grouped). A
        block is (minimum size, exclusions, a, b)."""
        n = self.n
        if case == 'A':
            for z, w in ((2, 1), (3, 1), (3, 2)):
                yield 0, 0, [(4, i, 1, 4 if i < w else 4 - w) for i in range(1, z)] + [(4, z, 4 - z, 4 - z)], 0, False
        elif case == 'B':
            yield 13, 13, [(5, 1, 3, 3)], 0, False
            yield 3, 3, [(5, 1, 1, 4), (5, 2, 2, 2)], 0, False
        elif case == 'N':
            q = min(s, self.last // 3)
            yield q, q, [(s, 1, 3, 3)], 0, False
        elif case == 'U':
            yield 0, 0, [(s, 1, 1, 3), (s, 2, 2, 2)], 1, False
            for repeated in range(2, n - 2):
                yield 0, 0, [(s, 1, 1, 3), (s, 2, 1, 3), (s, 3, 1, 1)], repeated, False
        elif case == 'V':
            yield 0, 0, [(s, 1, 1, 3), (s, 2, 1, 2), (s, 3, 1, 1)], 0, False
            yield 0, 0, [(s, 1, 2, 2), (s, 3, 1, 1), (s, 3, 1, 1)], 0, False
        elif case == 'D':
            for star in [(s, 1, 1, 4)] + ([(6, 1, 1, 5)] if s == 5 else []):
                for u in range(2, (n - 2) // 2 + 1):
                    yield u, min(6, u), [star, (max(s, u), 2, 2, 2)], 0, False
                yield n - 2, 6, [star, (s, 2, 1, 2), (s, 3, 1, 1)], 0, False
            for u in range(2, n - 2):
                for a, b in [(4, 4)] + ([(5, 3)] if s == 5 else []):
                    yield u, 2, [(s, 1, 1, a), (s, 2, 1, b), (max(s, u), 3, 1, 1)], u, False
            if s == 5 and n not in (28, 29, 30, 32):
                yield 4 if n == 31 else 5, 2, [(6, 1, 1, 5), (6, 2, 1, 5), (5, 3, 1, 1)], 0, True
        else:
            r = MINIMUM[case]
            second = 5 if case == 'S' else r
            for z in range(2 if case == 'S' else 1, 4):
                for a in range(z if s == r else 1):
                    stars = [(r + 1, i, 1, r) if i <= a else (s, i, 1, r - 1) for i in range(1, z)]
                    parts = stars + [(s, z, 4 - z, second - z)]
                    if case == 'S' and a == 2:
                        yield n - 2, 6, parts, 0, True
                    else:
                        yield {'F': 1, 'S': n + 3, 'K': n - 3}[case], {'F': 1, 'S': 16, 'K': 3}[case], parts, 0, False

    def slots(self, q, parts):
        """First hits on both lists."""
        return sum(a * b * (self.n - 3 + q - e) - a * b * (a + b - 2) // 2
                   + (q - 1) * self.gap12 * min(a * b, 2 * a, 2 * b) for _, e, a, b in parts)

    @staticmethod
    def slot_saving(q, p, number):
        return small_root(p) if q == 2 else max(0, small_root(max(0, p - number + 1)) - 1)

    @cache
    def two_lists(self, q, parts, p):
        """lem:blocks for each block, less the simultaneous saving for p ordinary rows."""
        total, terms, least = 0, [], self.n
        for k, e, a, b in parts:
            k = min(k, self.n - e - a - b)
            if k < 5:
                return INFINITE
            value, width = blocks.block(self.n, k, q, e, a, b)
            total += value
            terms.append((a, b, width))
            least = min(least, k)
        return total - (blocks.saving(self.n, least, q, p, terms) if p else 0)

    @cache
    def extensions(self):
        """Q in K for each lower bound on P: one AP quartet and its one-site extensions."""
        n = self.n
        best = [1] * (stock(n, 6) + 2)
        for d in range(1, self.last // 3 + 1):
            for x in range(n - 3 * d):
                quartet = [x + i * d for i in range(4)]
                near = [t for t in (x - d, x + 4 * d) if 0 <= t < n]
                near += [t + d // 2 for t in quartet[:3]] if d % 2 == 0 else []
                for c in range(x, x + 3 * d + 1):
                    single, several = 0, [[0] * n for _ in range(n)]
                    for i in range(c + 1):
                        for j in range(max(c, i + 5), n):
                            hits = sum(i <= t <= j for t in quartet)
                            single += hits == 1
                            several[i][j] = hits >= 2
                    best[single] = max(best[single], n - 3)
                    inside = [0] * n                            # intervals in [i,j] with at least two hits
                    for i in range(c, -1, -1):
                        added = 0
                        for j in range(c, n):
                            added += several[i][j]
                            inside[j] += added
                            if inside[j]:
                                outside = n - (j - i + 1) - sum(not i <= t <= j for t in quartet)
                                q = 1 + outside + sum(i <= t <= j for t in near)
                                best[single + inside[j]] = max(best[single + inside[j]], q)
        for i in range(len(best) - 2, -1, -1):
            best[i] = max(best[i], best[i + 1])
        return best

    @cache
    def charges(self, case, s, p, f, o):
        """The set of (Q, r_1, r_2, x_1, y_1, b_1, x_2, y_2, b_2) over the lists of the case."""
        n, last, k, found = self.n, self.last, MINIMUM[case], set()
        for Q, genuine, later, repeated, grouped in self.lists(case, s):
            if case == 'K' and p > 0 and n <= 51:
                Q = self.extensions()[p]
            genuine, later, first = min(genuine, Q), tuple(later), ((k, 0, 1, s),)
            number, values = sum(a * b for _, _, a, b in later), []
            other = ((later[0][0], 1, 2, later[0][3]),) + later[2:] if grouped else None
            for q in (1, 2):
                add = genuine if q == 1 else Q + genuine
                if case == 'U' and q == 2:
                    add += 3 * s + repeated - 1
                x = min(self.slots(q, first) + add - self.slot_saving(q, f, s), q * Q + self.two_lists(q, first, f))
                y = min(self.slots(q, later) - self.slot_saving(q, o, number), self.two_lists(q, later, o))
                if grouped:
                    y = min(y, self.two_lists(q, other, o))
                if repeated >= 3:
                    y = min(y, self.two_lists(q, later[:-1], 0) + max(q, n - 3 - repeated))
                if q == 1 and min(part[0] for part in later) >= 5:
                    y = min(y, self.slots(1, later) - number)
                b = min(self.slots(q, first + later) + add - self.slot_saving(q, p, s + number), x + y,
                        q * Q + self.two_lists(q, first + later, p))
                if grouped:
                    b = min(b, q * Q + self.two_lists(q, first + other, p))
                values += [x, y, b]
            if case == 'U':
                r1, r2 = repeated - 1, self.crooked_quartets(s) + 2 * (repeated - 1)
            elif k == 4:
                r1 = r2 = 0
            else:
                r1, r2 = (k - 2) * Q - (Q - genuine), (2 * k - 6) * Q - (Q - genuine)
            found.add((Q, r1, r2, *values))
        return found

    def crooked_quartets(self, s):
        """R_0 of case U."""
        last = self.last
        return min(last * ((last - 1) // 2) // 3, s * (last - s) // 2 + comb(s, 2) // 3)

    # ---- (four:cap) and (four:triple) -----------------------------------------------------------------

    @cache
    def triple_prices(self, i):
        """(e, b, correction) for rows of at least i sites."""
        low, high = tariff.least(i, 1), tariff.least(i, 2)
        raised = min(high, comb(i - 1, 2) - (i - 1) // 2)
        return [(low, high, 0)] + ([(raised, high, triples.refund(self.n, i, raised))] if raised > low else [])

    def cap(self, case, s, p, weight, f, o, J, L, W, R, Z):
        """An upper bound on X + Y, or Z - 1 if (four:triple) excludes Z. weight is D_h."""
        k = MINIMUM[case]
        d, a = (4, 1) if case == 'U' else (3, 1) if k == 4 else (2 * k - 6, k - 4)
        L, result = min(L, J), -INFINITE
        for Q, r1, r2, x1, y1, b1, x2, y2, b2 in self.charges(case, s, p, f, o):
            X = min(x1, x2, (x2 + J) // 2, (weight + r1) // (d - a), (weight + r2 + a * J) // d)
            Y = min(y1, y2, (y2 + L) // 2)
            U = min(b1, X + Y, (b2 + J) // 2, (2 * (weight + r2) + d * y2 + 2 * a * J + (d - 2 * a) * L) // (2 * d))
            if k >= 5:
                U = min(U, Q + W, Q + (W + J) // 2, Q + R // (k - 2), Q + (R + (k - 4) * J) // (2 * k - 6))
                if U >= Z > Q:
                    crooked, avoiding, available = Z - Q, max(0, Z - X), triples.upper(self.n, k, p)
                    for e, b, back in self.triple_prices(k):
                        for e1, b1_, back1 in self.triple_prices(max(k, s)):
                            v = min(b - e, b1_ - e1)
                            cost = (e * crooked + (e1 - e) * avoiding + v * max(0, crooked - J)
                                    + (b1_ - e1 - v) * max(0, avoiding - L))
                            if e1 >= e and cost > available + back + back1:
                                U = min(U, Z - 1)
            result = max(result, U)
        return result

    # ---- Positions of the pivot c and of h, with w = c - h >= 0 ----------------------------------------

    @cache
    def positions(self, k, s):
        """The set of (bound on G', F, O, w), decreasing."""
        n, last, s, found = self.n, self.last, max(s, k), set()
        for h in range(n):
            for w in range(n - h):
                c = h + w
                F = rectangle(h + 1, n - c, w + 1, k)
                O = rectangle(c + 1, n - c, 1, s) - rectangle(h + 1, n - c, w + 1, s)
                larger = 0
                for d in range(2, last // (k - 1) + 1):
                    most = 0
                    for r in range(d):
                        starts, first_end = (c - r) // d + 1, -(-(c - r) // d)
                        ends = (last - r) // d - first_end + 1
                        count = rectangle(starts, ends, 1 if (c - r) % d == 0 else 2, s)
                        if (h - r) % d == 0:
                            starts = (h - r) // d + 1
                            shortest = first_end - starts + 2
                            count += rectangle(starts, ends, shortest, k) - rectangle(starts, ends, shortest, s)
                        most = max(most, count)
                    larger += most
                found.add((larger, F, O, w))
        return sorted(found, reverse=True)

    @cache
    def weights(self, kind):
        """A function of a, b: the total weight of the pairs in [-a,b], without 0."""
        n = self.n
        side = [0] * (n + 1)
        for b in range(1, n):
            side[b] = side[b - 1] + sum(pair_weight(kind, x, b) for x in range(1, b))
        across = [[0] * n for _ in range(n)]
        for a in range(1, n):
            for b in range(1, n):
                across[a][b] = across[a - 1][b] + across[a][b - 1] - across[a - 1][b - 1] + pair_weight(kind, -a, b)
        return lambda a, b: across[a][b] + side[a] + side[b]

    def root_weight(self, kind, h):
        """D_h before the deduction."""
        a, b = h, self.last - h
        return self.weights(kind)(a, b) + (a // 2 + b // 2 + min(a, b) if kind == 0 else 0)

    @cache
    def largest_root_weight(self, kind):
        return max(self.root_weight(kind, h) for h in range(self.n))

    @cache
    def covered(self, kind, k, w):
        """[f]: least weight covered by f ordinary rows through h and the pivot h + w."""
        n, weight = self.n, self.weights(kind)
        top = stock(n, k) + 1
        best = [INFINITE] * (top + 1)
        for a in range(n - w):
            for b in range(w, n - a):
                size = rectangle(a + 1, b - w + 1, w + 1, k)
                if size > 0:
                    free = max(0, a + 1 - max(0, k - 1 - w)) + max(0, b - max(k - 2, w)) + max(0, min(a, b) - w)
                    best[size] = min(best[size], weight(a, w) + weight(0, b) - weight(0, w) - free)
        result, least = [0] * (top + 1), INFINITE
        for f in range(top, 0, -1):
            least = min(least, best[f])
            result[f] = max(0, least + f)
        return result

    @cache
    def envelope(self, k, s, kind, p, g):
        """Bounds on G', D_h, f and o over all positions that admit P >= p and G' >= g."""
        fit = [x for x in self.positions(k, s) if x[0] >= g and x[1] + x[2] >= p]
        if not fit:
            return None
        protected = min(self.covered(kind, k, w)[max(0, p - O)] for _, _, O, w in fit)
        return (max(x[0] for x in fit), self.largest_root_weight(kind) - protected,
                max(0, p - max(x[2] for x in fit)), max(0, p - max(x[1] for x in fit)))

    # ---- Rows of steps d >= 2 when W is large ------------------------------------------------------------

    @cache
    def step4(self, s, p, W, d):
        """The bound for step d at minimum four."""
        n, last = self.n, self.last
        terms, best, q = last // d + 1, 0, max(0, p - stock(d - 1, 4))
        for z in range(max(1, 8 - terms), terms + 1):           # z sites common to the rows of step d
            if s + z > n:
                hit = INFINITE
            else:
                hit = self.slots(2, [(4, 0, z, 4)])
                if not (s == 4 and z == 1):
                    hit = max(hit, self.slots(2, [(4, 0, 1, s)] + [(4, i, 1, 3) for i in range(1, z)]))
            need = W - hit + small_root(q)
            for x in range(n - d * (z - 1)):
                a, b = x // d, (last - x) // d - z + 1
                cells = (a + 1) * (b + 1) - comb(max(0, 4 - z) + 1, 2)
                if a + z < 4 or b + z < 4 or cells <= best:
                    continue
                if need <= 0:
                    best = cells
                    continue
                low, high = -1, cells - best                    # least number of missing intervals
                while high > low + 1:
                    middle = (low + high) // 2
                    if native.missed(n, 4, p, d, z, x, a, b, middle) >= need:
                        high = middle
                    else:
                        low = middle
                best = max(best, cells - high)
        return best

    @cache
    def larger_steps(self, k, s, p, W):
        """An upper bound on G'."""
        if k == 4:
            return sum(self.step4(s, p, W, d) for d in range(2, self.last // 3 + 1))
        return self.all_larger(k) - sum(native.pitch(self.n, k, k, max(s, k), p, W, d)
                                        for d in range(2, self.last // (k - 1) + 1))

    def all_larger(self, k):
        return sum(stock(1 + self.last // d, k) for d in range(2, self.last // (k - 1) + 1))

    # ---- Step 2: boxes ----------------------------------------------------------------------------------

    def box(self, case, s, p, p1, g, g1, fine):
        """None if no family has p <= P <= p1 and g <= G' <= g1; else the improved g, g1."""
        n, k = self.n, MINIMUM[case]
        cut, kind = (5, 0) if case == 'U' else (k, k)
        W = R = INFINITE
        for turn in range(6 if fine else 1):
            bounds = self.envelope(k, s, kind, p, g)
            if bounds is None:
                return None
            most, weight, f, o = bounds
            g1 = min(g1, most)
            if g1 < g:
                return None
            J = L = INFINITE
            if cut >= 5:
                J = labels.upper(n, k, p, s, cut, g, 1)
                if fine and turn and p > 0 and cut <= 8 and self.last >= 4 * (cut - 2):
                    J = min(J, labels.upper(n, k, max(1, p // 5 * 5), s, cut, g, 4))
            if max(s, cut) >= 5:
                L = labels.upper(n, k, p, s, max(s, cut), g, 1)
            Z = self.target - p1 - g1
            U = self.cap(case, s, p, weight, f, o, J, L, W, R, Z)
            if U < Z:
                return None
            raised = max(g, self.target - p1 - U)
            if not fine:
                return raised, g1
            if turn == 0 and k >= 5 and 8 * p > n * n + 2 * n + 1:
                W, R = marks.profile(n, k, p, max(1, n // 12), min(9, max(s, k)))
            Q = self.most_set_aside(case, s, p)
            crooked, near = max(0, Z - Q), J
            if case == 'U':
                near += self.crooked_quartets(s) + n - 4
            w = max(crooked, 2 * crooked - near)
            lowered = min(g1, self.larger_steps(k, s, p, w)) if w > 0 else g1
            if raised > lowered:
                return None
            if turn and (raised, lowered) == (g, g1):
                break
            g, g1 = raised, lowered
        return g, g1

    def most_set_aside(self, case, s, p):
        if case == 'K' and p > 0 and self.n <= 51:
            return self.extensions()[p]
        return max(x[0] for x in self.lists(case, s))

    @cache
    def ordinary_ceiling(self, flag):
        """The largest P, by large.pivot."""
        n = self.n
        last = stock(n, 4)
        while last > n:
            for step in (max(4, stock(n, 4) // 20), max(3, n // 3), 2, 1):
                low = last + 1 - step
                if low > n and last + pivot.cap(n, low, flag, stride=3) < self.target:
                    last = low - 1
                    break
            else:
                break
        return last

    def visit(self, case, s, p, p1, g, g1, ceiling):
        self.visited += 1
        result = self.box(case, s, p, p1, g, g1, p1 - p < 30 or 2 * p >= ceiling)
        if result is None:
            return []
        if p1 - p < 6:
            return [(p, p1, *result)]
        middle = (p + p1) // 2
        return (self.visit(case, s, p, middle, *result, ceiling)
                + self.visit(case, s, middle + 1, p1, *result, ceiling))

    def open_boxes(self, letters='ABNUVDFSK', sizes=None):
        """{(case, s): boxes (p, p1, g, g1)}, with an empty list for a case that is excluded."""
        found = {}
        for case, s in self.cases():
            if case in letters and (sizes is None or s in sizes):
                k = MINIMUM[case]
                ceiling = min(stock(self.n, k), self.ordinary_ceiling({'A': 0, 'B': 1}.get(case, 3)))
                found[case, s] = self.visit(case, s, 0, ceiling, 0, self.all_larger(k), ceiling)
        return found


def summary(boxes):
    """For each k: cases, cases with boxes, boxes."""
    rows = {k: [x for (case, _), x in boxes.items() if MINIMUM[case] == k] for k in (4, 5, 6)}
    return {k: (len(x), sum(map(bool, x)), sum(map(len, x))) for k, x in rows.items()}


def main(words):
    if words[1:] == ['control']:
        found = summary(Order(int(words[0]), 40).open_boxes())
        print(f'n {words[0]} target lowered by 40: k: (cases, open, boxes) {found}')
        return 1 if any(x[1] for x in found.values()) else 0
    if not words:
        raise SystemExit(__doc__)
    result = 0
    for n in map(int, words):
        found = Order(n).open_boxes()
        author = {(case, s): list(meter.grid(n, case, s, 6)) for case, s in meter.cases(n)}
        assert all(contacts.minimum(case) == MINIMUM[case] for case, _ in author)
        same = {x: len(v) for x, v in found.items()}, {x: len(v) for x, v in author.items()}
        print(f'n {n}: k: (cases, open, boxes) {summary(found)}, author {summary(author)}', flush=True)
        differ = [x for x in same[0] if same[0][x] != same[1].get(x)]
        print(f'  cases with another number of boxes than the author: {len(differ)} {differ or ""}'.rstrip())
        result |= set(same[0]) != set(same[1])
    launch.finish()
    return result


if __name__ == '__main__':
    raise SystemExit(verdict(main(sys.argv[1:])))
