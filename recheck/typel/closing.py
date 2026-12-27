"""Minimum size four at order 50 (article, four.tex, steps 3 and 4 of "Combining the bounds for minimum
size four"): every box left by boxes.py is excluded at every pivot c, residue z modulo six and site h.

usage: closing.py LETTERS FIRST LAST [SIZES] [control]
       LETTERS from A V F D, pivots FIRST..LAST of 0..24, SIZES of a shortest row missing h (5,6,7)
       control: without the colourings; then a box must stay open

Written from the text; whether before or after reading the author's program was not recorded. colour.cpp
makes the colourings. Everything else, and what is imported from the author, is described in boxes.py.
A box is divided until the bounds of (four:cap) exclude it; a colouring for smaller counts or fewer
restrictions on the short rows is used again.
"""
import sys
from bisect import bisect_right
from math import gcd

from boxes import INFINITE, MINIMUM, Order, rectangle
from tools import Server, verdict

from common import launch                   # noqa: E402  the author's modules
from five import marks                      # noqa: E402
from large import labels                    # noqa: E402

N = 50


class Open(Exception):
    pass


class Closing(Order):
    def __init__(self, use_colours=True):
        super().__init__(N)
        self.use_colours = use_colours
        self.server, self.colourings = Server('colour'), 0
        self.known, self.quartets, self.at = {}, {}, None

    def place(self, k, c, z):
        self.k, self.c, self.z = k, c, z
        self.known, self.quartets = {}, {}

    def ask(self, *words):
        place = self.k, self.c, self.z
        if self.at != place:
            self.server.ask('position', N, *place)
            self.at = place
        return self.server.ask(*words)

    # ---- Bounds at one pivot -------------------------------------------------------------------------------

    def located(self, s):
        """(h, F, O, bound on G') for each h at the pivot and residue."""
        n, last, k, c, z = N, self.last, self.k, self.c, self.z
        s, result = max(s, k), []
        for h in range(n):
            low, high = min(c, h), max(c, h)
            F = rectangle(low + 1, n - high, high - low + 1, k)
            O = rectangle(c + 1, n - c, 1, s) - rectangle(low + 1, n - high, high - low + 1, s)
            larger = 0
            for d in range(2, last // (k - 1) + 1):
                most = 0
                for r in range(d):
                    if (r - z) % gcd(d, 6):
                        continue
                    starts = (c - r) // d + 1 if c >= r else 0
                    first_end = -(-(c - r) // d) if c >= r else 0
                    ends = (last - r) // d - first_end + 1
                    count = rectangle(starts, ends, 1 if (c - r) % d == 0 else 2, s)
                    if (h - r) % d == 0:
                        at = (h - r) // d
                        if h <= c:
                            shape = at + 1, ends, first_end - at + 1
                        else:
                            shape = starts, (last - r) // d - at + 1, at - starts + 2
                        count += rectangle(*shape, k) - rectangle(*shape, s)
                    most = max(most, count)
                larger += most
            result.append((h, F, O, larger))
        return result

    def colour(self, least, s, h, p, g):
        if self.use_colours and (least, s, h, p, g) not in self.known:
            number, *totals = self.ask('colours', least, s, h, p, g)
            assert number == len(totals) and totals == sorted(totals, reverse=True)
            self.known[least, s, h, p, g] = [-t for t in totals]
            self.colourings += 1

    def colours(self, least, s, h, p, g):
        """The best bound from the colourings that are known and apply."""
        return min((bisect_right(totals, -(p + g)) for (i, s1, h1, p1, g1), totals in self.known.items()
                    if i <= least and (h1 < 0 or (h1 == h and s1 <= s)) and p1 <= p and g1 <= g), default=INFINITE)

    def bound_quartets(self, s, h, p, g):
        if (s, h, p, g) not in self.quartets:
            bound, *place = self.ask('quartets', s, h, p, g)
            assert place == [N, self.k, self.c, self.z]
            self.quartets[s, h, p, g] = bound

    def quartet_bound(self, s, h, p, g):
        return min((bound for (s1, h1, p1, g1), bound in self.quartets.items()
                    if h1 == h and s1 <= s and p1 <= p and g1 <= g), default=INFINITE)

    def surviving(self, case, s, p, p1, g, g1, sites):
        """The positions h that are not excluded."""
        n, k = N, self.k
        kind, cut = (0, 5) if case == 'U' else (k, k)
        W = R = INFINITE
        if k >= 5 and 8 * p > (n + 1)**2:
            W, R = marks.profile(n, k, p, max(1, n // 12), min(9, max(s, k)))
        J0 = labels.upper(n, k, p, s, cut, g, 1) if cut >= 5 else INFINITE
        L0 = labels.upper(n, k, p, s, max(s, cut), g, 1) if max(s, cut) >= 5 else INFINITE
        result = []
        for h, F, O, larger in sites:
            if F + O < p or larger < g:
                continue
            f, o = max(0, p - O), max(0, p - F)
            weight = self.root_weight(kind, h) - self.covered(kind, k, abs(self.c - h))[f]
            J, L = min(J0, self.colours(cut, s, h, p, g)), min(L0, self.colours(max(s, cut), s, h, p, g))
            Z = self.target - min(p1, F + O) - min(g1, larger)
            left = self.cap(case, s, p, weight, f, o, J, L, W, R, Z) >= Z
            if left and case == 'V':
                E = self.quartet_bound(s, h, p, g)
                if E < INFINITE:
                    J5 = min(labels.upper(n, k, p, s, 5, g, 1), self.colours(5, s, h, p, g))
                    left = self.cap(case, s, p, weight, f, o, E + J5, min(L, J5), W, R, Z) >= Z
            if left:
                result.append((h, F, O, larger))
        return result

    # ---- Division of a box ------------------------------------------------------------------------------------

    def close(self, case, s, p, p1, g, g1, sites):
        """Exclude p <= P <= p1, g <= G' <= g1 for all the sites h, or raise Open."""
        k, cut = self.k, 5 if case in 'UV' else self.k
        sites = self.surviving(case, s, p, p1, g, g1, sites)
        if not sites:
            return
        g1 = min(g1, max(x[3] for x in sites))
        p1 = min(p1, max(x[1] + x[2] for x in sites))
        if case == 'V':
            for h, *_ in sites:
                self.bound_quartets(s, h, p, g)
            sites = self.surviving(case, s, p, p1, g, g1, sites)
            if not sites:
                return
        for step in (60, 20, 1):
            self.colour(cut, s, -1, p // step * step, g // step * step)
            sites = self.surviving(case, s, p, p1, g, g1, sites)
            if not sites:
                return
        if p1 > p and (g1 - g < 8 or p1 - p >= g1 - g):
            middle = (p + p1) // 2
            self.close(case, s, p, middle, g, g1, sites)
            self.close(case, s, middle + 1, p1, g, g1, sites)
            return
        if g1 - g >= 4:
            self.halve_larger(case, s, p, p1, g, g1, sites)
            return
        if s > k:
            for x in sites:
                self.colour(cut, s, x[0], p, g)
                if self.surviving(case, s, p, p1, g, g1, [x]):
                    self.colour(max(s, cut), s, x[0], p, g)
            sites = self.surviving(case, s, p, p1, g, g1, sites)
            if not sites:
                return
        if g1 > g:
            self.halve_larger(case, s, p, p1, g, g1, sites)
            return
        if p1 > p:
            self.close(case, s, p, p, g, g1, sites)
            self.close(case, s, p + 1, p1, g, g1, sites)
            return
        J = min(self.colours(5 if case == 'U' else k, s, x[0], p, g) for x in sites)
        if case == 'U':
            J += self.crooked_quartets(s) + N - 4
        crooked = self.target - p - g - max(x[0] for x in self.lists(case, s))
        if self.larger_steps(k, s, p, max(0, crooked, 2 * crooked - J)) >= g:
            raise Open(f'case {case} s {s} P {p} G\' {g} pivot {self.c} residue {self.z} h {sites[0][0]}')

    def halve_larger(self, case, s, p, p1, g, g1, sites):
        middle = (g + g1) // 2
        self.close(case, s, p, p1, g, middle, sites)
        self.close(case, s, p, p1, middle + 1, g1, sites)


def main(words):
    control = words[-1:] == ['control']
    letters, first, last, *sizes = words[:-1] if control else words
    assert set(letters) <= set('AVFD')
    order = Closing(use_colours=not control)
    boxes = order.open_boxes(letters, set(map(int, sizes[0].split(','))) if sizes else None)
    boxes = {x: v for x, v in boxes.items() if v}
    print(f'n {N} cases {letters}{" s " + sizes[0] if sizes else ""}: boxes {sum(map(len, boxes.values()))}', flush=True)
    try:
        for c in range(int(last), int(first) - 1, -1):
            for z in range(6):
                for k in sorted({MINIMUM[case] for case, _ in boxes}):
                    order.place(k, c, z)
                    for (case, s), list_ in boxes.items():
                        if MINIMUM[case] == k:
                            sites = order.located(s)
                            for box in list_:
                                order.close(case, s, *box, sites)
            print(f'pivot {c} closed, colourings {order.colourings}', flush=True)
    except Open as problem:
        print('open:', problem)
        return 1
    order.server.close()
    launch.finish()
    return 0


if __name__ == '__main__':
    if len(sys.argv) < 4:
        raise SystemExit(__doc__)
    raise SystemExit(verdict(main(sys.argv[1:])))
