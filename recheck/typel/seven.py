"""The case r = s = 7 of minimum size five (article, five/seven.tex) for 50 <= n <= 79.

usage: seven.py FIRST LAST [control]        control: with the target lowered by 60, a range must stay open

Written from the text; whether before or after reading the author's program was not recorded. For each
of the four choices of short witnesses, the range of P (ordinary rows of at least seven sites) is
bisected until the iteration that ends in (six:iterate) excludes every part.

Computed here: the debits E, the numbers U_d of six:pitch, the bounds of six:holes (gaps.cpp; compared
with the author's holes.py), the lists of witnesses, the cap on P with extensions. Imported from
../../checker/check: the block bounds of lem:blocks (common.blocks), the bound on J of labels:bound
(large.labels.upper), five:native (five.native.pitch), and the catalogues of sets with small f
(six.prices; pricing.py computes one of the two again).
"""
import sys
from functools import cache
from math import comb

from tools import Server, bill, crooked_triples, gains, stock, target, verdict

from common import blocks, launch           # noqa: E402  the author's modules
from five import native                     # noqa: E402
from large.labels import upper              # noqa: E402
from six import holes, prices               # noqa: E402

K = 7
TAGS = ((3, 1), (4, 3), (9, 1), (6, 4), (8, 1), (10, 2), (9, 1), (12, 1))        # (b, v) in the list T_7
CASES = ('distinguished', 'four', 'quintuples')                                 # items 1, 2, 3 of the text


class Order:
    def __init__(self, n, gaps, lower=0):
        self.n, self.gaps = n, gaps
        self.target = target(n) - lower
        self.steps = range(2, 1 + (n - 1) // (K - 1))
        self.all_steps = [stock(1 + (n - 1) // d, K) for d in self.steps]
        self.ordinary = [x[-1] for x in gains([(n, K, u, 1) for u in range(2 * n + 1)])]
        self.larger = {d: [x[-1] for x in gains([(1 + (n - 1) // d, K, u, d) for u in range(34)])] for d in self.steps}
        self.compared = self.leaves = 0
        size = next(x for x in (49, 61, 72, 79) if x >= n)
        sevens, eights = (prices.catalogue(prices.executable('shapes'), 79, *x) for x in ((7, 21), (8, 33)))
        self.debit = bill(sevens, size, 21, 15)
        self.exact_debit = bill(sevens, n, 21, 15)
        self.debit8 = {p: bill(eights, size, p, 21) for p in (32, 33)}
        self.contact = cache(self.contact)
        self.vacancies = cache(self.vacancies)

    def vacancies(self, p, w, width):
        """Lower bound for H by six:holes, in steps of `width`."""
        n, first = self.n, 0
        end = (n + 1)**2 // 4 - p + 1
        weight = sum(v * ((n - 1) // b) for b, v in TAGS)
        while first < end and self.gaps.ask(n, K, weight, p, w, first, min(first + width, end) - 1) == (0,):
            first += width
        assert min(first, end) == holes.raw(n, K, p, w, width)
        self.compared += 1
        return min(first, end)

    def block_sum(self, low, parts):
        """Block bounds for parts (size, excluded, a, b), less the saving for `low` ordinary rows."""
        total, terms = 0, []
        for size, excluded, a, b in parts:
            value, width = blocks.block(self.n, size, 2, excluded, a, b)
            total += value
            terms.append((a, b, width))
        return total - (blocks.saving(self.n, K, 2, low, terms) if low else 0)

    def witnesses(self, low, a, b, z, distinguished):
        """Two rows of sizes a and b with z common sites."""
        lists = [[7] * t + [7 - t] * (z - t) for t in range(1, z)] if distinguished else [[7] * z]
        return max(self.block_sum(low, [(7, i, 1, size) for i, size in enumerate(sizes)] + [(7, z, a - z, b - z)])
                   for sizes in lists)

    def contact(self, case, extensions, low):
        """The bound on W from the witnesses, if at least `low` ordinary rows occur."""
        def pair(a, b, z, distinguished=False):
            return self.witnesses(low, a, b, z, distinguished)
        if case == 'distinguished':
            return max([pair(5, 5, z, True) for z in (2, 3, 4)] + [pair(5, 6, z, z == 4) for z in (2, 3, 4)])
        if case == 'four':
            return pair(5, 6, 4)
        if case == 'quintuples':
            return max(pair(5, 7, z) for z in (1, 2, 3, 4))
        second = self.block_sum(low, [(7, max(0, extensions - 6), 1, 1), (7, 1, 1, 6), (7, 1, 4, 6)])
        return max(min(second, pair(5, 7, 1)), pair(5, 7, 2), pair(5, 7, 3), 0)

    def charges(self, case, extensions):
        """X, the number of shorter rows, and the triples (p, q, debit)."""
        n, first = self.n, (21, 15, self.debit)
        if case == 'distinguished':
            return n + 6, [first]
        if case == 'four':
            return n + 6, [first] + [(p, 21, self.debit + (p - 21) * (3 * n - 16) + self.debit8[p]) for p in (32, 33)]
        if case == 'quintuples':
            return 8, [first]
        return extensions + 1, [(21, 15, self.exact_debit - (10 * extensions - 40))]

    def excluded(self, case, low, high, extensions, state):
        """The iteration for low <= P <= high. Returns None if excluded, else the improved bounds."""
        n, d_range = self.n, self.steps
        fine = high - low < 32
        width, rounds = (1, 9) if high - low < 4 else (5, 6 if fine else 1)
        shorter, charges = self.charges(case, extensions)
        T, W = self.target - shorter, self.contact(case, extensions, low)
        g, w, h, J, stocks = state or (0, 0, 0, 2**n, self.all_steps)
        for turn in range(rounds):
            before = g, w, h, J, stocks
            J = min(J, upper(n, K, low, 7, K, g, 1))
            if fine and low:
                J = min(J, upper(n, K, low, 7, K, g, 4))
            v = T - high - sum(stocks)
            w = max(w, v, 2 * v - J)
            g = max(g, T - high - min(W, (W + J) // 2))
            if w > W or g > sum(stocks):
                return None
            if fine and low and w > 0 and 3 * low > stock(n, K):
                h = max(h, self.vacancies(low, w, width) - comb(K, 2))
                if low + h > stock(n, K):
                    return None
            for p, q, debit in charges:
                own = min(gain + (p - j) * ((high if j <= p else low) + h) for j, gain in enumerate(self.ordinary))
                base = p * (T + h) - crooked_triples(n) - debit - (p - q) * J - own
                for r in range(p, -1, -1) if fine else (p,):
                    need = base - sum(min(self.larger[d][j] + (r - j) * s for j in range(r + 1))
                                      for d, s in zip(d_range, stocks))
                    if need > 0:
                        if r == p:
                            return None
                        g = max(g, -(-need // (p - r)))
            if g > sum(stocks):
                return None
            if fine and turn and before == (g, w, h, J, stocks):
                break
            if fine and w > 0:
                stocks = [min(s, stock(1 + (n - 1) // d, K) - native.pitch(n, K, 7, 7, low, w, d, h))
                          for d, s in zip(d_range, stocks)]
        return g, w, h, J, stocks

    def close(self, case, low, high, state=None, extensions=0, caps=None):
        """Bisect. With caps, `extensions` is the largest number that allows P >= low."""
        while caps and extensions and low > caps[extensions]:
            extensions -= 1
        if not (caps and not extensions):
            state = self.excluded(case, low, high, extensions, state)
            if state:
                if low == high:
                    raise ArithmeticError(f'n {self.n} {case}: P = {low} is not excluded')
                middle = (low + high) // 2
                self.close(case, low, middle, state, extensions, caps)
                self.close(case, middle + 1, high, state, extensions, caps)
                return
        self.leaves += 1

    def caps(self):
        """The largest P for f = 1, ..., n-5 extensions of an AP quintuple."""
        n, result = self.n, [None]
        for f in range(1, n - 4):
            most = 0
            for d in range(1, 1 + (n - 1) // 4):
                length = max(l for l in range(1, n + 1) if l == 1 or l <= n - f + (l > 2 * d) + (l > 6 * d)
                             + (min(4, (l - 1) // d) if d % 2 == 0 else 0))
                most = max(most, max(d * d, d * (n - 4 * d)) + (stock(length, K) if length > d else 0))
            result.append(most)
        assert result[1:] == sorted(result[1:], reverse=True)
        return result

    def run(self):
        counts, caps = [], self.caps()
        for case in (*CASES, 'extensions'):
            self.leaves = 0
            for low in range(0, stock(self.n, K) + 1, 64):
                high = min(stock(self.n, K), low + 63)
                if case == 'extensions':
                    self.close(case, low, high, extensions=self.n - 5, caps=caps)
                else:
                    self.close(case, low, high)
            counts.append(f'{case} {self.leaves}')
        print(f'n {self.n} ranges of P: {", ".join(counts)}; bounds equal to holes.py {self.compared}', flush=True)


def main(words):
    first, last, *control = words
    gaps, result = Server('gaps'), 0
    for n in range(int(first), int(last) + 1):
        try:
            Order(n, gaps, 60 if control else 0).run()
        except ArithmeticError as problem:
            print(problem)
            result = 1
    gaps.close()
    launch.finish()
    return result


if __name__ == '__main__':
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    raise SystemExit(verdict(main(sys.argv[1:])))
