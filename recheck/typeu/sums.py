"""Two sums of pairs.tex over all orders of a range, in exact arithmetic.

empty  Section 14.4, 58 <= n <= 299: 5n + 2 + sum over d >= 1 of S(1+floor((n-1)/d), 4) <= B(n).
nine   eq:nine, 80 <= n <= 299: the bound for two sites whose omitters have at least nine sites.

Written from the text by a reader who also read the author's long.py (which came first was not
recorded). The lemmas behind the two formulas are taken from the article; only the comparison is made
here. As a control the same comparisons are made for smaller orders, where they must fail: this is
why the article uses other arguments there.
"""
from fractions import Fraction
from math import comb


def S(length, least):
    """Subintervals of at least `least` terms through a best site of a line with `length` terms."""
    return sum(min(j, length + 1 - j) for j in range(least, length + 1))


def B(n):
    return 1 + comb(n, 2) + (n - 1) // 4


def progressions(n, least):
    return sum(S(1 + (n - 1) // d, least) for d in range(1, n))


def empty(n):
    return progressions(n, 4) + 5 * n + 2 - B(n)


# Row 9 of the table of gates: (terms, step, price)
NINE = [(3, 4, 2), (2, 7, 2), (1, 6, 4), (1, 8, 2), (1, 9, 1), (1, 10, 3), (1, 12, 3), (1, 14, 1), (1, 18, 1)]


def nine(n):
    N = n - 1
    assert 2 * sum(price * (N // step) for _, step, price in NINE) <= 5 * N
    return (N + 84 + progressions(n, 9)
            + (2 * comb(n - 2, 2) + 5 * N + 7 * n - 2 * S(n, 9)) // 6 - B(n))


def report(name, value, first):
    values = {n: value(n) for n in range(28, 300)}
    fails = [n for n in values if values[n] > 0]
    largest, order = max((values[n], n) for n in range(first, 300))
    print(f'{name}: orders {first}..299, largest (bound - B) {largest} at n = {order}')
    print(f'{name}: control, the same comparison fails at', *fails)
    return largest <= 0 and len(fails) > 0


def main():
    print('sum of price/step in row nine', sum(Fraction(p, s) for _, s, p in NINE), '<= 5/2')
    return 0 if all([report('empty', empty, 58), report('nine', nine, 80)]) else 1


if __name__ == '__main__':
    raise SystemExit(main())
