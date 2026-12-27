"""pairs:gap (pairs.tex): the count pairs:strips, exhaustively for right arms R up to 13.

Rooted rows whose nearest sites on both sides of the ordinary omitters are x and z contain the
grid of pitch d = z-x from 0 to z. One row also has the site h below x, one the site v above z.
For every choice of x, z, h, v and of the common interval [c,e] and least length s of the
omitters, the program checks that

  1. the left side of pairs:strips is the size of the union of the three classes of vacant
     intervals, so that their overlap is subtracted correctly;
  2. each of these intervals meets some row of the group in a set that is not a nonempty AP.
"""


def rectangle(a, b, k):
    """R(a,b;k): pairs 0 <= i < a, 0 <= j < b with 1+i+j >= k."""
    return sum(1 for i in range(max(a, 0)) for j in range(max(b, 0)) if 1 + i + j >= k)


def is_ap(sites):
    s = sorted(sites)
    return bool(s) and all(b - a == s[1] - s[0] for a, b in zip(s, s[1:]))


def rows(x, z, h, v, R):
    """The rows of the group, or None if h or v is on the grid (not a valid choice)."""
    d = z - x
    grid = set(range(0, z + 1, d))
    if h and h % d == 0 or v <= R and v == z + d:
        return None
    chosen = [grid | {h}] if h else []
    if v <= R:
        chosen.append(grid | {v})
    return chosen or [grid]


def check(R, x, z, h, v, c, e, s, group):
    def slots(a, b):
        return rectangle(a, R - b + 1, s + a - b)
    through = [(p, q) for p in range(1, c + 1) for q in range(e, R + 1) if q - p + 1 >= s]
    vacant = [(p, q) for p, q in through
              if p > x and q < z or p <= h and q >= z or p <= x and q >= v]
    count = (rectangle(c - x, z - e, s - (e - c + 1) + 1)
             + slots(h, z) + slots(x, v) - slots(h, v))
    return (len(through) == slots(c, e) and count == len(vacant)
            and all(any(not is_ap(row.intersection(range(p, q + 1))) for row in group)
                    for p, q in vacant))


def main():
    cases = failures = 0
    for R in range(3, 14):
        for x in range(1, R):
            for z in range(x + 2, R + 1):
                if x % (z - x):
                    continue
                for h in range(x):
                    for v in range(z + 1, R + 2):
                        group = rows(x, z, h, v, R)
                        if group is None:
                            continue
                        for c in range(x + 1, z):
                            for e in range(c, z):
                                for s in range(e - c + 1, min(R, e - c + 6) + 1):
                                    cases += 1
                                    failures += not check(R, x, z, h, v, c, e, s, group)
    print(f'{cases} cases, {failures} failures')
    return failures


if __name__ == '__main__':
    raise SystemExit(1 if main() else 0)
