"""Which positions does the checker visit, and are they all the positions that must be covered?

This program compares lists of positions. It does not check the inequality at any position.

  A. Thresholds: those of the Lean statements (read from the .lean file) against those of the
     checker (imported).
  B. Case L, orders 28 to 79: every state (n, m, r, s) with 4 <= m <= r <= s below the threshold
     of lem:bridge, against the cases emitted by the generators of the checker (imported, not
     copied). Then every rule is deleted at every order, to see that the gap is noticed.
  C. Case T, orders 28 to 299: every state (n, r, s). The loop bounds are transcribed.
  D. Numbers of positions deduced from the definitions, against logs/replay.log.

Case L: m is the smallest row size, H_j the intersection of all rows of size at most j,
r = min{j : |H_j| <= 1} and s = min{j : H_j is empty}.
"""
import re
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'checker' / 'check'))

from five import retained  # noqa: E402
from four import check as four_check, meter  # noqa: E402
from large.check import PARTS, upper_s  # noqa: E402
from six import coverage  # noqa: E402
from star.thresholds import threshold as checker_star  # noqa: E402
from three import check as three_check  # noqa: E402
from three.ranges import threshold as checker_broad  # noqa: E402

LEAN = (ROOT / 'lean' / 'Explora' / 'PlanoEnunciados.lean').read_text()
LOG = (ROOT / 'logs' / 'replay.log').read_text()
ANY = (0, 99)
failures = checks = 0


def check(condition, text):
    global failures, checks
    checks += 1
    failures += not condition
    print(('ok    ' if condition else 'FAIL  ') + text)


# ---------------------------------------------------------------- A. thresholds

def lean_ladder(name):
    """Read `def name (n) := if n <= a then b else ... else c` from the Lean file."""
    body = ' '.join(re.search(r'def ' + name + r' .*?:=\n(.*?)\n\n', LEAN, re.S).group(1).split())
    steps = [(int(a), int(b)) for a, b in re.findall('n \u2264 (\\d+) then (\\d+)', body)]
    last = int(re.search(r'else (\d+)$', body).group(1))
    return lambda n: next((value for end, value in steps if n <= end), last)


bridge_b, bridge_n = lean_ladder('bridgeB'), lean_ladder('bridgeN')
STAR_TABLE = [(int(a), int(b)) for a, b in re.findall(
    r'\((\d+),(\d+)\)', re.search(r'def starTable.*?\]', LEAN, re.S).group(0))]


def star(n):
    if n <= 31:
        return (2 * n + 2) // 3
    if n <= 239:
        return next(value for end, value in STAR_TABLE if n <= end)
    return (7 * (n - 1) + 49) // 50


def thresholds():
    check(all(star(n) == checker_star(n) for n in range(21, 300)),
          'star, 21..299: the threshold in Lean is the threshold of the checker')
    check(all(three_check.LAST[n - 28] >= star(n) - 1 for n in range(28, 240)),
          'three:center, 28..239: s runs at least to threshold - 1')
    check(all((7 * (e - 1) - 1) // 50 >= star(n) - 1 for e in range(240, 300)
              for n in range(240, e + 1)),
          'three:center, 240..299: the bound of a group reaches threshold - 1 in the whole group')
    check(all(star(n) <= n - 2 for n in range(28, 300)),
          'three:center, 28..299: s <= n - 3 in the whole range')
    check(all(checker_broad(n) >= bridge_n(n) for n in range(28, 300)),
          'T with |H_3| >= 2, 28..299: s runs at least to threshold - 1')
    check(all(upper_s(n) >= bridge_b(n) - 1 for n in range(80, 300)),
          'large, 80..299: s runs at least to threshold - 1')
    check(PARTS[0][0] == 80 and PARTS[-1][1] == 999
          and all(a[1] + 1 == b[0] for a, b in zip(PARTS, PARTS[1:])),
          'large: the ranges of orders are contiguous from 80 to 999')


# ---------------------------------------------------------------- B. case L, orders 28 to 79

def rules(n):
    """The rules available at order n, as (label, m, (r_min, r_max), (s_min, s_max)).

    m is ('==', value) or ('>=', value). The range lemmas were entered by hand from the article.
    All other rules come from the generators of the checker.
    """
    out = []

    def add(label, sign, m, r=ANY, s=ANY):
        out.append((label, (sign, m), r, s))

    if n <= 36:
        add('five(1)', '>=', 5)
    if n <= 37:
        add('four.short', '==', 4, (6, 99))               # four.tex, "we can exclude even r >= 6"
    if n in (37, 38):
        add('price 15', '>=', 6)                          # check/six/prices.py
    if 37 <= n <= 49:
        add('gain6', '>=', 4, (7, 99))                    # six:gain6
    if 50 <= n <= 65:
        add('prefix 8/4', '>=', 4, (8, 99))               # six:prefix
    if 66 <= n <= 79:
        add('prefix 9/4', '>=', 4, (9, 99))
    if 66 <= n <= 72:
        add('prefix 8/8', '>=', 8)

    # Smallest size four.
    cases = list(meter.cases(n))
    assert sorted((c, s) for _, _, c, s in four_check.coverage(n)) == sorted(cases), n
    for c, s in cases:
        r = 4 if c in 'ABNUV' else 5 if c in 'DF' else 6
        add('four.' + c, '==', 4, (r, r), (s, s))
    if n <= 36:
        add('five(1), one quartet', '==', 4, (5, 5))

    # Smallest size five.
    if n >= 34:                                           # check/five/distinguished.py
        add('five.distinguished', '==', 5, (5, 5), (5, 13 if n <= 60 else 14 if n <= 70 else 15))
    if n == 37:
        add('e>=38', '==', 5, (6, 6))                     # check/five/tariffs.py
    if n >= 38:
        for c in retained.cases(n):
            name = c.method if isinstance(c.method, str) else 'Several'
            add('five.retained.' + name, '==', 5, (max(c.pair, 5), c.r), (c.common, c.s))
    if n >= 50:
        add('five.seven', '==', 5, (7, 7), (7, 7))
        for c in coverage.short(n):
            add('six.short', '==', c.a, (c.r, c.r), (c.s if c.s < 15 else c.r + 2, c.s))

    # Smallest size six or more.
    if n >= 39:
        for c in list(coverage.tall(n)) + (list(coverage.upper(n)) if n >= 50 else []):
            name = c.method if isinstance(c.method, str) else 'x'
            phase = f' [{c.first},{c.last}]' if c.first else ''
            add(f'six.{name} k={c.k}{phase}', '==' if c.a < 8 else '>=', min(c.a, 8),
                (max(c.pair, c.a), c.r), (max(c.common, c.a), c.s))
    if 39 <= n <= 59:
        add('six.narrow', '==', 6, (6, 6), (6, 6))
    if 41 <= n <= 61:
        add('six.narrow', '==', 6, (6, 6), (7, 7))
    if n >= 50:
        add('six.sevens', '==', 6, (7, 7), (7, 7))
    return out


def applies(rule, m, r, s):
    _, (sign, value), (r0, r1), (s0, s1) = rule
    return (m == value if sign == '==' else m >= value) and r0 <= r <= r1 and s0 <= s <= s1


def states(n):
    top = bridge_b(n)
    return [(m, r, s) for m in range(4, top) for r in range(m, top) for s in range(r, top)]


WHOLE = ('gain6', 'prefix', 'price', 'four.short')        # each of these closes a state alone


def closed(n, state, labels):
    """Is the state closed? If the article splits it into alternatives, all must be present."""
    m, r, s = state
    t = set(labels)
    if 'five(1)' in t or any(x.startswith(WHOLE) for x in t):
        return True
    if m == 4 and r == 4 and s == 4:
        return {'four.A', 'four.B'} <= t
    if m == 4 and r == 4:
        return {'four.N', 'four.U', 'four.V'} <= t
    if m == 4 and r == 5:                                 # several quartets, and just one
        return 'four.D' in t and ('four.F' in t or 'five(1), one quartet' in t)
    if m == 4 and r == 6:
        return {'four.S', 'four.K'} <= t
    if m == 5 and r == 5:                                 # with and without a distinguished
        return 'five.distinguished' in t and (            # intersection
            n == 37 or 'five.retained.class' in t or n == 38 and s == 6)
    if m == 5 and r == 6:                                 # several shortest rows, and just one
        return 'e>=38' in t or 'five.retained.Several' in t and (
            n == 38 or 'five.retained.cross' in t)
    if ('six.none k=6' in t and m == 6 or 'six.none k=7' in t and m == 7 or 'six.none k=8' in t):
        return True
    if m == 6 and r == 6:
        return 'six.class k=7' in t and ('six.split k=6' in t or 'six.narrow' in t)
    if m == 6 and r == 7:
        return 'six.sevens' in t or {'six.split k=7', 'six.cross k=7'} <= t
    if m == 7 and r == 7:
        return 'six.class k=8' in t and (
            'six.split k=7' in t or {'six.split k=7 [3,5]', 'six.edge k=7'} <= t)
    if m in (6, 7) and r == 8:
        return 'six.cross k=8' in t and (s > 8 or 'six.split k=8' in t)
    if m == 8:
        return {'six.split k=8', 'six.class k=9'} <= t
    return bool(t)


def case_l():
    coverage.allowance = lambda *a: 0                     # a numerical price, not needed here
    total, holes, found = 0, [], 0
    redundant = {}
    for n in range(28, 80):
        available, todo = rules(n), states(n)
        labels = {st: {q[0] for q in available if applies(q, *st)} for st in todo}
        total += len(todo)
        holes += [(n, st, sorted(labels[st])) for st in todo if not closed(n, st, labels[st])]
        for name in {q[0] for q in available}:
            if all(closed(n, st, labels[st] - {name}) for st in todo):
                redundant.setdefault(name, []).append(n)
            else:
                found += 1
    for hole in holes[:20]:
        print('   GAP', *hole)
    check(not holes, f'L, 28..79: {total} states (n,m,r,s), {len(holes)} not covered')
    extra = sum(map(len, redundant.values()))
    print(f'      one rule deleted at one order: {found} deletions leave a gap, {extra} do not')
    for name, orders in sorted(redundant.items()):
        print(f'      covered twice: {name} at orders {orders}')
    check(found > 0, 'control: a deleted rule is noticed')


# ---------------------------------------------------------------- C. case T, orders 28 to 299

def case_t():
    total = holes = 0
    for n in range(28, 300):
        top = checker_broad(n)
        for s in range(4, bridge_n(n)):
            for r in range(4, s + 1):
                for several in (False, True):             # one triple, or several
                    total += 1
                    # check/three/ranges.py from 106 on, check/three/positions.py before. At
                    # n <= 36, and at 37 in one case, the latter skips r >= 6: three/prefix.tex
                    # excludes those states.
                    holes += s >= top
    check(holes == 0, f'T with |H_3| >= 2, 28..299: {total} states (n,r,s,several), '
                      f'{holes} not covered')


# ---------------------------------------------------------------- D. numbers of positions

def logged(pattern):
    """All matches of the pattern in the log, as tuples of integers."""
    rows = [x if isinstance(x, tuple) else (x,) for x in re.findall(pattern, LOG)]
    return [tuple(map(int, x)) for x in rows]


def boxes(n, cap):
    return n * sum(min(b, cap) - 3 for b in range(4, n))


def counts():
    same, total = True, 0
    seen = logged(r'One common site through (\d+): \[(\d+),')
    for n, value in seen:
        placements = sum(n - left - max(1, w) for left in range(n - 1) for w in range(n - left)
                         if max(1, w) < n - left)
        total += placements * (star(n) - 4)
        same &= total == value
    check(same and [n for n, _ in seen] == list(range(28, 52)),
          f'pairs.one, 28..51: positions (L,w,g,s) as logged at {len(seen)} orders, total {total}')

    same, total, seen = True, 0, dict(logged(r'Through order (\d+) \[(\d+),'))
    for n in range(28, 1000):
        total += boxes(n, 9 if n < 80 else 8)
        same &= seen.get(n, total) == total
    check(same and len(seen) == 12,
          f'pairs.both, 28..999: boxes (b,w,a) as logged at {len(seen)} cuts, total {total}')
    check(logged(r'Checked ranks pair (\d+) (\d+)') == [(n, boxes(n, 9)) for n in range(13, 28)],
          'pairs.both, 13..27: boxes as logged')

    value = logged(r'explicit AP enumeration \[(\d+), (\d+), (\d+),')[0][0]
    total = sum(comb(n + 1, 3) + comb(n, 2) for n in range(28, 58))
    check(value == total, f'pairs.direct, 28..57: positions (x,Y,p) with x <= p <= Y, {total}')
    check(logged(r'Checked ranks link (\d+) (\d+)')
          == [(n, comb(n + 1, 2) * (n - 6) * (1 if n < 20 else 2)) for n in range(13, 28)],
          'three.links, 13..27: positions (l,w,s) with 4 <= s <= n-3 as logged')
    check(logged(r'n=(\d+) exclusive=\[(\d+), (\d+)\]')
          == [(n, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) // 2,
               n * (n - 1) * (n - 2) * (n - 3) // 4) for n in range(13, 28)],
          'pairs.two, 13..27: placements as logged')
    check(logged(r'n=(\d+) min=3 placements=(\d+)')
          == [(n, (n + 1) // 2 * comb(n - 1, 2)) for n in range(13, 28)],
          'pairs.star, 13..27: placements as logged')
    check([n for n, in logged(r'\[three\] empty (\d+),')] == list(range(28, 74)),
          'three.empty: every order 28..73')
    groups = logged(r'Triple counts (\d+) (\d+) ')
    check(groups[0][0] == 106 and all(a[1] + 1 == b[0] for a, b in zip(groups, groups[1:])),
          'three.ranges: the groups of orders are contiguous from 106')

    seen = {(n, k): value for n, k, value in logged(r'\[four\] Passed (\d+) (\d) (\d+) ')}
    expected = {}
    for n in range(28, 80):
        for c, _ in meter.cases(n):
            k = 4 if c in 'AUV' else 5 if c in 'BNDF' else 6
            expected[n, k] = expected.get((n, k), 0) + 1
    check(all(seen.get(k) == value for k, value in expected.items()),
          f'four, 28..79: cases at each (n,k) as logged, total {sum(expected.values())}')
    for text, pattern, orders in (
            ('six: general bounds', r'General bounds (\d+) ', range(39, 80)),
            ('six: narrow', r'Six-site intersections (\d+) ', range(39, 62)),
            ('five: distinguished', r'\[five\] Distinguished (\d+) ', range(34, 80)),
            ('five: seven', r'\[five\] Seven (\d+) ', range(50, 80))):
        check({n for n, in logged(pattern)} == set(orders),
              f'{text}: every order {orders[0]}..{orders[-1]}')


if __name__ == '__main__':
    thresholds()
    case_l()
    case_t()
    counts()
    if failures:
        sys.exit(f'FAILED positions: {failures} of {checks} checks')
    print(f'PASS positions: {checks} checks')
