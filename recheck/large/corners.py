"""The joint bound from missing ordinary intervals (large:corners), in two ways.

usage: corners.py BINARY CASES FAMILIES    BINARY is the compiled checker/check/large/corners.rs

First, random parameters with 12 <= n <= 17: the value of the checker against one computed cell by
cell from the definitions. Then, random families of intervals on at most 30 sites: the number of
labels compatible with the family is at most the value of the checker.
"""
import random
import subprocess
import sys
from functools import lru_cache


def is_ap(s):
    return len(s) > 0 and all(b - a == s[1] - s[0] for a, b in zip(s, s[1:]))


def blocks(n, K, d):
    """(step, terms) for the blocks at destination d: K terms, or 2K-1 terms of step d/2."""
    kinds = [(d, K)] + ([(d // 2, 2 * K - 1)] if d % 2 == 0 else [])
    return [(f, [a + i * f for i in range(size)]) for f, size in kinds for a in range(n - (size - 1) * f)]


def excluded(x, f, block):
    return x in block or x in (block[0] - f, block[-1] + f)


def forced(n, m, p, c, d, x, K):
    """{t: g}: for each feasible t the least height g of the vacant rectangle that label x forces."""
    if x > c:
        return forced(n, m, p, n - 1 - c, d, n - 1 - x, K)
    X, Y, result = c + 1, n - c, {}
    for f, block in blocks(n, K, d):
        if excluded(x, f, block):
            continue
        l1, l2 = ([y for y in reversed(block) if y < x] + [-1, -1])[:2]
        r1, r2 = ([y for y in block if y > x] + [n, n])[:2]
        middle = l1 >= 0 and r1 < n and l1 + r1 == 2 * x
        allowed = []
        for i in range(X):
            for j in range(min(Y, n - m - i + 1)):
                e = n - 1 - j
                if i <= x:
                    good = l1 < i and e < r2 or l2 < i <= l1 and e < (r2 if middle else r1)
                elif len(block) == 2 * K - 1:
                    good = i <= block[K - 1] <= e
                elif r2 == n:
                    good = r1 < n and i <= r1 <= e
                else:
                    good = any(i <= y <= e for y in range(r1, n, d))
                if good:
                    allowed.append(max(i, j))
        for t in set(allowed):
            if sum(u >= t for u in allowed) >= p:
                result[t] = min(result.get(t, n), Y, n - r2)
    return result


def by_definition(n, m, p, K, first, step, credit):
    best = 0
    for c in range((n + 1) // 2):
        X, Y = c + 1, n - c

        def cost(rows, columns):
            return sum(i + j <= n - m for i in rows for j in range(columns))

        A = cost(range(X), Y) - p - credit
        if A < 0:
            continue
        labels = {(d, x): forced(n, m, p, c, d, x, K) for d in range(first, (n - 1) // (K - 1) + 1) for x in range(n)}
        for t in range(Y):
            if cost(range(min(t, X)), t) > A:
                continue
            free, profit = 0, {}
            for (_, x), heights in labels.items():
                g = heights.get(t)
                if g == 0:
                    free += 1
                elif g is not None:
                    cell = (x, g - 1) if x <= c else (g - 1, n - 1 - x)
                    profit[cell] = profit.get(cell, 0) + 1

            def bound(fee):
                @lru_cache(None)
                def rest(i, width):
                    if i == X:
                        return 0
                    low, high = t if i < t else 0, t if i >= t or i == X - 1 else Y
                    return max((1000 * sum(profit.get((i, j), 0) for j in range(w)) - fee * cost([i], w) + rest(i + 1, w)
                                for w in range(low, min(high, width) + 1)), default=-10 ** 9)
                return free + (rest(0, Y) + fee * A) // 1000

            best = max(best, min(map(bound, range(0, 1501, step))))
    return best


def compatible(interval, x, block, K):
    """Do the interval and each core, with the label x, meet in an AP?"""
    cores = [block[:K], block[K - 1:]] if len(block) == 2 * K - 1 else [block]
    return all(is_ap(sorted(y for y in core + [x] if interval[0] <= y <= interval[1])) for core in cores)


def random_family(n, m, K, first):
    """Intervals through one site that are compatible with some labels, and all their labels."""
    c = random.randrange(n)
    every = [(a, b) for a in range(c + 1) for b in range(c, n) if b - a + 1 >= m]
    labels = [(d, x, block) for d in range(first, (n - 1) // (K - 1) + 1) for f, block in blocks(n, K, d)
              for x in range(n) if not excluded(x, f, block)]
    family = every
    for _ in range(random.randint(1, 6) if every and labels else 0):
        _, x, block = random.choice(labels)
        family = [I for I in family if compatible(I, x, block, K)] or family
    found = {(d, x) for d, x, block in labels if all(compatible(I, x, block, K) for I in family)}
    # Intervals through the site, contained in a member but not members themselves.
    vacant = sum(I not in family and any(J[0] <= I[0] and I[1] <= J[1] for J in family) for I in every)
    return family, len(found), vacant


def main(binary, cases, families):
    server = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def checker(*args):
        print(*args, file=server.stdin, flush=True)
        return int(server.stdout.readline())

    def parameters(largest):
        n, m = random.randint(12, largest), random.choice([4, 5, 6])
        K = random.randint(max(4, m - 1), 6)
        return n, m, K, random.randint(1, (n - 1) // (K - 1))

    random.seed(1)
    print('example of the article, n = 65:', checker(65, 5, 733, 4, 5, 25, 0))
    different = 0
    for _ in range(cases):
        n, m, K, first = parameters(17)
        rows = sum(min(j, n + 1 - j) for j in range(m, n + 1))
        p = random.randint(1, rows)
        args = n, m, p, K, first, 100, random.choice([0, 0, min(3, rows - p)])
        different += checker(*args) != by_definition(*args)
    print(f'{cases} cases by definition, {different} different')
    done = broken = tight = 0
    while done < families:
        n, m, K, first = parameters(30)
        family, found, vacant = random_family(n, m, K, first)
        if not family:
            continue
        done += 1
        for credit in (0, vacant):
            slack = checker(n, m, len(family), K, first, random.choice([25, 100]), credit) - found
            broken += slack < 0
            tight += slack == 0
    print(f'{families} families, {2 * families} bounds, {tight} equalities, {broken} violated')
    server.stdin.close()
    return different + broken + server.wait()


if __name__ == '__main__':
    sys.exit(1 if main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3])) else 0)
