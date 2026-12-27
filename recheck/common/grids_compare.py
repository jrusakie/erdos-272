"""Section 4 and the block bounds of Section 5, written from the text and
compared value by value with the author's grids.py and blocks.py.

Usage: python3 -B -S grids_compare.py CHECK_DIR SECONDS [SEED] [grids|blocks]
"""
import random, sys, time
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, isqrt
sys.path.insert(0, sys.argv[1])
from common import grids as G, blocks as B
seconds, seed = float(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1
part = sys.argv[4] if len(sys.argv) > 4 else "both"
random.seed(seed)
memo = lru_cache(None)
isprime = memo(lambda p: p > 1 and all(p % i for i in range(2, isqrt(p)+1)))
divs = memo(lambda g: [d for d in range(1, g+1) if g % d == 0])
phi = memo(lambda b: sum(gcd(b, i) == 1 for i in range(1, b+1)))


@memo
def closed_sets(g):
    """Divisor-closed sets with two primes, from their antichains of maximal elements."""
    out, stack = set(), [(frozenset([1]), [d for d in divs(g) if d > 1])]
    while stack:
        D, rest = stack.pop()
        out.add(D)
        for i, d in enumerate(rest):
            if d not in D:
                stack.append((D | frozenset(divs(d)), rest[i+1:]))
    return [D for D in out if sum(isprime(d) for d in D) >= 2]


@memo
def cover(D, u, x):
    """Least vertex cover, by increasing size over all vertex subsets."""
    V = [r for r in D if r != u and r % u == 0]
    must = {r for r in V if x and gcd(r, x) == u}
    edges = [(r, t) for r, t in combinations(V, 2) if gcd(r, t) == u and r not in must and t not in must]
    free = sorted({r for e in edges for r in e})
    for j in range(len(free)+1):
        for S in combinations(free, j):
            if all(r in S or t in S for r, t in edges):
                return len(must)+j


def room(n, g, k, q, u):
    return min(2*q, (n-1-k*g)*u//g)


def Lstar(n, g, k, q, D, x):
    return sum(room(n, g, k, q, u)*cover(D, u, x) for u in D)


def Lpi(n, g, k, q, D, pi):
    return sum(room(n, g, k, q, u)*sum(isprime(p) and p != pi and u*p in D for p in D) for u in D)


@memo
def rim(D):
    h = lcm(*D)
    return [d for d in divs(h) if d not in D and all(a in D for a in divs(d) if a < d)]


@memo
def b0(n, g, q, D, k):
    return (q*len(rim(D))-k*sum(phi(d) for d in D if d > 1)
            + min([Lstar(n, g, k, q, D, 0)]+[Lpi(n, g, k, q, D, p) for p in D if isprime(p)]))


@memo
def bstar(n, g, q, D, k):
    h = lcm(*D)
    def bx(x):
        return (q*sum(x % d != 0 for d in rim(D))-k*sum(phi(d) for d in D if x % d) + Lstar(n, g, k, q, D, x))
    best = None
    for v in D:
        if any(w > v and w % v == 0 for w in D):
            continue
        X = [x for x in divs(h) if x % v == 0 and x == lcm(*[d for d in D if x % d == 0])]
        val = max(min(bx(x), bx(y)) for x in X for y in X if gcd(x, y) == v)
        best = val if best is None else min(best, val)
    return best


def layers(g, D):
    """Interior offsets 0<i<g on a layer of D: reduced denominator of i/g."""
    return {i for i in range(1, g) if g//gcd(i, g) in D}


def corr(n, g, q, S, banned, k):
    return max([0]+[min(b0(n, g, q, D, k)+S, bstar(n, g, q, D, k)) for D in closed_sets(g) if not (layers(g, D) & banned)])


def Rq(n, g, q):
    D = frozenset(divs(g))
    return 0 if g == 1 else min([Lstar(n, g, 1, q, D, 0)]+[Lpi(n, g, 1, q, D, p) for p in D if isprime(p)])


def Hq(g, q):
    if g == 1 or q == 1:
        return 0
    pr = [p for p in divs(g) if isprime(p)]
    tot = 0
    for b in divs(g)[1:]:
        pb = [p for p in pr if b % p == 0]
        tot += max(0, q*(sum(p < min(pb) for p in pr)+2*sum(p != pr[0] for p in pb))-phi(b))
    return tot


count = bad = 0


def same(tag, mine, his):
    global count, bad
    count += 1
    if mine != his:
        bad += 1
        if bad < 10:
            print("DIFFERENT", tag, mine, his, flush=True)


start = time.time()
if part in ("grids", "both"):
    for g in range(1, 299):
        same(("sets", g), sorted(map(sorted, closed_sets(g))), sorted(map(list, G.ideals(g))))
        for q in range(1, 8):
            same(("H", g, q), Hq(g, q), G.rough(g, q))
    # The finite facts quoted in the corollary for n <= 39 and its extension to n = 79.
    odd = [(g, sorted(D), b0(39, g, 2, D, 1)) for g in range(1, 39) for D in closed_sets(g) if b0(39, g, 2, D, 1) > 1]
    same("exceptional case at 39", odd, [(6, [1, 2, 3], 3)])
    same("three fixed sites at 39", max(b0(39, g, 2, D, 2) for g in range(1, 20) for D in closed_sets(g)) <= 0, True)
    same("support at 39 and 79", all(Rq(39, g, 2) <= g-1 for g in range(1, 39)) and all(Rq(79, g, 2) <= g-1 for g in range(1, 79)), True)
    same("three fixed sites at 79", max(b0(79, g, 2, D, 2) for g in range(1, 40) for D in closed_sets(g)) <= 0, True)
    limit = seconds if part == "grids" else seconds/2
    while time.time()-start < limit:
        n = random.randint(21, 299); g = random.randint(1, n-1)
        if random.random() < .7:
            g = max(6, g-g % random.choice((6, 10, 12, 30))) if n > 7 else g
        k = random.choice((1, 1, 1, 2, 3)); q = random.choice((1, 2, 2, 3, 4, 5, 6)); S = random.choice((0, 0, 1, 2, 3, 5, 9))
        if k*g >= n:
            continue
        ban = set(random.sample(range(1, g), min(g-1, random.choice((0, 0, 1, 2, 4)))))
        his = G.correction(n, g, q, S, sum(1 << i for i in ban), k)
        # At S=0 the author uses the unreserved value, a weaker bound that the text allows.
        mine = corr(n, g, q, S, ban, k) if S else max([0]+[b0(n, g, q, D, k) for D in closed_sets(g) if not (layers(g, D) & ban)])
        same(("correction", n, g, q, S, sorted(ban), k), mine, his)
        same(("support", n, g, q), Rq(n, g, q), G.support(n, g, q))
    print("grid values", count, "different", bad, flush=True)


@memo
def pairs(n, g, q, S, T, L):
    full = corr(n, g, q, S, set(), 1)
    opts = [(frozenset(), 0)]
    for D in closed_sets(g):
        v = min(b0(n, g, q, D, 1)+T, bstar(n, g, q, D, 1))
        if v > 0:
            opts.append((frozenset(layers(g, D)), v))
    return full, opts


@memo
def fside(n, q, L, S, T):
    """f(0..K): the relaxed maximum of the paragraph 'Bounding F'."""
    K = 12 if q <= 3 else 7
    top = []
    for g in range(1, n):
        full, opts = pairs(n, g, q, S, T, L)
        v = full+(L-1)*max(o[1] for o in opts)
        if v > 0:
            top.append((-v, g))
    top.sort()
    tail = [-v for v, g in top[28:28+K]]
    head = sorted((g for v, g in top[:28]), reverse=True)

    @memo
    def go(i, banned, j):
        if i == len(head) or j == 0:
            return 0
        g = head[i]; low = frozenset(head[i+1:])
        best = go(i+1, banned-{g}, j)
        if g not in banned:
            full, opts = pairs(n, g, q, S, T, L)
            for forb, v in opts:
                best = max(best, full+(L-1)*v+go(i+1, (banned | forb) & low, j-1))
        return best
    return [max(go(0, frozenset(), j-i)+sum(tail[:i]) for i in range(min(j, len(tail))+1)) for j in range(K+1)]


def block(n, m, q, e, a, b, limit=5):
    res = []
    for L in range(3, limit+1):
        if L > 3 and not (m >= 8 and q >= 2):
            continue
        S, T = max(0, m-2-q), max(0, m-2-max(q, L-1))
        tab = fside(n, q, L, S, T); K = len(tab)-1
        f = lambda j: tab[j] if j <= K else min(j*tab[i]//i for i in range(1, K+1))
        f2 = lambda j: max(f(i)+f(j-i) for i in range(j+1))
        D = [[0]*(b+1) for _ in range(a+1)]
        for x in range(1, a+1):
            for y in range(1, b+1):
                D[x][y] = max(f(y)+D[x-1][y], f(x)+D[x][y-1])
        F = min(D[a][b], a*f2(b), b*f2(a))
        B0 = n-e-2-S+(L-1)*(n-e-a-b-T)
        res.append(((a*b*B0+F)//L, n-e-B0//L))
    return min(res)


@memo
def r01(n, q):
    v = [(Rq(n, g, q), g) for g in range(1, n)]
    return max(r for r, g in v), max(r+1-g for r, g in v)


def saving(n, m1, q, p, terms):
    r0, r1 = r01(n, q); H = max(m1-1, max(t[2] for t in terms)+r0)
    w = []
    for a, b, h in terms:
        w += [h+r1]*(1 if a == b == 1 else 2 if 1 in (a, b) else 3)
    w.sort(); top = w.pop(); D = sum(x*x for x in w); v = 0
    while not (p <= sum(range(m1, H+1))+sum(min(j, max(0, H+v-j+1)) for j in range(max(H+1, m1), H+v+1)) and 4*p <= D+(top+v)**2):
        v += 1
    return v


if part in ("blocks", "both"):
    c0, t0, seen = count, time.time(), set()
    params = []
    while time.time()-t0 < (seconds if part == "blocks" else seconds/2):
        if not params or random.random() < .04:      # each new (n,q,m) needs a new table
            params.append((random.choice((random.randint(21, 80), random.randint(21, 299))), random.choice((1, 1, 2, 2, 3, 4)), random.choice((5, 5, 6, 7, 8, 9, 12))))
        n, q, m = random.choice(params[-6:])
        a, b, e = random.randint(1, 14), random.randint(1, 14), random.randint(0, 6)
        if e+a+b+m > n:
            continue
        val = block(n, m, q, e, a, b); same(("block", n, m, q, e, a, b), val, B.block(n, m, q, e, a, b))
        terms = [(a, b, val[1])]
        for _ in range(random.randint(0, 3)):
            a, b, e = random.randint(1, 4), random.randint(1, 6), random.randint(0, 4)
            if e+a+b+m <= n:
                terms.append((a, b, B.block(n, m, q, e, a, b)[1]))
        p = random.randint(0, n*n//4); same(("saving", n, m, q, p, terms), saving(n, m, q, p, terms), B.saving(n, m, q, p, terms))
        seen.add((n, q, m))
    print("block and saving values", count-c0, "tables", len(seen))
print("values", count, "different", bad)
print("PASS" if count and not bad else "FAIL")
sys.exit(not count or bool(bad))
