"""Search for counterexamples to two steps of the block bounds of Section 5.

fee:    for actual positions of two disjoint lists, the sum of the corrections of
        all cross pairs is at most F (the author's program computes F).
saving: for actual ordinary intervals through a pivot, assigned to blocks, the sum of
        the extensions v_xy is at least the simultaneous saving that is deducted.
Usage: python3 -B -S blocks_search.py CHECK_DIR SECONDS SEED [mutation 0/1]
"""
import random, sys, time
from functools import lru_cache
sys.path.insert(0, sys.argv[1])
from common import grids, blocks
seconds, mut = float(sys.argv[2]), int(sys.argv[4]) if len(sys.argv) > 4 else 0
random.seed(int(sys.argv[3])); start = time.time()
ideals = lru_cache(None)(lambda g: [(grids.sites(g, D), D) for D in grids.ideals(g)])


@lru_cache(None)
def corr(n, g, q, S, near):
    """Literal maximum with the layers through the nearer marks forbidden."""
    return max([0]+[min(grids.base(n, g, q, D)+S, grids.reserved(n, g, q, D)) for mask, D in ideals(g) if not mask & near])


def fee_exact(n, q, L, S, T, A, B):
    total = 0
    for x in A:
        for y in B:
            lo, hi = min(x, y), max(x, y)
            near = sum(1 << (z-lo) for z in A+B if lo < z < hi)
            total += corr(n, hi-lo, q, S, 0)+(L-1)*corr(n, hi-lo, q, T, near)
    return total


fees = worst_fee = tight_fee = bad = 0
while time.time()-start < seconds/2:
    n = random.choice((24, 31, 38, 45, 60, 79)); q = random.choice((1, 2, 2, 3)); L = 3 if q == 1 else random.choice((3, 4, 5))
    m = random.randint(5 if L == 3 else 8, 9); S, T = max(0, m-2-q), max(0, m-2-max(q, L-1))
    a, b = random.choice((1, 1, 2, 3, 4)), random.randint(1, 5)
    pars = n, q, L, S, T
    F = min(a*blocks.star(*pars, b), b*blocks.star(*pars, a), blocks.ordering(*pars, a, b))
    pts = random.sample(range(n), a+b); val = fee_exact(*pars, pts[:a], pts[a:])
    for _ in range(150):
        new = pts[:]; new[random.randrange(a+b)] = random.randrange(n)
        if len(set(new)) < a+b:
            continue
        v = fee_exact(*pars, new[:a], new[a:]); fees += 1
        if v >= val:
            pts, val = new, v
    tight_fee += val == F and F > 0
    if val > F-(mut and F > 0):
        bad += 1
        if bad < 4:
            print("FEE", pars, a, b, sorted(pts[:a]), sorted(pts[a:]), val, F)
    worst_fee = max(worst_fee, val-F)
print("fee: positions", fees, "largest excess", worst_fee, "attained", tight_fee, flush=True)

trials = tight = 0; worst = -99
while time.time()-start < seconds:
    n = random.randint(10, 24); q = random.choice((1, 2)); m1 = random.randint(3, 6); c = random.randrange(n)
    bl = []
    for _ in range(random.choice((1, 1, 2, 3))):
        a, b = random.choice(((1, 1), (1, 2), (1, 3), (2, 2), (2, 3)))
        P = random.sample(range(n), a+b); bl.append((P[:a], P[a:], random.randint(1, n//2)))
    I = [(i, j) for i in range(c+1) for j in range(c, n) if j-i+1 >= m1]
    pairs = [(k, min(x, y), max(x, y), h) for k, (A, B, h) in enumerate(bl) for x in A for y in B]
    slack = [h+grids.support(n, y-x, q)+random.choice((0, 0, 0, 1, 3)) for k, x, y, h in pairs]
    shift = [random.randint(0, 3) for _ in pairs]
    def family(slack, shift):
        # windows: at each pair the union has at most the given length
        out = 0; ext = [None]*len(pairs)
        for i, j in I:
            for k in range(len(bl)):
                inside = [t for t, (kk, x, y, h) in enumerate(pairs) if kk == k and i <= x and y <= j]
                if inside and all(pairs[t][2]+max(0, slack[t]-(pairs[t][2]-pairs[t][1]+1)-shift[t]) >= j and pairs[t][1]-shift[t] <= i for t in inside):
                    out += 1
                    for t in inside:
                        e = ext[t]; ext[t] = (min(i, e[0]), max(j, e[1])) if e else (i, j)
                    break
        v = sum(max(0, e[1]-e[0]+1-pairs[t][3]-grids.support(n, pairs[t][2]-pairs[t][1], q)) for t, e in enumerate(ext) if e)
        need = blocks.saving(n, m1, q, out, [(len(A), len(B), h) for A, B, h in bl]) if out else 0
        return need-v, out, v
    cur = family(slack, shift)
    for _ in range(60):
        s2, h2 = slack[:], shift[:]; t = random.randrange(len(pairs))
        s2[t] = max(1, s2[t]+random.choice((-2, -1, 1, 2, 4))); h2[t] = max(0, h2[t]+random.choice((-1, 0, 1, 2)))
        new = family(s2, h2); trials += 1
        if new >= cur:
            slack, shift, cur = s2, h2, new
    tight += cur[0] == 0 and cur[2] > 0
    worst = max(worst, cur[0])
    if cur[0]+mut > 0:
        bad += 1
        if bad < 4:
            print("SAVING", n, q, m1, c, bl, cur)
print("saving: families", trials, "largest excess", worst, "attained with v>0", tight)
print("PASS" if not bad else "FAIL")
sys.exit(bool(bad))
