"""Finite facts of Section 2, the first-contact bounds of Section 5.1 and the
inversions of interval counts, from the text; compared with the author's code.
Usage: python3 -B -S basics_compare.py CHECK_DIR
"""
import random, sys
from fractions import Fraction
from itertools import combinations
from math import gcd, comb
sys.path.insert(0, sys.argv[1])
from common import grids, blocks
from large import profiles
from four import contacts
random.seed(3)
done = {}


def ok(tag, value):
    assert value, tag
    done[tag] = done.get(tag, 0)+1


def isap(s):
    return len({b-a for a, b in zip(s, s[1:])}) <= 1


for L in range(1, 41):                         # S(L,k): attained by a middle site
    for k in range(1, L+1):
        true = max(sum(1 for i in range(c+1) for j in range(c, L) if j-i+1 >= k) for c in range(L))
        ok("S(L,k)", true == sum(min(j, L+1-j) for j in range(k, L+1)) == profiles.stock(L, k))
tau = lambda z: (max(z, 0)+1)*max(z, 0)//2
for A in range(0, 13):
    for D in range(0, 13):
        for k in range(-3, 30):
            ok("R(A,D;k)", sum(1+i+j >= k for i in range(A) for j in range(D)) == A*D-tau(k-1)+tau(k-1-A)+tau(k-1-D)-tau(k-1-A-D))
for j in range(0, 22):
    ok("D_3(j)", sum(not isap(t) for t in combinations(range(j), 3)) == comb(j, 3)-(j-1)**2//4 if j else True)
T = [sum(gcd(i, j) == 1 for j in range(1, v+1) for i in range(1, j+1)) for v in range(50)]
neg = []
for a in range(50):
    for b in range(50-a):
        e = T[a]+T[b]+sum(gcd(i, j) == 1 for i in range(1, a+1) for j in range(1, b+1))-a-b-a*b
        ok("E(a,b)", e >= -1)
        if e < 0:
            neg.append((a, b))
ok("E=-1 exactly at", neg == [(2, 2), (4, 4), (6, 6)])
ok("prime sum", sum(Fraction(1, p*p) for p in range(2, 121) if all(p % q for q in range(2, p)))+Fraction(1, 120) < Fraction(46, 100))

for N in range(21, 100):                       # E(v): the v largest corrections at one site
    for q in (1, 2, 3):
        H = lambda g: max([0]+[grids.base(N, g, q, D) for D in grids.ideals(g)])
        gaps = [H(g) for g in range(1, N)]+[H(g) for g in range(1, (N-1)//2+1)]
        E = [0]
        for v in sorted(gaps, reverse=True):
            E.append(E[-1]+v)
        if N in profiles.BOARDS:
            ok("E(v) of the author", all(x <= y for x, y in zip(profiles.extras(N, q), E)))
        for _ in range(12):                    # real positions never exceed the first bound
            x = random.randrange(N); i = random.randint(0, 5); t = random.randint(1, N-1-i)
            sites = random.sample([y for y in range(N) if y != x], i+t)[i:]
            random.shuffle(sites)
            real = sum(N-i-j-2+H(abs(x-y)) for j, y in enumerate(sites))
            ok("V_i(t)", real <= t*(N-i-2)-t*(t-1)//2+E[t])
for n in (80, 97, 150, 299):                   # the program's form of the basic block bound
    for q in (1, 2):
        x = profiles.extras(profiles.ambient(n), q)
        for a in range(1, 12):
            for b in range(1, 12):
                for e in range(0, 5):
                    text = a*b*(n-e-2)-a*comb(b, 2)-b*comb(a, 2)+min(a*x[b], b*x[a])
                    ok("basic block", text == profiles.first(n, 5, q, e, a, b) and
                       text-min(a*x[b], b*x[a]) == sum(n-e-i-j-2 for i in range(a) for j in range(b)))
for p in range(0, 1500):                       # least total extension that admits p intervals
    t = 0
    while p > (t+1)**2//4:
        t += 1
    ok("H(p)", contacts.saving(2, p, 1) == t)
    for J in (1, 2, 5, 17):
        v = 0
        while 4*(p-J+1) > (v+2)**2:
            v += 1
        ok("c_J(p)", contacts.saving(1, p, J) == v)
for J in (1, 2, 3):                            # concentrating the extension is worst: brute force
    for total in range(0, 13):
        def best(j, v):
            return (v+2)**2//4 if j == 1 else max((z+2)**2//4+best(j-1, v-z) for z in range(v+1))
        ok("concentration", best(J, total) <= J-1+(total+2)**2//4)
print(", ".join(f"{k}: {v}" for k, v in done.items()))
print("PASS")
