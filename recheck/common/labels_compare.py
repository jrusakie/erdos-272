"""Compare the bounds of Section 8 recomputed from the text (labels_text.hpp)
with the author's functions, value by value, on random and extreme arguments.

Usage: python3 -B -S labels_compare.py CHECK_DIR VALUES_BINARY SECONDS [SEED] [NMIN NMAX]
CHECK_DIR is the 'check' directory of the article's supplement.
"""
import random, subprocess, sys, time
from collections import Counter
sys.path.insert(0, sys.argv[1])
from four import labels as L
binary, seconds = sys.argv[2], float(sys.argv[3])
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
lo, hi = map(int, sys.argv[5:7]) if len(sys.argv) > 6 else (21, 299)
proc = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
start, calls, values, bad, binding = time.time(), 0, 0, 0, Counter()
while time.time()-start < seconds:
    n = random.randint(lo, hi)
    m = random.choice((4, 5, 6, 7, 8, random.randint(4, max(4, n//4))))
    K = random.choice((max(4, m-1), m, m+1, m+2, random.randint(max(4, m-1), max(m, n//3))))
    if K > n-1:
        continue
    k, D = K+1, (n-1)//(K-1)
    top, non = L.stock(n, m), L.nonunit(n, m)
    p = random.choice((0, 1, top, top-random.randint(0, min(top, 5)), random.randint(0, top),
                       top-random.randint(0, top//3), top-random.randint(0, top//12)))
    s = random.choice((n, m, m+1, k, random.randint(1, n)))
    g = random.choice((0, non, non-min(non, random.randint(0, n)), random.randint(0, non)))
    print(n, m, p, s, K, g, file=proc.stdin, flush=True)
    got = list(map(int, proc.stdout.readline().split()))
    want = []
    for d in range(1, D+1):
        cap, low, common, mid, C, r, q = L.profile(n, m, p, s, K, d)
        # The program keeps min(C, q+(d-1)r); the text keeps C.  Normalize ours below.
        cover, mod = L.cover(n, m, p, K, d), L.modular(n, m, p, K, d, g)
        want += [L.distinct(n, m, p, k, g, d), min(cover, mod), cap, low, common, C, r, q]
        i = 8*(d-1)
        got[i+5] = min(got[i+5], got[i+7]+(d-1)*got[i+6])
        binding["cut"] += L.broad(n, m, p, d) < n
        binding["forced residue"] += mod < cover
        binding["midpoint"] += L.midpoint(n, m, p, K, d) < cover
        binding["ordinary packing"] += r < (n+d-1)//d//(K-1)
    want += [L.excess(n, m, p, s, k, b) for b in (0, 6, 10)]
    binding["omitter"] += L.excess(n, m, p, s, k, 6) < L.excess(n, m, p, n, k, 6)
    binding["joint excess"] += want[-2] < want[-3]
    # Proposition, levels zero and one.
    for level in (0, 1):
        total = D//2 + sum(got[8*d+level] for d in range(D)) + got[8*D+level]
        got.append(total)
        want.append(L.upper(n, m, p, s, k, g, level))
    calls += 1
    values += len(want)
    if got != want:
        bad += 1
        if bad <= 10:
            print("DIFFERENT", (n, m, p, s, K, g), [(i//8+1, i % 8, a, b) for i, (a, b) in enumerate(zip(got, want)) if a != b][:8], len(got), len(want), flush=True)
proc.stdin.close()
print("argument tuples", calls, "values", values, "different tuples", bad)
print("pitches (or tuples) where a refinement is active:", dict(binding))
print("PASS" if calls and not bad else "FAIL")
sys.exit(not calls or bool(bad))
