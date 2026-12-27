// Search for counterexamples to the corollary for n <= 39 of Section 4 (clipping two):
// legal families of rows through a pair, through a progression of three or more sites, or
// through three or more sites of any shape, with or without ordinary intervals.
// mode 0: pair,  sum min(2,delta_xy) <= V-1       mode 1: progression A, <= V-|A|
// mode 2: lambda >= 3 sites, sum min(2,delta) <= max(2,V-lambda)
// mode 3: pair with ordinary support of extension v, <= V-2-v
// Usage: local39_search n mode seconds seed [gap [lower]] ; gap 0 means any gap,
// lower is subtracted from the bound.
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std; typedef uint64_t u;
static mt19937_64 rng; static int R(int k) { return rng() % k; } static double U() { return (rng() >> 11) / 9007199254740992.0; }
static bool isap(u x) { if (!x) return false; u r = x & (x - 1); if (!r) return true; int g = __builtin_ctzll(r) - __builtin_ctzll(x); return (x & (x << g)) == r; }
static int n;
static int keep(u r, u A) {  // size of the largest progression of r containing A (A empty: any)
  int best = 0; for (int i = 0; i < n; i++) if (r >> i & 1) { if (!best) best = 1; for (int j = i + 1; j < n; j++) if (r >> j & 1) { int d = j - i; if (i >= d && r >> (i - d) & 1) continue; u m = 0; int c = 0; for (int v = i; v < n && r >> v & 1; v += d) m |= 1ULL << v, c++; if (c > best && !(A & ~m)) best = c; } }
  return best; }
int main(int c, char** v) {
  n = atoi(v[1]); int mode = atoi(v[2]); double secs = atof(v[3]); rng.seed(atoi(v[4])); int gap = c > 5 ? atoi(v[5]) : 0, low = c > 6 ? atoi(v[6]) : 0;
  auto t0 = chrono::steady_clock::now(); int worst = -99, ties = 0, big = 0; vector<u> W; u WA = 0; long evals = 0;
  while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
    u A = 0; int g;
    if (mode == 2) { int l = 3 + R(2); while (__builtin_popcountll(A) < l) A |= 1ULL << R(n); }
    else { g = gap ? gap : 1 + R(n - 1); int k = mode == 1 ? 2 + R(2) : 1; if (k * g > n - 1) continue; int x = R(n - k * g); for (int i = 0; i <= k; i++) A |= 1ULL << (x + i * g); }
    int lo = __builtin_ctzll(A), hi = 63 - __builtin_clzll(A);
    struct Fam { vector<u> C, P; };
    auto val = [&](const Fam& F) -> int { u all = A; int s = 0; for (u r : F.C) all |= r, s += min(2, __builtin_popcountll(r) - keep(r, mode == 2 ? 0 : A)); u un = 0; for (u r : F.P) un |= r; all |= un; int V = __builtin_popcountll(all);
      if (F.C.empty()) return -50; evals++;
      if (mode == 0) return s - (V - 1); if (mode == 1) return s - (V - __builtin_popcountll(A)); if (mode == 2) return s - max(2, V - __builtin_popcountll(A));
      if (F.P.empty()) return -50; return s - (V - 2 - (__builtin_popcountll(un) - (hi - lo + 1))); };
    Fam F; double cur = -50; const int steps = 6000;
    for (int k = 0; k < steps; k++) { Fam G = F; double z = U();
      if (z < .15 && G.C.size()) { G.C.erase(G.C.begin() + R(G.C.size())); }
      else if (z < .55 && G.C.size()) { u& r = G.C[R(G.C.size())]; int m = 1 + R(2); while (m--) { u b = 1ULL << R(n); if (!(b & A)) r ^= b; } }
      else if (mode == 3 && z < .7) { if (G.P.size() && U() < .4) G.P.erase(G.P.begin() + R(G.P.size())); else { int a = R(lo + 1), b = hi + R(n - hi); G.P.push_back(((2ULL << b) - 1) & ~((1ULL << a) - 1)); } }
      else { u r = A; int parts = 1 + R(3); while (parts--) { int d = U() < .7 && mode != 2 ? 0 : 1 + R(n / 2); if (!d) { do d = 1 + R(g); while (g % d); } int a = lo + d * (R(3) - 1) * R(3), l = 1 + R(9); for (int i = 0; i < l; i++) if (a + i * d >= 0 && a + i * d < n) r |= 1ULL << (a + i * d); if (U() < .5) for (int w = lo; w <= hi; w += d) r |= 1ULL << w; } G.C.push_back(r); }
      bool ok = true; vector<u> all = G.C; all.insert(all.end(), G.P.begin(), G.P.end()); for (size_t i = 0; i < all.size() && ok; i++) { if (i < G.C.size() && isap(all[i])) ok = false; for (size_t j = 0; j < i && ok; j++) ok = i >= G.C.size() && all[i] == all[j] ? false : all[i] != all[j] && isap(all[i] & all[j]); }
      if (!ok) continue; int nv = val(G); double e = nv + .02 * G.C.size(); if (e >= cur || U() < exp((e - cur) / (1.2 * pow(.05, (double)k / steps)))) { F = G; cur = e; if (nv + low > 0 || nv > worst || (nv == worst && (int)F.C.size() > big)) { worst = nv; big = F.C.size(); W = F.C; WA = A; } ties += nv == 0; } } }
  printf("n=%d mode=%d gap=%d worst=%d rows=%d attained=%d families=%ld\n", n, mode, gap, worst + low, big, ties, evals);
  if (worst + low > 0 || low) { printf(" fixed"); for (int i = 0; i < n; i++) if (WA >> i & 1) printf(" %d", i); puts(""); for (u r : W) { printf("  "); for (int i = 0; i < n; i++) if (r >> i & 1) printf(" %d", i); puts(""); } }
  puts(worst + low > 0 ? "FAIL" : "PASS"); return worst + low > 0;
}
