// Exhaustive and random test of the lemma "Two charges" (Section 5) row by row.
// For a crooked row R of size t and disjoint sets of marks A,B in R (the traces of the
// two lists) it looks for additional charges u(x,y) on the cross pairs with
//   sum full + (L-1) sum u >= L min(q,delta(R)),   u <= min(q,delta0),
//   (unmarked sites) - u >= T = (t-2-max(q,L-1))_+  whenever u>0,
// and, when marks lie strictly between x and y, either all of them are private with
// the pair or u is at most the number of private unmarked sites.  Private means that
// the hull of the triple is not inside R.
// Usage: twocharges t W L [mutation] : all rows of size t in [0,W) containing 0
//        twocharges t 0 L mutation seconds seed : random near-progressions
// mutation 1 raises T by one; it must produce failures.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>
using namespace std; typedef unsigned __int128 u128; typedef uint32_t u32;
static int L, mut; static long long tests = 0, hard = 0, rows = 0, fails = 0, unitcase = 0;
static void check(const vector<int>& r) {
  int t = r.size(); vector<u32> ap;  // progressions in R as index masks (maximal for their first pair)
  auto idx = [&](int v) { int lo = 0, hi = t; while (lo < hi) { int c = (lo + hi) / 2; (r[c] < v ? lo = c + 1 : hi = c); } return lo < t && r[lo] == v ? lo : -1; };
  for (int i = 0; i < t; i++) for (int j = i + 1; j < t; j++) { int d = r[j] - r[i]; if (idx(r[i] - d) >= 0) continue; u32 m = 1u << i; for (int v = r[i], k; (k = idx(v)) >= 0; v += d) m |= 1u << k; ap.push_back(m); }
  int best = 0; for (u32 m : ap) best = max(best, __builtin_popcount(m)); int del = t - best; if (!del) return; rows++;
  vector<vector<vector<u32>>> through(t, vector<vector<u32>>(t)); vector<vector<int>> dxy(t, vector<int>(t));
  // a pair is contained in progressions of finer pitch too: all are extended to maximal ones above
  for (int i = 0; i < t; i++) for (int j = i + 1; j < t; j++) { int b = 0; for (u32 m : ap) if (m >> i & 1 && m >> j & 1) { through[i][j].push_back(m); b = max(b, __builtin_popcount(m)); } dxy[i][j] = t - b; }
  auto priv = [&](int a, int b, int c) { int g = gcd(r[b] - r[a], r[c] - r[a]); int lo = min(r[a], min(r[b], r[c])), hi = max(r[a], max(r[b], r[c])); for (int v = lo; v <= hi; v += g) if (idx(v) < 0) return true; return false; };
  vector<vector<u32>> pv(t, vector<u32>(t)); for (int i = 0; i < t; i++) for (int j = i + 1; j < t; j++) for (int w = 0; w < t; w++) if (w != i && w != j && priv(i, j, w)) pv[i][j] |= 1u << w;
  for (u32 H = 1; H < (1u << t); H++) { int h = __builtin_popcount(H); if (h < 2 || h > 5) continue;
    for (u32 A = H & (H - 1); A; A = (A - 1) & H) { u32 B = H & ~A; if (!B) continue; if (A < B) continue; int j = __builtin_popcount(A) * __builtin_popcount(B); if (j >= L) continue;
      for (int q = L == 3 ? 1 : 2; q <= 6; q++) { int c = min(q, del), D = 0, sum = 0, units = 0; tests++;
        for (int x = 0; x < t; x++) for (int y = x + 1; y < t; y++) { if (!((A >> x & 1 && B >> y & 1) || (B >> x & 1 && A >> y & 1))) continue;
            D += min(q, dxy[x][y]); int d0 = 99; for (u32 m : through[x][y]) d0 = min(d0, __builtin_popcount(~m & ~H & ((1u << t) - 1)));
            int T = max(0, t - 2 - max(q, L - 1)) + mut, u = max(0, min(min(q, d0), t - h - T));
            u32 mid = H & ((1u << y) - 1) & ~((2u << x) - 1);
            if (mid && (mid & ~pv[x][y])) { u = min(u, __builtin_popcount(pv[x][y] & ~H)); units++; }
            sum += u; }
        if (D < L * c) hard++; if (D + (L - 1) * sum < L * c) { if (fails++ < 5) { printf("FAILS q=%d row", q); for (int v : r) printf(" %d", v); printf(" lists"); for (int i = 0; i < t; i++) if (H >> i & 1) printf(" %c%d", A >> i & 1 ? 'a' : 'b', r[i]); puts(""); } }
      } } }
}
int main(int ac, char** av) {
  int t = atoi(av[1]), W = atoi(av[2]); L = atoi(av[3]); mut = ac > 4 ? atoi(av[4]) : 0;
  if (W) { vector<int> r{0}; auto go = [&](auto&& self, int next) -> void { if ((int)r.size() == t) { int g = 0; for (int v : r) g = gcd(g, v); if (g == 1) check(r); return; } for (int v = next; v < W; v++) { r.push_back(v); self(self, v + 1); r.pop_back(); } }; go(go, 1); }
  else { double secs = atof(av[5]); mt19937 rng(atoi(av[6])); auto t0 = chrono::steady_clock::now(); long k = 0;
    while (++k % 64 || chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
      int l = 1 + rng() % 6, off = 1 + rng() % 3, p = t - off, d2 = 1 + rng() % 4; vector<char> in(400 * 6, 0); int o = 600; for (int i = 0; i < p; i++) in[o + i * l] = 1; int left = off, guard = 0;
      while (left && guard++ < 1000) { int v = rng() % 3 ? o + (int)(rng() % ((p + 6) * l)) - 3 * l : o - 20 * l + (int)(rng() % ((p + 40) * l)); if (d2 == 1) v = v / l * l; if (!in[v]) in[v] = 1, left--; }
      vector<int> r; for (int i = 0; i < 2400; i++) if (in[i]) r.push_back(i); check(r); } }
  printf("t=%d W=%d L=%d T+%d rows=%lld cases=%lld needing additional charge=%lld failures=%lld\n%s\n", t, W, L, mut, rows, tests, hard, fails, fails ? "FAIL" : "PASS"); return fails > 0;
}
