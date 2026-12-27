// Search for counterexamples to the bounds of Sections 8.1-8.4.
// Simulated annealing over legal families of rows core+label (deletion
// distance one), together with a few small omitters.  The numbers p and g of
// ordinary and nonunit rows are those of an actual legal family: all genuine
// rows through one site that are compatible with every chosen row.
// Usage: labels_search n m K seconds seed mode [lower]
//   mode 0..14: alpha cap low common twice joint total owners site,
//     and on one residue line: extcount intcount mixed extexc intexc intlab
//   lower: subtract this number from every bound (a mutation; 1 must fail).
#include "labels_text.hpp"
#include <chrono>
#include <cstdint>
#include <cstring>
#include <random>
#include <string>
#include <unordered_map>
using namespace std; using namespace sec8;
typedef unsigned __int128 u;
static int n, m, K, D, lower_by; static mt19937_64 rng;
static double U01() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }
static int R(int k) { return rng() % k; }
static int pc(u x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
static int lo(u x) { return (uint64_t)x ? __builtin_ctzll((uint64_t)x) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); }
static bool isap(u x) { if (!x) return false; u r = x & (x - 1); if (!r) return true; int g = lo(r) - lo(x); return (x & (x << g)) == r; }
static u bit(int i) { return (u)1 << i; }
static u ap(int a, int d, int len) { u x = 0; for (int i = 0; i < len; i++) x |= bit(a + i * d); return x; }
struct Row { u row, core; int d, a, len, x; };   // len=0: an extra small omitter
struct Gen { u row; bool unit; };
static vector<Gen> gens; static int W; static vector<vector<uint64_t>> at; static vector<uint64_t> unitw;
struct H { size_t operator()(const pair<uint64_t, uint64_t>& p) const { return p.first * 0x9E3779B97F4A7C15ULL ^ (p.second + 0x7F4A7C15) * 0xD6E8FEB86659FD93ULL; } };
static unordered_map<pair<uint64_t, uint64_t>, vector<uint64_t>, H> cache;
static const vector<uint64_t>& comp(u r) {
  auto key = make_pair((uint64_t)r, (uint64_t)(r >> 64)); auto it = cache.find(key); if (it != cache.end()) return it->second;
  if (cache.size() > 200000) cache.clear();
  vector<uint64_t> v(W); for (size_t i = 0; i < gens.size(); i++) if (isap(gens[i].row & r)) v[i / 64] |= 1ULL << (i % 64);
  return cache[key] = v;
}
struct Tab { vector<ll> a0, a1; }; static unordered_map<ll, Tab> tabs;
struct Pt { vector<Prof> f; ll e0, e6, e10; }; static unordered_map<ll, Pt> profs;
static Tab& tab(int p, int g) { ll key = (ll)p << 32 | g; auto it = tabs.find(key); if (it != tabs.end()) return it->second; if (tabs.size() > 60000) tabs.clear();
  Tab t; t.a0.resize(D + 1); t.a1.resize(D + 1); for (int d = 1; d <= D; d++) { t.a1[d] = A1(n, m, p, K, d, g); t.a0[d] = d % 2 ? t.a1[d] : min(t.a1[d], mid(n, m, p, K, d)); } return tabs[key] = t; }
static Pt& prf(int p, int s) { ll key = (ll)p << 32 | s; auto it = profs.find(key); if (it != profs.end()) return it->second;
  Pt t; t.f.resize(D + 1); for (int d = 1; d <= D; d++) t.f[d] = prof(n, m, p, s, K, d); t.e0 = Ex(n, m, p, s, K, 0); t.e6 = Ex(n, m, p, s, K, 6); t.e10 = Ex(n, m, p, s, K, 10); return profs[key] = t; }
static const char* NAME[] = {"alpha", "cap", "low", "common", "twice", "joint", "total", "owners", "site", "extcount", "intcount", "mixed", "extexc", "intexc", "intlab"};
struct Rec { ll worst = -1000000, size = 0, ties = 0; int d = 0, p = 0, g = 0, s = 0; vector<Row> F; }; static Rec rec[15]; static ll evals = 0, forcedbind = 0;

static bool touching(const vector<const Row*>& v, const Row* skip) { for (size_t i = 0; i < v.size(); i++) if (v[i] != skip) for (size_t j = 0; j < i; j++) if (v[j] != skip && pc(v[i]->core & v[j]->core) == 1) return true; return false; }
static double eval(const vector<Row>& F, int mode, int dfix) {
  evals++; static vector<uint64_t> w; w.assign(W, ~0ULL);
  for (auto& r : F) { auto& c = comp(r.row); for (int i = 0; i < W; i++) w[i] &= c[i]; }
  int P = 0, G = 0; for (int c = 0; c < n; c++) { int a = 0, b = 0; for (int i = 0; i < W; i++) { uint64_t z = w[i] & at[c][i]; a += __builtin_popcountll(z & unitw[i]); b += __builtin_popcountll(z & ~unitw[i]); } if (a > P || (a == P && b > G)) P = a, G = b; }
  static vector<vector<vector<const Row*>>> by; by.assign(D + 1, vector<vector<const Row*>>(n)); vector<int> M(D + 1), al(D + 1), a(D + 1), b(D + 1); int J = 0; vector<u> inter(D + 1, ~(u)0), lab(D + 1), tch(D + 1), labels(1);
  u all = 0; for (auto& r : F) if (r.len) { J++; M[r.d]++; by[r.d][r.x].push_back(&r); inter[r.d] &= r.row; lab[r.d] |= bit(r.x); all |= bit(r.x); }
  int s = 1; for (int x = 0; x < n; x++) if (all >> x & 1) { int t = n; for (auto& r : F) if (!(r.row >> x & 1)) t = min(t, pc(r.row)); s = max(s, t); }
  for (int d = 1; d <= D; d++) for (int x = 0; x < n; x++) if (by[d][x].size() > 1 && touching(by[d][x], 0)) { if (2 * d > D) { puts("transfer out of range: FAIL"); exit(1); } tch[d] |= bit(x); }
  Tab& t = tab(P, G); Pt& q = prf(P, s); double obj = -1e9; ll beta = 0;
  auto note = [&](int c, ll v, ll size, int d) { if (!size) return; v += lower_by; Rec& r = rec[c]; if (v == 0 && size > 0 && size < n) r.ties++;  // attained, not by a trivial value
    if (v > r.worst || (v == r.worst && size > r.size && size < n)) { r.worst = v; r.size = size; r.d = d; r.p = P; r.g = G; r.s = s; r.F = F; } if (c == mode && (!dfix || d == dfix || !d)) obj = max(obj, (double)v); };
  for (int d = 1; d <= D; d++) { a[d] = pc(lab[d]); b[d] = 0; if (2 * d <= D) b[d] = pc(tch[d] & ~lab[2 * d]); }
  for (int d = 1; d <= D; d++) {
    u S0 = lab[d] | (d % 2 ? 0 : tch[d / 2]); al[d] = pc(S0); ll be = M[d] - a[d] - b[d]; beta += be; Prof& f = q.f[d];
    if (al[d]) { ll v = al[d] - t.a0[d];
      if (v + lower_by > 0 && d % 2 == 0) {  // one row may be set aside at each even pitch
        vector<u> L1{lab[d]}, L2{tch[d / 2]};
        for (int x = 0; x < n; x++) if (by[d][x].size() == 1) L1.push_back(lab[d] & ~bit(x));
        if (d % 4 == 0) for (int x = 0; x < n; x++) for (auto r : by[d / 2][x]) if (tch[d / 2] >> x & 1 && !touching(by[d / 2][x], r)) L2.push_back(tch[d / 2] & ~bit(x));
        for (u x : L1) for (u y : L2) v = min(v, pc(x | y) - t.a0[d]);
      }
      note(0, v, al[d], d); }
    if (!M[d]) continue;
    note(1, be - f.cap, be, d); note(4, M[d] - 2 * a[d] - f.Cs, M[d], d);
    if (!inter[d]) note(2, be - f.low, be, d); else note(3, be - (f.U + min(f.C, f.q + (d - 1) * f.r) - 1), be, d);
    if (inter[d]) {  // all rows of the pitch share a site x: bounds used in 8.3 and 8.4
      ll cap = 1 << 30; for (int x = 0; x < n; x++) if (inter[d] >> x & 1) { bool on = 2 * d > D || !M[2 * d] || (inter[2 * d] >> x & 1); ll mu = by[d][x].size(); cap = min(cap, (on ? f.u0 : f.U) + max(0LL, mu - 1)); }
      note(8, be - cap, be, d); }
    for (int i = 0; i < d; i++) {  // rows whose core lies on the residue line i
      ll Ti = (n - 1 - i) / d + 1, ri = (Ti - 1) / (K - 1), M2[2] = {0, 0}, a2[2] = {0, 0}, b2[2] = {0, 0};
      for (int x = 0; x < n; x++) if (by[d][x].size()) { int in = x % d == i; vector<const Row*> v; for (auto r : by[d][x]) if (r->a % d == i) v.push_back(r);
        if (v.empty()) continue; M2[in] += v.size(); a2[in]++; if (touching(v, 0) && 2 * d <= D && !(lab[2 * d] >> x & 1)) b2[in]++; }
      if (a2[0]) { note(9, M2[0] - 2 * (a2[0] - 1) - Ti / (K - 1), M2[0], d); note(12, M2[0] - a2[0] - b2[0] - f.E, M2[0] - a2[0] - b2[0], d); }
      if (a2[1]) { note(10, M2[1] - 2 * a2[1] - ri, M2[1], d); note(13, M2[1] - a2[1] - b2[1] - min(f.Ia, f.I1), M2[1] - a2[1] - b2[1], d); if (f.rho >= 2) note(14, a2[1] - f.b0, a2[1], d); }
      if (a2[0] && a2[1]) note(11, M2[0] + M2[1] - 2 * (a2[0] + a2[1]) - ri, M2[0] + M2[1], d); }
    for (int x = 0; x < n; x++) if (by[d][x].size()) { ll mu = by[d][x].size(), z = mu - f.C; z = max(z, mu + (2 * d <= D ? (ll)by[2 * d][x].size() : 0) - 2 * s);
        map<int, int> src; for (auto r : by[d][x]) src[r->a % d]++; int ov = 0; for (auto& e : src) { z = max(z, e.second - f.q); ov += e.second > f.r; } z = max(z, (ll)ov - 1); note(7, z, mu, d); }
  }
  if (J) { note(5, beta - min(q.e6, q.e10), beta, 0); ll s0 = D / 2 + q.e0, s1 = D / 2 + q.e6; for (int d = 1; d <= D; d++) s0 += t.a0[d], s1 += t.a1[d]; note(6, J - min(s0, s1), J, 0); }
  return obj + 0.03 * J + 0.0004 * P + 0.0002 * G;
}
int main(int argc, char** argv) {
  n = atoi(argv[1]); m = atoi(argv[2]); K = atoi(argv[3]); double secs = atof(argv[4]); rng.seed(atoi(argv[5])); int mode = atoi(argv[6]); lower_by = argc > 7 ? atoi(argv[7]) : 0; D = (n - 1) / (K - 1); if (n > 126) return 2;
  for (int d = 1; (m - 1) * d <= n - 1; d++) for (int a = 0; a < n; a++) for (int l = m; a + (l - 1) * d < n; l++) gens.push_back({ap(a, d, l), d == 1});
  W = gens.size() / 64 + 1; at.assign(n, vector<uint64_t>(W)); unitw.assign(W, 0); for (size_t i = 0; i < gens.size(); i++) { if (gens[i].unit) unitw[i / 64] |= 1ULL << (i % 64); for (int c = 0; c < n; c++) if (gens[i].row >> c & 1) at[c][i / 64] |= 1ULL << (i % 64); }
  auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  int restarts = 0; bool small = mode == 7;
  while (el() < secs) {
    restarts++; int df = mode == 5 || mode == 6 ? 0 : 1 + R(D); if (df && U01() < .5) df = 1 + R(min(D, 8));
    auto fresh = [&](const vector<Row>& F) -> Row { while (true) { Row o; 
        if (U01() < (small ? .15 : .03)) { o.len = 0; o.d = 0; int k = 1 + R(m); o.row = 0; if (U01() < .5) { int d = 1 + R(max(1, (n - 1) / max(1, k - 1))); if (k == 1) d = 1; if ((k - 1) * d > n - 1) continue; o.row = ap(R(n - (k - 1) * d), d, k); } else while (pc(o.row) < k) o.row |= bit(R(n)); o.core = 0; o.x = 0; o.a = 0; return o; }
        if (F.size() && U01() < .5) { o = F[R(F.size())]; if (!o.len) continue; } else { double z = U01(); o.d = df && z < .75 ? df : df && z < .85 && 2 * df <= D ? 2 * df : df && z < .9 && df % 2 == 0 ? df / 2 : 1 + R(D); o.x = R(n); }
        int L = (n - 1) / o.d + 1; if (L < K) continue; int mx = U01() < .75 ? K : min(L, K + 4); o.len = K + R(mx - K + 1); o.a = R(n - (o.len - 1) * o.d); if (U01() < .4) o.x = R(n);
        o.core = ap(o.a, o.d, o.len); if (o.core >> o.x & 1 || o.x == o.a - o.d || o.x == o.a + o.len * o.d) continue; o.row = o.core | bit(o.x); return o; } };
    vector<Row> F; double cur = eval(F, mode, df); if (cur < -1e8) cur = -100; const int steps = 2500;
    for (int k = 0; k < steps; k++) {
      double T = 1.2 * pow(0.05, (double)k / steps); vector<Row> G = F;
      if (F.size() && U01() < .2) { G[R(G.size())] = G.back(); G.pop_back(); }
      else { Row o = fresh(F); bool dup = false; vector<Row> Q; for (auto& r : F) { if (r.row == o.row) dup = true; else if (isap(r.row & o.row)) Q.push_back(r); } if (dup || (F.size() - Q.size() > 2 && U01() < .9)) continue; Q.push_back(o); G.swap(Q); }
      double v = eval(G, mode, df); if (v < -1e8) v = -100; if (v >= cur || U01() < exp((v - cur) / T)) { F.swap(G); cur = v; }
    }
  }
  bool ok = true; printf("n=%d m=%d K=%d mode=%s lower=%d families=%lld restarts=%d\n", n, m, K, NAME[mode], lower_by, evals, restarts);
  for (int c = 0; c < 15; c++) { Rec& r = rec[c]; if (r.worst > 0) ok = false; printf("  %-8s worst=%lld size=%lld d=%d p=%d g=%d s=%d ties=%lld\n", NAME[c], r.worst, r.size, r.d, r.p, r.g, r.s, r.ties); if (r.worst > 0) for (auto& o : r.F) { if (o.len) printf("     core %d+%d*[0..%d] label %d\n", o.a, o.d, o.len - 1, o.x); else { printf("     omitter"); for (int i = 0; i < n; i++) if (o.row >> i & 1) printf(" %d", i); puts(""); } } }
  puts(ok ? "PASS" : "FAIL"); return !ok;
}
