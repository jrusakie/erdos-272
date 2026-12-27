// Position bounds for families whose triples share at least two sites, orders 28 to 299.
//
// Takes every order n, every pair of thresholds r <= s below the cutoff and both cases (one triple; several triples
// through a common pair).  Up to 105 sites it also takes every root h, every pivot c >= h and every number P of
// ordinary rows.  From 106 on it takes every offset w = c - h instead of h and c; ranges of P are bisected.
// Orders are never grouped.  It bounds P + G + Z (ordinary, other genuine, crooked rows) from above with the
// inequalities of the text only: no row is listed and nothing is coloured.  A position is OPEN when the bound still
// reaches the target.  All arithmetic is on integers; roots are rounded by exact comparison.
//
// Written from the text (the sections on one or several triples through a common pair, on contact assignments, and
// the lemmas they cite).  It was written AFTER its author had seen the original checker for the same branch.
//
// Usage: ./positions FIRST LAST [REDUCTION]
// REDUCTION lowers the target, to see that the check can fail.  Exit code 0 PASS, 1 FAIL, 2 wrong arguments.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
static const ll INF = 1000000000000LL;
static int n, N;
static ll reduction = 0;

// ---------- elementary counts ----------
static ll pos(ll x) { return x > 0 ? x : 0; }
static ll tri(ll z) { return z > 0 ? z * (z + 1) / 2 : 0; }
static ll c2(ll x) { return x < 2 ? 0 : x * (x - 1) / 2; }
static ll fl(ll a, ll b) { ll q = a / b; return (a % b && (a < 0) != (b < 0)) ? q - 1 : q; }
static ll ce(ll a, ll b) { return -fl(-a, b); }
static ll csqrt(ll x) { // ceil(sqrt x)
  if (x <= 0) return 0;
  ll r = (ll)__builtin_sqrtl((long double)x);
  while (r * r < x) r++;
  while (r > 0 && (r - 1) * (r - 1) >= x) r--;
  return r;
}
// points 0<=i<A, 0<=j<B with i+j+1>=k
static ll R(ll A, ll B, ll k) {
  if (A <= 0 || B <= 0) return 0;
  return A * B - tri(k - 1) + tri(k - 1 - A) + tri(k - 1 - B) - tri(k - 1 - A - B);
}
static ll B0(ll m) { return 1 + m * (m - 1) / 2 + (m - 1) / 4; }
static int cutoff(int m) {
  return m <= 30 ? 10 : m <= 54 ? 14 : m <= 64 ? 15 : m <= 74 ? 16 : m <= 79 ? 17 : m <= 133 ? 18 : m <= 151 ? 22 : m <= 249 ? 28 : 30;
}
// (T1): saving when f ordinary rows use b slots
static ll Dsave(ll b, ll f) { return b <= 0 ? 0 : pos(csqrt(pos(4 * f - 4 * b + 4)) - 2); }

// ---------- corrections of the first-contact bound at clip two ----------
#include "contacts.h"

// ---------- table of intrinsic triples ----------
static const int TR1[31] = {0,0,0,0,2,4,6,11,14,19,22,31,34,45,50,57,64,79,84,101,108,119,128,149,156,175,186,203,214,241,248};
static const int TR2[31] = {0,0,0,0,4,7,11,14,24,30,44,46,70,72,96,106,128,132,174,174,212,224,258,262,316,322,366,382,432,434,510};
static ll price(const int *T, int last, int k) { ll m = last; for (int a = k; a <= 30; a++) m = min<ll>(m, T[a]); return m; }

#include "labelbound.h"
#include "large.h"
#include "corners.h"

// ---------- ordinary intervals through one pivot: fewest covered non-progression triples ----------
static ll Ftri(ll k) { return k <= 1 ? 0 : (k - 1) * (k - 1) / 2; }
static void tripleCover(int c, vector<ll> &best) { // exact minimum for at least f intervals of length >= 4 spanning c
  int X = c, Y = n - 1 - c, M = R(X + 1, Y + 1, 4);
  vector<vector<ll>> cur(X + 2, vector<ll>(M + 1, INF));
  cur[0][0] = 0;
  vector<ll> pre;
  for (int j = Y; j >= 0; j--) {
    vector<vector<ll>> nx(X + 2, vector<ll>(M + 1, INF));
    pre.assign(M + 1, INF);
    for (int i = 0; i <= X + 1; i++) {
      for (int f = 0; f <= M; f++) pre[f] = min(pre[f], cur[i][f]);
      ll cnt = i == 0 ? 0 : max(0, i - max(0, 3 - j)), cost = i == 0 ? 0 : Ftri(i - 1 + j);
      for (int f = 0; f <= M; f++)
        if (pre[f] < INF) { int g = min<ll>(M, f + cnt); nx[i][g] = min(nx[i][g], pre[f] + cost); }
    }
    cur.swap(nx);
  }
  best.assign(M + 1, INF);
  for (int i = 0; i <= X + 1; i++) {
    ll left = 0;
    for (int v = 1; v < i; v++) left += Ftri(v - 1);
    for (int f = 0; f <= M; f++) if (cur[i][f] < INF) best[f] = min(best[f], cur[i][f] + left);
  }
  for (int f = M - 1; f >= 0; f--) best[f] = min(best[f], best[f + 1]);
}

// ---------- pairs through a root covered by m ordinary intervals; d = smaller endpoint range ----------
static ll coverPairs(ll m, ll w, ll d) {
  if (m <= 0) return 0;
  ll t = max({3LL, w, csqrt(4 * m) + w - 2});
  if (m > d * d) t = max(t, w - 2 + d + ce(m, d));
  ll b = min(d, (t + 2 - w) / 2);
  return c2(t) - b * (t + 2 - w - b) + m;
}

struct Conf { int kind, r, s, j, a; bool ii, five, contain; ll V, U, V1, U1, U5, U15, A, Y, Q, exJ, W, width; };
// kind: 0 one triple r=4 with five slots, 1 one triple r=4 without, 2 one triple r>=5, 3 the same with all shorter
//       rows through the triple, 4 several triples
static ll shortOrd(int r) { ll s = 0; for (int i = 4; i < r; i++) s += min(i - 1, n + 1 - i); return s; }
static ll shortPair(int r) {
  ll best = 0;
  for (int b = 1; b < n; b++) { ll s = 0; for (int d = 2; d <= b; d++) if (b % d == 0) for (int i = 4; i < r; i++) s += pos(min(i - b / d, 2 + N / d - i)); best = max(best, s); }
  return best;
}
static ll shortTriple(int r) {
  ll best = 0;
  for (int d = 1; d <= N / 2; d++) { ll s = 0; for (int i = 4; i < r; i++) for (int b = 1; b <= d; b++) if (d % b == 0) s += pos(i - 2 * b); best = max(best, s); }
  return best;
}

struct Geo { // one position (h,c)
  int h, c, w; ll beta, E, Ek[10];
};
struct Prem { int u, v, j; };
static const vector<Prem> PR[10] = {{},{},{},{},{},
  {{-2,3,1},{-1,4,1},{1,4,1},{1,6,2},{3,4,1}},
  {{-2,3,1},{-1,4,1},{1,6,2}},
  {{-1,4,1},{-2,5,1},{1,6,2},{1,8,1},{1,10,1},{1,12,1}},
  {{-1,4,2},{-2,5,1},{-2,3,1},{1,6,3},{1,8,2},{1,9,1},{1,10,2},{1,12,2}},
  {{-3,4,2},{-2,7,2},{1,6,4},{1,8,2},{1,9,1},{1,10,3},{1,12,3},{1,14,1},{1,18,1}}};

// signed multiples of (u,v) relative to the root with both sites on the board
static ll multiples(int u, int v, int L, int Rr) {
  auto cnt = [&](int l, int rr) { // positive scale
    if (u > 0) return rr / v;
    return min(rr / v, l / -u);
  };
  return cnt(L, Rr) + cnt(Rr, L);
}

// genuine rows of pitch d and residue e spanning c, longer than or equal to lo, those shorter than s through h
static ll lineCount(int d, int e, int h, int c, int lo, int s) {
  int T = (n - 1 - e) / d + 1;
  if (e > c) return 0;
  int ic = (c - e) / d; bool on = (c - e) % d == 0; int ie = on ? ic : ic + 1;
  if (ie >= T) return 0;
  ll big = R(ic + 1, T - ie, max(lo, s) - (ie - ic));
  if (lo >= s || h < e || (h - e) % d) return big;
  int ih = (h - e) / d;
  ll thr = R(ih + 1, T - ie, lo - (ie - ih)), thrS = R(ih + 1, T - ie, s - (ie - ih));
  return big - thrS + thr;
}
static ll nonunit(int h, int c, int lo, int s) { // one phase modulo 12
  ll best = 0;
  static ll cnt[400];
  ll sum[12] = {0};
  for (int d = 2; (lo - 1) * d <= N; d++) {
    int u = std::gcd(d, 12); ll m[12] = {0};
    for (int e = 0; e < d; e++) m[e % u] = max(m[e % u], lineCount(d, e, h, c, lo, s));
    for (int z = 0; z < 12; z++) sum[z] += m[z % u];
  }
  (void)cnt;
  for (int z = 0; z < 12; z++) best = max(best, sum[z]);
  return best;
}

static vector<Conf> confs;
static vector<vector<ll>> cover; // by pivot
static int smax;
static ll D3all;
static map<int, ll> refundMemo;
static ll refund(int m, ll lam);

static bool strong = false; // second round: also use the joint bound on the labels of several pitches
static ll J(int c, int k, ll p) { // rows one deletion from a progression, size >= k>=5; rounding p down is safe
  static vector<ll> memo[2]; static int mn = -1; static vector<Corners> cor; static vector<char> built;
  if (c > N - c) c = N - c;
  const int step = strong ? 1 : 4;
  ll q = p / step; int width = n * n / 4 + n + 2;
  if (mn != n) { for (auto &m : memo) m.assign((size_t)(n / 2 + 1) * 32 * width, -1); cor.assign((n / 2 + 1) * 32 * 6, {}); built.assign(cor.size(), 0); mn = n; }
  ll &x = memo[strong][((size_t)c * 32 + k) * width + q];
  if (x >= 0) return x;
  vector<ll> al; x = labelBound(n, c, 4, k, q * step, smax, &al);
  if (strong) x = min(x, labelBound(n, c, 4, k, q * step, smax, nullptr, 10)); // divisor cutoff 10
  if (strong && q > 0) {
    ll before = 0, all = 0, best = 0; for (ll v : al) all += v; best = all;
    for (int from = 1; from <= 5; from++) { // joint bound from pitch "from" on, single bounds below it
      if (from > (int)al.size()) break;
      int id = (c * 32 + k) * 6 + from; if (!built[id]) { cor[id].build(c, k - 1, from); built[id] = 1; }
      before = 0; for (int d = 1; d < from; d++) before += al[d - 1];
      best = min(best, before + cor[id].bound(q * step));
    }
    x -= all - best;
  }
  return x;
}

struct Zb { ll z, C; };
static Zb bound(const Conf &F, const Geo &g, ll p) {
  int r = F.r, s = F.s, h = g.h, c = g.c, w = g.w;
  ll p0 = pos(p - R(w, n - c, s)), p1 = pos(p - R(h + 1, n - c, 4 - w));
  int ex = F.ii ? 1 : 0;
  ll d = Dsave(s + F.j + F.a + ex, p), d0 = Dsave(s, p0), d1 = Dsave(F.j + F.a + ex, p1);
  ll d5 = Dsave(s + 5, p), d15 = Dsave(5, p1);
  ll d0b = max(d0, Dsave(2, p0) - 1);
  ll Js = s >= 5 ? J(c, s, p) : INF, J5 = J(c, 5, p);
  ll Jr = r >= 5 ? J(c, r, p) : INF;           // all rows at distance one: prices and the bound A
  ll Jc = F.kind == 1 ? J5 + F.exJ : Jr;       // rows paying one unit at their contact pair: only with V', U'
  ll Q = F.Q;
  // ----- rows through the root
  ll C = F.V - d0b;
  C = min(C, fl(F.V1 - d0b + Jc + Q, 2));
  ll cov = coverPairs(p0, w, min(h + 1, n - c)), avail = c2(N) - cov;
  C = min(C, fl(avail + g.beta, 2));
  if (r >= 5) { int k = min(r, 9); C = min(C, Q + fl(avail + g.Ek[k], max(3, k - 3))); }
  { // radial lemma at this position
    ll D = c2(n) - coverPairs(p, 0, min(c + 1, n - c)) - pos(csqrt(4 * p) - 2), E = 0;
    if (w > 0) {
      int Rr = N - h; E = Rr / 4;
      for (int u = 1; 3 * u <= Rr; u++) for (int t = 1; t < u; t++) E += u % t == 0;
      for (int u = 1; 2 * u <= Rr; u++) if (u < w && w < 2 * u && p <= (ll)(w - u) * (n - h - w) + (ll)(2 * u - w) * (h + u + 1)) E += u - 1;
    }
    C = min(C, fl(F.V + D + E, 2));
  }
  // ----- rows missing the root (minus the slack in case ii)
  ll y = F.U - d1;
  ll U2 = F.U1 - d1;               // twice clipped charge of the omitters
  if (F.five) { y = min(y, F.U5 - d15); U2 = min(U2, F.U15 - d15); }
  U2 = min(U2, F.Y);
  if (F.W < INF) U2 = min(U2, F.W - (F.ii ? 0 : lengthSave(p1, s, F.width)));
  y = min(y, fl(U2 + Js, 2));
  // ----- all crooked rows
  ll Z = F.V + F.U - d;
  auto put = [&](ll v) { Z = min(Z, v); };
  if (F.five) put(F.V + F.U5 - d5);
  put(fl(F.V1 + F.U1 - d + Jc + Q, 2));
  put(fl(F.A + Jr + 2 * Q, 2));
  put(fl(F.V1 - d0b + U2 + Jc + Q, 2));
  // ----- intrinsic triples
  const vector<ll> &cv = cover[min(c, N - c)];
  if (p >= (ll)cv.size()) return {-1, 0};
  ll H = D3all - cv[p];
  ll T = price(TR2, 322, r), L = price(TR2, 322, s);
  for (int opt = 0; opt < 2; opt++) {
    ll f = price(TR1, 175, r), e = price(TR1, 175, s), br = 0, bs = 0;
    if (opt == 1) {
      if (r < 6) continue;
      f = min(T, c2(r - 1) - (r - 1) / 2); e = min(L, c2(s - 1) - (s - 1) / 2); br = refund(r, f); bs = refund(s, e);
    }
    y = min(y, fl(H + bs, e)); y = min(y, fl(H + bs + (L - e) * Js, L));
    put(fl(H + br + (f - 2) * Q, f));
    put(fl(H + br + (T - 2) * Q + (T - f) * Jr, T));
    if (e >= f) put(fl(H + br + bs + (f - 2) * Q + (e - f) * C, e));
    if (e >= f && L >= T) put(fl(H + br + bs + (T - 2) * Q + (L - T) * C + (T - f) * Jr + pos(L - e - T + f) * Js, L));
  }
  put(C + y);
  return {Z, C};
}
static ll refund(int m, ll lam) {
  auto it = refundMemo.find(m); if (it != refundMemo.end()) return it->second;
  ll tot = 0;
  for (int t = 2; t < n; t++) {
    // excess by core length, then the best admissible length for every pitch
    vector<ll> exc(n + 1, 0);
    for (int k = max(m - 1, t + 2); k + t - 1 < n; k++) {
      ll A = min(lam, c2(k) - k / 2), U = c2(k);
      for (int q = 2; q < k; q++) { bool pr = true; for (int z = 2; z * z <= q; z++) if (q % z == 0) pr = false; if (pr) U -= c2((k + q - 1) / q); }
      if (U >= A) continue;
      ll good = 0;
      for (int i = t; i < t + k && good < A; i++) for (int j = i + 1; j < t + k; j++) if (std::gcd(i, j) < t) good++;
      exc[k] = pos(A - good);
    }
    for (int d = 1; d < n; d++) { ll mx = 0; for (int k = max(m - 1, t + 2); (ll)(k + t - 1) * d < n; k++) mx = max(mx, exc[k]); tot += 4 * t * mx; }
  }
  return refundMemo[m] = tot;
}

static void makeConfs() {
  confs.clear(); smax = cutoff(n) - 1;
  ll maxcorr = extra(1);
  auto Vi = [&](int i, int t) { return (ll)t * (n - i - 2) - c2(t); };
  auto half = [&](int i, int t, int m0) { // first-contact bound at clip two and least size m0
    if (t <= 0 || n - i < m0) return 0LL;
    ll v = min(t, n - i - 1);
    return min(Vi(i, v) + extra(v), fl((ll)N * (n - 2) + extra(N) - (ll)i * (n - 2), m0 - 1));
  };
  for (int r = 4; r <= smax; r++) for (int s = r; s <= smax; s++) for (int kind = 0; kind < 5; kind++) {
    if ((kind < 2 && r != 4) || ((kind == 2 || kind == 3) && r == 4)) continue;
    Conf F; F.kind = kind; F.r = r; F.s = s; F.ii = kind == 4; F.five = kind == 0; F.contain = kind == 3;
    if (kind < 2) F.j = F.a = 3;
    if (kind == 2) { F.j = r - 1 + (r == s); F.a = r - 3; }
    if (kind == 3) F.j = F.a = r - 1;
    if (kind == 4) { F.j = r - 1 + (r == s); F.a = 0; }
    F.V = Vi(0, s); F.U = Vi(1, F.j) + Vi(2, F.a); F.V1 = F.V + extra(s); F.U1 = F.U + extra(F.j) + extra(F.a);
    F.U5 = 5 * (n - 2) - 11; F.U15 = F.U5 + 5 * maxcorr;
    F.A = half(0, s, r) + half(1, F.j, r) + half(2, F.a, r); F.Y = half(1, F.j, s) + half(2, F.a, s);
    F.Q = r > 4 ? (F.contain ? n - 3 : n - 2) : 0; // sets of the form T plus sites, or rows through a common pair
    F.exJ = s == 4 ? 30 + n - 2 : 3 * s + n - 3;
    { ll w1 = 0, w2 = 0, x1 = block(1, F.j, s, &w1), x2 = block(2, F.a, s, &w2); F.W = x1 < 0 || x2 < 0 ? INF : x1 + x2; F.width = max(w1, w2); }
    confs.push_back(F);
  }
}

// Ranges of P excluded at a pivot by the large-count bound: at p the bound A excludes p <= P < tau - A.
static int PARTS = 32;
static void excludeLarge(int c, ll tau, ll gcap, ll site, int quart, vector<char> &out) {
  static const Large L{};
  ll Pm = R(c + 1, n - c, 4); out.assign(Pm + 2, 0);
  auto A = [&](ll p) { ll a = L.bound(c, p, gcap, 0, site, quart, 8); if (a + p >= tau) a = L.bound(c, p, gcap, 0, site, quart, PARTS); return a; };
  ll lo = n + 1, hi = Pm; // least useful p, assuming the useful values form a final segment (only affects what is found)
  if (hi <= lo || A(hi) + hi >= tau) return;
  while (lo < hi) { ll m = (lo + hi) / 2; if (A(m) + m < tau) hi = m; else lo = m + 1; }
  for (ll p = lo; p <= Pm;) { ll a = A(p); if (a + p >= tau) { p++; continue; } ll top = min(Pm, tau - 1 - a); for (ll q = p; q <= top; q++) out[q] = 1; p = top + 1; }
}
#include "offsets.h"
struct Open { int f, h, c, P; ll G, Z, C, slack; };
// Second round: over the positions still open at one pivot, G is at least glow and at most gcap; repeat the
// large-count bound with this information.  key: the positions are treated in separate groups.
template <class K> static void iterateLarge(vector<Open> &L, int parts, int rounds, K key) {
  static const Large B{};
  map<vector<int>, vector<Open>> grp;
  for (auto &o : L) { auto &F = confs[o.f]; vector<int> k{F.ii, F.r >= 5 ? 2 : F.s >= 5 ? 1 : 0, min(o.c, N - o.c)}; for (int x : key(o)) k.push_back(x); grp[k].push_back(o); }
  L.clear();
  for (auto &gr : grp) {
    auto &v = gr.second; ll tau = (gr.first[0] ? B0(n) + 1 - N : B0(n)) - reduction;
    for (int it = 0; it < rounds && !v.empty(); it++) {
      ll glow = INF, gcap = 0, site = 0; int plo = 1 << 30, phi = 0;
      for (auto &o : v) { glow = min(glow, tau - o.P - o.Z); gcap = max(gcap, o.G); site = max(site, confs[o.f].V); plo = min(plo, o.P); phi = max(phi, o.P); }
      auto ok = [&](ll p) { ll a = BIG; for (int m : {8, parts}) { a = B.bound(gr.first[2], p, gcap, glow, site, gr.first[1], m); if (a + p < tau) break; } return a; };
      vector<char> out(phi + 2, 0);
      if (ok(phi) + phi >= tau) break;
      ll lo = plo, hi = phi; while (lo < hi) { ll m = (lo + hi) / 2; if (ok(m) + m < tau) hi = m; else lo = m + 1; }
      for (ll p = lo; p <= phi;) { ll a = ok(p); if (a + p >= tau) { p++; continue; } ll top = min<ll>(phi, tau - 1 - a); for (ll q = p; q <= top; q++) out[q] = 1; p = top + 1; }
      size_t was = v.size(); v.erase(remove_if(v.begin(), v.end(), [&](const Open &o) { return out[o.P]; }), v.end());
      if (v.size() == was) break;
    }
    L.insert(L.end(), v.begin(), v.end());
  }
}
int main(int argc, char **argv) {
  if (argc < 3 || atoi(argv[1]) < 28 || atoi(argv[2]) > 299 || atoi(argv[1]) > atoi(argv[2])) { printf("usage: positions FIRST LAST [REDUCTION]\n"); return 2; }
  int lo = atoi(argv[1]), hi = atoi(argv[2]); if (argc > 3) reduction = atoll(argv[3]);
  auto setGeo = [](Geo &g, int h, int c) {
    g.h = h; g.c = c; g.w = c - h; int L = h, Rr = N - h;
    g.beta = L / 4 + Rr / 4 + 2 * (min(L, Rr) / 2);
    for (int k = 5; k <= 9; k++) { g.Ek[k] = 0; for (auto &t : PR[k]) g.Ek[k] += t.j * multiples(t.u, t.v, L, Rr); }
  };
  bool verbose = getenv("SHOW") != nullptr;
  ll totalOpen = 0;
  for (n = lo; n <= hi; n++) {
    clock_t t0 = clock();
    N = n - 1; prepareContacts(); makeConfs(); refundMemo.clear();
    D3all = (ll)n * (n - 1) * (n - 2) / 6 - (ll)(n - 1) * (n - 1) / 4;
    if (n >= 106) {
      ll tested = 0; string worst; ll open = runOffsets(tested, worst); totalOpen += open;
      printf("n %d open %lld tested %lld cpu %.1f %s\n", n, open, tested, (clock() - t0) / (double)CLOCKS_PER_SEC, worst.c_str()); fflush(stdout); continue;
    }
    cover.assign(n / 2 + 1, {});
    for (int c = 0; 2 * c <= N; c++) tripleCover(c, cover[c]);
    vector<ll> so(32), sp(32), st(32);
    for (int r = 4; r <= smax; r++) { so[r] = shortOrd(r); sp[r] = shortPair(r); st[r] = shortTriple(r); }
    ll byLarge = 0, open = 0, tested = 0; vector<Open> list;
    vector<vector<char>> ex[2][3]; for (int a = 0; a < 2; a++) for (int b = 0; b < 3; b++) ex[a][b].assign(n / 2 + 1, {});
    for (int c = 0; c < n; c++) for (int h = 0; h <= c; h++) {
      if (h == c && 2 * c > N) continue;
      Geo g; setGeo(g, h, c);
      vector<ll> g4(smax + 1); vector<vector<ll>> gr(smax + 1, vector<ll>(smax + 1));
      for (int s = 4; s <= smax; s++) { for (int r = 4; r <= s; r++) gr[r][s] = nonunit(h, c, r, s); g4[s] = gr[4][s]; }
      for (auto &F : confs) {
        ll target = F.ii ? B0(n) + 1 - N : B0(n); target -= reduction;
        int r = F.r, s = F.s;
        ll G = min(g4[s], gr[r][s] + (F.contain ? st[r] : sp[r]));
        auto ords = [&](int lo_) { return R(h + 1, n - c, lo_ - g.w) + R(g.w, n - c, s); };
        ll Pm = min(ords(4), ords(r) + so[r]);
        // stack of ranges of P
        vector<pair<ll, ll>> S{{0, Pm}};
        while (!S.empty()) {
          auto [p, q] = S.back(); S.pop_back(); tested++;
          Zb z = bound(F, g, p);
          if (z.z < 0) continue;
          ll sl = q + G + z.z - target;
          if (sl < 0) continue;
          if (p < q) { ll m = (p + q) / 2; S.push_back({p, m}); S.push_back({m + 1, q}); continue; }
          { int cc = min(c, N - c), md = r >= 5 ? 2 : s >= 5 ? 1 : 0; bool gone = false; // rows below size r share a pair, below s a site
            for (int m : {0, md}) if (!gone) {
              auto &e = ex[F.ii][m][cc]; if (e.empty()) excludeLarge(cc, target, BIG, BIG, m, e);
              if (e[p]) gone = true;
            }
            if (gone) { byLarge++; continue; } }
          list.push_back(Open{int(&F - &confs[0]), h, c, (int)p, G, z.z, z.C, sl});
        }
      }
    }
    size_t s0 = list.size(); strong = true;
    { vector<Open> keep; Geo g; int lh = -1, lc = -1;
      for (auto &o : list) {
        if (o.h != lh || o.c != lc) setGeo(g, lh = o.h, lc = o.c);
        Zb z = bound(confs[o.f], g, o.P); o.Z = min(o.Z, z.z); o.C = min(o.C, z.C);
        o.slack = o.P + o.G + o.Z - ((confs[o.f].ii ? B0(n) + 1 - N : B0(n)) - reduction);
        if (o.slack >= 0) keep.push_back(o);
      }
      list.swap(keep); }
    strong = false; size_t s00 = list.size();
    iterateLarge(list, 32, 4, [](const Open &) { return vector<int>{}; }); size_t s1 = list.size();
    iterateLarge(list, 1 << 20, 4, [](const Open &o) { return vector<int>{confs[o.f].s}; });
    size_t s2 = list.size();
    open = list.size(); totalOpen += open;
    ll four = 0; for (auto &o : list) four += confs[o.f].r == 4;
    printf("n %d open %lld (r=4: %lld, r>=5: %lld) rounds %lld %zu %zu %zu %zu tested %lld cpu %.1f\n", n, open, four, open - four, byLarge + (ll)s0, s0, s00, s1, s2, tested, (clock() - t0) / (double)CLOCKS_PER_SEC);
    auto show = [&](const char *name, const Open &o) { auto &F = confs[o.f];
      printf("   %s: %s r %d s %d h %d c %d P %d G<=%lld Z<=%lld (C<=%lld) total over the target by %lld\n", name, F.ii ? "several triples" : F.kind == 0 ? "one triple (five slots)" : F.kind == 3 ? "one triple (inside all shorter rows)" : "one triple", F.r, F.s, o.h, o.c, o.P, o.G, o.Z, o.C, o.slack); };
    if (open) { show("first", list[0]); show("worst", *max_element(list.begin(), list.end(), [](const Open &a, const Open &b) { return a.slack < b.slack; })); }
    if (verbose) { map<string, array<int, 5>> by; for (auto &o : list) { auto &F = confs[o.f]; char b[60]; snprintf(b, 60, "kind %d r %2d s %2d", F.kind, F.r, F.s); auto it = by.emplace(b, array<int, 5>{0, 0, 9999, 0, 0}).first; auto &x = it->second; x[0]++; x[1] = max<int>(x[1], o.slack); x[2] = min(x[2], o.P); x[3] = max(x[3], o.P); }
      for (auto &x : by) printf("   %s: %d, over by <=%d, P %d..%d\n", x.first.c_str(), x.second[0], x.second[1], x.second[2], x.second[3]); }
    fflush(stdout);
  }
  printf("%s n=%d..%d, target lowered by %lld: %lld open positions\n", totalOpen ? "FAIL" : "PASS", lo, hi, reduction, totalOpen);
  return totalOpen ? 1 : 0;
}
