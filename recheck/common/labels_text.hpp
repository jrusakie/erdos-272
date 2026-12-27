// Bounds of Section 8 (8.1-8.4) written from the text of the article alone.
// Every maximum is taken over its literal domain; no shortcut of the
// author's program is used.  Names follow the article.
#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
namespace sec8 {
typedef long long ll;
static inline ll fl(ll a, ll b) { ll q = a / b; return (a % b && ((a < 0) != (b < 0))) ? q - 1 : q; }
static inline ll ce(ll a, ll b) { return -fl(-a, b); }
static inline ll pos(ll x) { return x > 0 ? x : 0; }

// S(L,k): intervals of length >= k through one site of a line of L sites.
static ll S(ll L, ll k) { ll t = 0; for (ll j = std::max(k, 1LL); j <= L; j++) t += std::min(j, L + 1 - j); return t; }
// A(a,b,u) = #{0<=i<a, 0<=j<b, i+j<=u}, by inclusion and exclusion.
static ll T2(ll z) { return z <= 0 ? 0 : z * (z + 1) / 2; }
static ll A(ll a, ll b, ll u) {
  if (a <= 0 || b <= 0 || u < 0) return 0;
  return T2(u + 1) - T2(u + 1 - a) - T2(u + 1 - b) + T2(u + 1 - a - b);
}
// Same count for the sub-box [i0,i1) x [j0,j1), i+j<=Q.
static ll box(ll i0, ll i1, ll j0, ll j1, ll Q) { return A(i1 - i0, j1 - j0, Q - i0 - j0); }

static ll nonunit(ll n, ll m) { ll t = 0; for (ll j = 2; j <= (n - 1) / (m - 1); j++) t += S(ce(n, j), m); return t; }

// h: the first j in [1,n] that fails q <= dj + floor((n+1-j)^2/4).
static ll cut(ll n, ll m, ll p, ll d) {
  ll q = p - S(n, m) + S(n, std::max(m, 2 * d));
  for (ll j = 1; j <= n; j++) if (!(q <= d * j + (n + 1 - j) * (n + 1 - j) / 4)) return j;
  return n;
}
// E_t: largest number of sites outside the union of the good rows.
static ll ext(ll n, ll m, ll p, ll K, ll d, ll t) {
  ll best = 0;
  for (ll c = 0; 2 * c <= n - 1; c++) {
    ll X = c + 1, Y = n - c, a = std::min(X, 1 + (K - t) * d), b = std::min(Y, 1 + (K - t) * d), Q = n - std::max(m, t * d);
    ll u = p - A(X, Y, n - m) + A(a, b, Q);
    if (u <= 0) return n;
    for (ll i = 0; i < a && A(a - i, b, Q - i) >= u; i++) {  // the count decreases with j: bisect
      ll lo = 0, hi = b; while (hi - lo > 1) { ll j = (lo + hi) / 2; (A(a - i, b - j, Q - i - j) >= u ? lo : hi) = j; }
      best = std::max(best, i + lo);
    }
  }
  return best;
}
// The sharper midpoint count for even d (without the other bounds).
static ll mid(ll n, ll m, ll p, ll K, ll d) {
  assert(d % 2 == 0);
  ll w = d / 2, arm = (2 * K - 3) * w, best = 0;
  std::vector<std::vector<ll>> res(w);
  for (ll c = 0; 2 * c <= n - 1; c++) {
    ll X = c + 1, Y = n - c, a = std::min(X, 1 + (K - 2) * d), b = std::min(Y, 1 + (K - 2) * d), Q = n - std::max(m, 2 * d);
    ll u = p - A(X, Y, n - m) + A(a, b, Q);
    if (u <= 0) return n;
    for (ll i = 0; i < a; i++) {
      auto top = [&](ll x) -> ll {  // largest right trim j; x<0: no midpoint
        auto fits = [&](ll j) {
          ll v = box(i, a, j, b, Q);
          if (x >= 0) {
            bool f = x < arm, g = x >= n - arm;
            if (f) v -= box(i, std::min(a, x + 1), j, std::min(b, n - x - 3 * w), Q);
            if (g) v -= box(i, std::min(a, x - 3 * w + 1), j, std::min(b, n - x), Q);
            if (f && g) v += box(i, std::min(a, x - 3 * w + 1), j, std::min(b, n - x - 3 * w), Q);
          }
          return v >= u;
        };
        // Raising j removes cells, so the test is monotone: bisect.
        ll lo = 0, hi = x >= 0 ? std::min(b, n - x) : b;
        if (hi <= 0 || !fits(0)) return -1;
        while (hi - lo > 1) { ll j = (lo + hi) / 2; (fits(j) ? lo : hi) = j; }
        return lo;
      };
      ll j0 = top(-1);
      if (j0 < 0) break;
      best = std::max(best, i + j0);
      for (auto &r : res) r.clear();
      for (ll x = std::max(w, i); x < n - w; x++) { ll j = top(x); if (j >= 0) res[x % w].push_back(j); }
      for (auto &r : res) { std::sort(r.rbegin(), r.rend()); for (size_t z = 0; z < r.size(); z++) best = std::max(best, i + r[z] + (ll)z + 1); }
    }
  }
  return best;
}
// Forced nonunit residue at e=2,3,5.  Returns n when no restriction arises.
static ll forced(ll n, ll m, ll p, ll K, ll d, ll g, ll e) {
  ll h = cut(n, m, p, d), H = ce(n, e), Del = nonunit(n, m) - g, pe = S(H, m) - Del;
  if (pe <= 0) return n;
  bool cls = false, common = false; ll E = 0;
  for (int half = 0; half <= (d % 2 == 0); half++) {
    ll f = half ? d / 2 : d, gg = std::gcd(e, f), j = e / gg, v = f / gg;
    if (K / j < 2) return n;
    ll x = 0;
    for (ll L : {H, n / e}) if (S(L, m) >= pe) x = std::max(x, ext(L, m, pe, K / j, v, 2));
    E += x; if (j > 1 || v % 2 == 0) cls = true; if (j < e) common = true;
  }
  if (common) { ll b = 0; for (ll a = 0; a < H; a++) if (S(H - a, std::max(1LL, m - a)) >= pe) b = a; E += 1 + b; }
  ll t = std::lcm(e, d / std::gcd(d, 4LL)), best = 0;
  for (ll a = 0; a <= h - 1; a++) {
    ll x = 2 * (h - 1) - a, u = std::max(0LL, ce(x - 4 * (e - 1), e));
    ll v0 = cls ? 4 + std::min(fl(x - 4, t), fl(u - 4, t / e)) : 0;
    if (a <= x - pos(u - v0 - E)) best = a;
  }
  return 1 + best;
}
// A_{0,d} and A_{1,d} of the proposition.
static ll A1(ll n, ll m, ll p, ll K, ll d, ll g) {
  ll r = cut(n, m, p, d), e2 = ext(n, m, p, K, d, 2);
  if (d % 2) r = std::min(r, e2);
  else r = std::min(std::min(r, e2 + 2 * ((n - 1) / d)), ext(n, m, p, K, d, 3));
  for (ll e : {2, 3, 5}) r = std::min(r, forced(n, m, p, K, d, g, e));
  return r;
}
static ll A0(ll n, ll m, ll p, ll K, ll d, ll g) { ll r = A1(n, m, p, K, d, g); return d % 2 ? r : std::min(r, mid(n, m, p, K, d)); }

struct Prof { ll T, rho, pi, Cs, C, w, r, q, u0, U, E, I1, I0, b0, cap, low, Ia; };
static Prof prof(ll n, ll m, ll p, ll s, ll K, ll d) {
  Prof z; ll sum = 0, half = 0, eps = 0;
  for (ll i = 0; i < d; i++) { ll Ti = i < n ? (n - 1 - i) / d + 1 : 0, ri = (Ti - 1) / (K - 1); sum += ri; half += ri / 2; if (d % 2 == 0 && Ti >= K && Ti % (K - 1) == 0) eps = 1; }
  ll T = z.T = ce(n, d), rho = z.rho = (T - 1) / (K - 1), pi = z.pi = T / (K - 1), ev = d % 2 == 0;
  z.Cs = eps + sum; ll C = z.C = std::min(std::min(z.Cs, 2 * s), s + eps + half);
  ll h = cut(n, m, p, d), w = n;
  if (p > 0) { ll c = 0; while (c * c < 4 * p) c++; w = n + 1 - c; }  // c = ceil(2 sqrt p)
  z.w = w;
  auto pack = [&](ll j) { ll b = 0; for (ll u = 1; u <= pi; u++) if (u * (K - 1) - j < T && ((u - 2) * (K - 1) - j) * d <= w) b = u; return b; };
  ll r = z.r = pack(0), q = z.q = pack(ev);
  z.u0 = ev * ((T >= 2 * K - 2) + (T >= 2 * K - 1));
  z.U = std::max(std::max(z.u0, 2LL * (rho >= 2)), 3LL * (ev && T >= 4 * K - 3));
  ll E = z.E = std::max(z.U, q - 1), g0 = std::min(3LL, pos(fl(T - 3, K - 1) - 1)), g1 = std::min(g0, 1 + fl(w, (K - 2) * d));
  ll e0 = 0, e1 = 0; for (ll t : {K, 2 * K - 1}) { e0 += T >= 2 * t + 3; e1 += T >= 2 * t + 3 && w >= (2 * t - 4) * d + 2; }
  z.I1 = 2 * g1 * (1 + (r >= 3 || T >= 4 * K - 4)) + std::min(pos(rho - 3), 2 * pos(r - 3)) + e1;
  z.b0 = rho == 1 ? 0 : std::min(std::min(h, T), std::min(1 + 2 * (std::min(h - 1, 2LL) + pos(h - 3) / d), 2 * pos(T - K - 1)));
  ll over = d == 1 ? std::min(pos(rho - 3), 2 * pos(r - 3)) : pos(rho - 3);
  z.Ia = 4 * g0 + over + e0;
  z.I0 = std::min(z.b0 + rho * (z.b0 > 0), 4 * g0 + over + e0);
  ll zz = std::min(C * h, 2 * h + z.Cs), cap = zz - std::max(0LL, std::max(ce(zz - z.Cs, 2), ce(zz, C)));
  if (d == 1) { cap = std::min(cap, z.I0); z.low = z.I1; }
  else {
    ll v = 1 + (rho >= 2), I0 = z.I0;
    cap = std::min(cap, std::max({pi + I0, pi + std::min(z.b0, 2LL) + C - 1, 2 * pi + 4, 3 * pi + 2 * v, std::min(9LL, 3 * pi + 3 * v)}));
    z.low = std::max({E + z.I1, E + 2 * (T >= 2 * K + 1) + std::min(C, q + r * (T >= K + 2)) - 1, 2 * E + std::min(rho, 2 * std::min(std::min(r, 2LL), pos(T - K - 1)))});
    if (d >= 3) z.low = std::max({z.low, 3 * E, 2 * E + v, 2 * E + std::min(2LL, q), std::min(3 * E + 2 * v, 3 + q + E), std::min(3 * E + 3 * v, 6LL)});
  }
  z.cap = cap; return z;
}
// E(b): simultaneous excess with divisor cutoff b (b=0: independent caps).
static ll Ex(ll n, ll m, ll p, ll s, ll K, int b) {
  int D = (n - 1) / (K - 1); std::vector<Prof> P(D + 1);
  for (int d = 1; d <= D; d++) P[d] = prof(n, m, p, s, K, d);
  ll tot = 0; if (b == 0) { for (int d = 1; d <= D; d++) tot += P[d].cap; return tot; }
  int top = std::min(b, D / 2); ll best = 0; std::vector<int> js; for (int j = 2; j <= top; j++) js.push_back(j);
  for (int S = 0; S < (1 << js.size()); S++) {
    std::vector<char> mk(D + 1, 0); std::vector<ll> Cd(D + 1);
    for (size_t i = 0; i < js.size(); i++) if (S >> i & 1) for (int f = js[i]; f <= D; f += js[i]) mk[f] = 1;
    ll sum = 0;
    for (int d = 1; d <= D; d++) { ll t = d; for (int j : js) if (d % j == 0 && !mk[j]) t = std::min<ll>(t, 1 + d / j); Cd[d] = std::min(P[d].C, P[d].q + (t - 1) * P[d].r); }
    for (int d = 1; d <= D; d++) {
      if (!mk[d]) { sum += std::min(P[d].cap, std::max(P[d].U + Cd[d] - 1, P[d].low)); continue; }
      if (d % 2 == 0 && mk[d / 2]) continue;
      std::vector<ll> f{0}; ll prev = 0; bool first = true;  // f[z]: best total with last multiplicity z
      for (int i = d; i <= D; i *= 2) {
        std::vector<ll> g(Cd[i] + 1, -1);
        for (ll z = 0; z <= Cd[i]; z++) for (ll y = 0; y <= prev; y++) if (f[y] >= 0 && z <= 2 * s && (first || y + z <= 2 * s)) g[z] = std::max(g[z], f[y] + std::min(P[i].cap, P[i].u0 + pos(z - 1)));
        f = g; prev = Cd[i]; first = false;
      }
      sum += *std::max_element(f.begin(), f.end());
    }
    best = std::max(best, sum);
  }
  return best;
}
}  // namespace sec8
