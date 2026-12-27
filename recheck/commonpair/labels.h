// Upper bound for the number of crooked rows one deletion from a progression, of size >= k0 >= 5,
// in a family with at least p ordinary rows of length >= m, all containing c (cut, exterior and packing bounds).
#pragma once
#include "base.h"
static inline ll csq(ll p) {
  ll r = (ll)sqrtl((long double)4 * p);
  while (r * r < 4 * p) r++;
  while (r > 0 && (r - 1) * (r - 1) >= 4 * p) r--;
  return r;
} // ceil(2 sqrt p)
static ll Atri(ll a, ll b, ll u) {
  if (a <= 0 || b <= 0 || u < 0) return 0; // i<a, j<b, i+j<=u
  return tau(u + 1) - tau(u + 1 - a) - tau(u + 1 - b) + tau(u + 1 - a - b);
}
static ll exterior(int n, int c, int m, int K, int d, ll p, int t) {
  ll X = c + 1, Y = n - c;
  ll a = min<ll>(X, 1 + (ll)(K - t) * d), b = min<ll>(Y, 1 + (ll)(K - t) * d), Q = n - max(m, t * d);
  ll u = p - Atri(X, Y, n - m) + Atri(a, b, Q);
  if (u <= 0) return n;
  ll best = 0;
  ll j = 0; // for each i the largest feasible j; decreasing in i
  for (j = b - 1; j >= 0 && Atri(a, b - j, Q - j) < u; j--);
  if (j < 0) return n;
  best = j;
  for (ll i = 1; i < a && j >= 0; i++) {
    while (j >= 0 && Atri(a - i, b - j, Q - i - j) < u) j--;
    if (j >= 0) best = max(best, i + j);
  }
  return best;
}
static ll oneDeletion(int n, int c, int m, int k0, ll p, int s) {
  int K = k0 - 1;
  int D = (n - 1) / (K - 1);
  ll tot = D / 2;
  ll X = c + 1, Y = n - c;
  ll all = Rc(X, Y, m);
  ll W = p > 0 ? n + 1 - csq(p) : n;
  for (int d = 1; d <= D; d++) {
    int L = max(m, 2 * d);
    ll q = p - all + Rc(X, Y, L);
    ll h = n;
    for (ll j = 1; j <= n; j++)
      if (q > d * j + (n + 1 - j) * (n + 1 - j) / 4) {
        h = j;
        break;
      }
    ll e2 = exterior(n, c, m, K, d, p, 2), e3 = exterior(n, c, m, K, d, p, 3);
    tot += min({h, e2 + (d % 2 ? 0 : 2 * ((n - 1) / d)), e3});
    // owners per label
    ll T = (n + d - 1) / d;
    ll sr = 0, sh = 0;
    bool eps = false;
    for (int e = 0; e < d; e++) {
      ll Ti = (n - 1 - e) / d + 1;
      ll ro = (Ti - 1) / (K - 1);
      sr += ro;
      sh += ro / 2;
      if (d % 2 == 0 && Ti >= K && Ti % (K - 1) == 0) eps = true;
    }
    ll Cs = sr + eps;
    if (Cs == 0) continue;
    ll C = min({Cs, 2LL * s, s + (ll)eps + sh});
    ll z = min(C * h, 2 * h + Cs);
    ll ex = z - max({0LL, (z - Cs + 1 >= 0 ? (z - Cs + 1) / 2 : 0), (z + C - 1) / C});
    ll ro = (T - 1) / (K - 1), pi = T / (K - 1);
    ll rstar = 0;
    for (ll u = 1; u <= pi; u++)
      if (u * (K - 1) < T && ((u - 2) * (K - 1)) * d <= W) rstar = u;
    ll b0 = ro <= 1 ? 0 : min({h, T, 1 + 2 * (min(h - 1, 2LL) + max(0LL, h - 3) / d), 2 * max(0LL, T - K - 1)});
    ll g0 = min(3LL, max(0LL, (T - 3) / (K - 1) - 1));
    ll eta = (T >= 2 * K + 3) + (T >= 2 * (2 * K - 1) + 3);
    ll over = max(0LL, ro - 3);
    if (d == 1) over = min(over, 2 * max(0LL, rstar - 3));
    ll I0 = min(b0 + (b0 > 0 ? ro : 0), 4 * g0 + over + eta);
    ll v = 1 + (ro >= 2);
    ll e2nd =
        d == 1 ? I0 : max({pi + I0, pi + min(b0, 2LL) + C - 1, 2 * pi + 4, 3 * pi + 2 * v, min(9LL, 3 * pi + 3 * v)});
    tot += max(0LL, min(ex, e2nd));
  }
  return tot;
}
