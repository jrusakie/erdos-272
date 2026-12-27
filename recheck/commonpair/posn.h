// Bounds at a fixed position (root h, pivot c) that do not enumerate rows.
#pragma once
#include "grid.h"
static const ll INF = 1e15;
// least number of intrinsic triples, distance one / at least two, over all sizes >= a (table of the tariff section)
static void tripleRate(int a, ll &f1, ll &f2) {
  static const int A[31] = {0,  0,  0,  0,   2,   4,   6,   11,  14,  19,  22,  31,  34,  45,  50, 57,
                            64, 79, 84, 101, 108, 119, 128, 149, 156, 175, 175, 175, 175, 175, 175};
  static const int B[31] = {0,   0,   0,   0,   4,   7,   11,  14,  24,  30,  44,  46,  70,  72,  96, 106,
                            128, 132, 174, 174, 212, 224, 258, 262, 316, 322, 322, 322, 322, 322, 322};
  a = min(a, 30);
  f1 = A[a];
  f2 = B[a];
}
static ll Ftri(ll k) { return k <= 1 ? 0 : (k - 1) * (k - 1) / 2; }
static ll D3(ll n) { return n * (n - 1) * (n - 2) / 6 - (n - 1) * (n - 1) / 4; }

struct Pos { // covered weight for at least f ordinary intervals of length >= k through root and pivot
  // L: arm of the root away from the pivot, R: arm towards the pivot, w: offset.
  static void cover(const RootTab &T, int L, int R, int w, int k, vector<ll> &best) {
    ll mx = Rc(L + 1, R - w + 1, k - w);
    best.assign(max(0LL, mx) + 1, INF);
    if (mx <= 0) {
      best[0] = 0;
      return;
    }
    int M = mx;
    vector<ll> lin(M + 2, INF); // lin: minimum of base-E among windows with cells>=f and E<f
    vector<vector<pair<int, ll>>> dummy;
    vector<ll> linEnd(M + 2, INF);
    for (int a = 0; a <= L; a++)
      for (int b = w; b <= R; b++) {
        ll cells = Rc(a + 1, b - w + 1, k - w);
        if (cells <= 0) continue;
        ll base = T.at(a, w) + T.at(0, b) - T.at(0, w);
        ll E = (a + 1) + (b - w) + max(0, min(a, b) - w);
        int e = min(E, cells);
        best[e] = min(best[e], base);
        if (cells > E) { // range (E,cells]
          for (ll f = E + 1; f <= cells; f++)
            if (base + f - E < best[f]) best[f] = base + f - E;
        }
      }
    for (int f = M - 1; f >= 0; f--) best[f] = min(best[f], best[f + 1]);
    best[0] = 0;
  }
};
// minimum number of covered non-progression triples, by number of ordinary intervals through c
static void tripleCover(int n, int c, int k, vector<ll> &best) {
  int X = c, Y = n - 1 - c;
  ll mx = Rc(X + 1, Y + 1, k);
  int M = max(0LL, mx);
  // columns j=Y..0, arm i nondecreasing as j decreases; arm -1 = nothing
  vector<vector<ll>> cur(X + 2, vector<ll>(M + 1, INF));
  cur[0][0] = 0; // index arm+1
  for (int j = Y; j >= 0; j--) {
    vector<vector<ll>> nx(X + 2, vector<ll>(M + 1, INF));
    vector<ll> pre(M + 1, INF);
    for (int i = 0; i <= X + 1; i++) {
      for (int f = 0; f <= M; f++) pre[f] = min(pre[f], cur[i][f]);
      int arm = i - 1;
      ll cnt = arm < 0 ? 0 : max(0, arm + 1 - max(0, k - 1 - j));
      ll cost = arm < 0 ? 0 : Ftri(arm + j);
      for (int f = 0; f <= M; f++)
        if (pre[f] < INF) {
          int g = min<ll>(M, f + cnt);
          nx[i][g] = min(nx[i][g], pre[f] + cost);
        }
    }
    cur.swap(nx);
  }
  best.assign(M + 1, INF);
  for (int i = 0; i <= X + 1; i++) {
    ll left = 0;
    for (int v = 1; v < i; v++) left += Ftri(v - 1); // columns left of c
    for (int f = 0; f <= M; f++)
      if (cur[i][f] < INF) best[f] = min(best[f], cur[i][f] + left);
  }
  for (int f = M - 1; f >= 0; f--) best[f] = min(best[f], best[f + 1]);
}
