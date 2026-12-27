// Corrections of the grid bound (two fixed sites, no extra marks) and savings from intervals.
#pragma once
#include "base.h"
struct Grid {
  int n; // b0max[q][g] = largest b_0 over admissible ideals (or -1000), Rq[q][g]
  vector<ll> b0max[3], Rq[3], Hm;
  int room = 1; // Hm: correction when two units may be taken at one site
  static bool prime(int p) {
    if (p < 2) return false;
    for (int i = 2; i * i <= p; i++)
      if (p % i == 0) return false;
    return true;
  }
  static int phi(int m) {
    int r = 0;
    for (int i = 1; i <= m; i++)
      if (std::gcd(i, m) == 1) r++;
    return r;
  }
  static int cover(const vector<uint32_t> &adj, uint32_t alive) { // minimum vertex cover
    int best = -1, bd = 0;
    for (size_t i = 0; i < adj.size(); i++)
      if (alive >> i & 1) {
        int d = __builtin_popcount(adj[i] & alive);
        if (d > bd) {
          bd = d;
          best = i;
        }
      }
    if (best < 0) return 0;
    if (bd == 1) {
      int e = 0;
      for (size_t i = 0; i < adj.size(); i++)
        if ((alive >> i & 1) && (adj[i] & alive)) e++;
      return e / 2;
    }
    int a = 1 + cover(adj, alive & ~(1u << best));
    int b = bd + cover(adj, alive & ~(1u << best) & ~adj[best]);
    return min(a, b);
  }
  // price of repeated selections on ideal D (list of members) at gap g
  ll repeated(const vector<int> &D, int g, int q, bool needPrimeInD) {
    auto w = [&](int u) { return min<ll>(2 * q, room * (((ll)(n - 1 - g) * u) / g)); };
    ll L = 0;
    for (int u : D) {
      ll ww = w(u);
      if (!ww) continue;
      vector<int> V;
      for (int x : D)
        if (x != u && x % u == 0) V.push_back(x);
      vector<uint32_t> adj(V.size(), 0);
      for (size_t i = 0; i < V.size(); i++)
        for (size_t j = 0; j < V.size(); j++)
          if (i != j && std::gcd(V[i], V[j]) == u) adj[i] |= 1u << j;
      L += ww * cover(adj, V.empty() ? 0u : (V.size() == 32 ? ~0u : ((1u << V.size()) - 1)));
    }
    for (int pi : D)
      if (prime(pi)) {
        ll s = 0;
        for (int u : D)
          for (int x : D)
            if (x % u == 0 && prime(x / u) && x / u != pi) s += w(u);
        L = min(L, s);
      }
    return L;
  }
  void ideals(const vector<int> &dv, size_t i, vector<char> &in, int g, int q) {
    if (i == dv.size()) {
      vector<int> D;
      int np = 0, h = 1;
      for (size_t j = 0; j < dv.size(); j++)
        if (in[j]) {
          D.push_back(dv[j]);
          if (prime(dv[j])) np++;
          h = h / std::gcd(h, dv[j]) * dv[j];
        }
      if (np < 2) return;
      ll bd = 0;
      for (size_t j = 0; j < dv.size(); j++)
        if (!in[j] && h % dv[j] == 0) {
          bool ok = true;
          for (size_t t = 0; t < j; t++)
            if (dv[j] % dv[t] == 0 && !in[t]) ok = false;
          if (ok) bd++;
        }
      ll s = 0;
      for (int d : D)
        if (d > 1) s += phi(d);
      ll lay = q * bd - s;
      if (lay + 0 > b0max[q][g] || true) {
        ll b = lay + repeated(D, g, q, true);
        b0max[q][g] = max(b0max[q][g], b);
      }
      return;
    }
    bool ok = true;
    for (size_t t = 0; t < i; t++)
      if (dv[i] % dv[t] == 0 && !in[t]) ok = false;
    in[i] = 0;
    if (dv[i] != 1) ideals(dv, i + 1, in, g, q);
    if (ok) {
      in[i] = 1;
      ideals(dv, i + 1, in, g, q);
      in[i] = 0;
    }
  }
  void build(int n_, int gmax) {
    n = n_;
    for (int q = 1; q <= 2; q++) {
      b0max[q].assign(n, -1000);
      Rq[q].assign(n, 0);
      for (int g = 1; g <= min(n - 1, gmax); g++) {
        vector<int> dv;
        for (int d = 1; d <= g; d++)
          if (g % d == 0) dv.push_back(d);
        vector<char> in(dv.size(), 0);
        ideals(dv, 0, in, g, q);
        if (g > 1) Rq[q][g] = repeated(dv, g, q, true);
      }
    }
  }
  void buildDouble() {
    auto keep = b0max[2];
    b0max[2].assign(n, -1000);
    room = 2;
    for (int g = 1; g < n; g++) {
      vector<int> dv;
      for (int d = 1; d <= g; d++)
        if (g % d == 0) dv.push_back(d);
      vector<char> in(dv.size(), 0);
      ideals(dv, 0, in, g, 2);
    }
    Hm.assign(n, 0);
    for (int g = 1; g < n; g++) Hm[g] = max(0LL, b0max[2][g]);
    b0max[2] = keep;
    room = 1;
  }
  // charge of a slot is at most  sites-2 + corr(q,g,S)
  ll corr(int q, int g, int S) const { return max<ll>(-S, b0max[q][g]); }
};
