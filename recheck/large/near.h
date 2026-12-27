// Rows at most u deletions from a progression (large:near).
#pragma once
#include "base.h"

// Size at least m, at least p ordinary rows, rows of size at most H.
// cap() bounds the number of such rows and the number of their labels.
struct Near {
  using Count = pair<ll, ll>;  // rows, labels
  int n, m, u, H;
  ll p;
  int k = m - u;  // the least size of the progression

  // The sites cut off when at least P ordinary rows meet a window of N sites with offset w.
  static ll cuts(ll N, ll P, ll w) {
    if (2 * w >= N + 1 || P <= w * (N + 1 - w)) return N;
    ll j = 0;
    while (j <= N && P <= (N + 1 - j) * (N + 1 - j) / 4 + w * j) j++;
    return min(N, j - 1);
  }
  // n less the smallest board that holds `rows` intervals of length at least L.
  ll exterior(ll rows, int L) const {
    if (rows <= 0) return n;
    int N = 0;
    while (stock(N, L) < rows) N++;
    return n - N;
  }
  // The most common sites of the progression with one of a step a multiple of i.
  int shared(int d, int i) const {
    int r = 0;
    for (int q = i + 1; q <= u + 1; q++)
      if (d % q == 0) r = max(r, u / (q - 1));
    return 2 + r;
  }

  // Paragraph "Pricing a clique": progressions of step d that share a core of t sites.
  struct Clique {
    ll rows, labels, exterior;
    int t, exceptions;
  };
  Clique clique(int d, bool edge) const {
    const int T = (n + d - 1) / d;
    Clique c{n, n, 0, edge ? 2 : shared(d, 1), 0};
    for (int q = 2; q <= u + 1 && edge; q++) c.exceptions += d % q == 0 && euler_phi(q) == q - 1;
    for (int i = 1; i <= u + 1; i++) {
      if (d % i) continue;
      ll other = 0;  // labels in residue classes of finer steps
      for (int q = 2; q <= i; q++) other += d % q == 0 ? T * euler_phi(q) : 0;
      const int t = shared(d, i);
      auto rows = [&](int L) { return p - stock(n, m) + stock(n, L); };
      int L = max(m, max(t * d, n - (k - t) * d));
      const ll E = exterior(rows(L), L);
      c.rows = min(c.rows, E + other);
      c.labels = min(c.labels, E + u * other);
      if (i == 1) c.exterior = E ? min<ll>(T, 1 + (E + d - 1) / d) : 0;
      L = max(m, t * d);
      const ll P = rows(L), w = (t - 1) * d, r = (k - t) * d + 1;
      if (k < 2 * t - 1 || P <= 0 || (edge && P <= stock(2 * w, L))) continue;
      const ll near = cuts(n, P, w), M = n + 1 - r;
      ll most = near;
      if (P <= stock(n - r, L)) {
        const ll Q = P - w * ((M + root_floor(M * M - 4 * P)) / 2 + cuts(n - r, P, w));
        ll far = n;
        if (Q > 0) {
          ll j = 0;
          while ((j + 2) * (j + 1) / 2 < Q) j++;
          far = n - j;
        }
        most = max(most, far);
      } else {  // paragraph "A bound on all labels"
        const ll both = edge ? cuts(n, P, 2 * w - d) : near;
        ll one = n;
        if (u == 1 || near >= n) one = near >= n ? n : near;
        else if (8 * P > (n + 1 + w) * (n + 1 + w)) {
          auto at = [&](ll x) { return r - x + u * cuts(n - r, P, w + x) + u - 1; };
          if (M * M < 4 * P) one = near;
          else if (M > 2 * (w + r) && P > (w + r) * (M - w - r)) one = min<ll>(n, max({near, at(0), at(r)}));
        }
        c.labels = min(c.labels, max(both, one) + u * other);
      }
      c.rows = min(c.rows, most + other);
    }
    c.rows += c.exceptions;
    c.labels = min(c.labels + u * c.exceptions, u * c.rows);
    return c;
  }

  // Paragraph "From one clique to several lines": all progressions of step d.
  Count pitch(int d, bool edge) const {
    const int t1 = shared(d, 1), T = (n + d - 1) / d;
    const Clique C = clique(d, edge);
    const int t = C.t;
    const ll X = C.rows, Y = C.labels, v = C.exterior, e = C.exceptions;
    const ll lines = min(d, n - (k - 1) * d), c = (T - t + 1) / (k - t + 1);
    const ll f = min<ll>(c, 2 + (t - 2) / (k - t + 1)), W = min(T, H - 1);
    ll per_line = (T - t1 + 1) / (k - t1 + 1);
    ll all = min<ll>(lines * per_line, (n - (t1 - 1) * d) / (k - t1 + 1));  // disjoint progressions
    if (k >= 2 * t1 - 3) {
      std::set<ll> offsets;
      for (int q = 2; q <= u + 1; q++) {
        for (int i = -(u + 1) * q; i <= (u + 2) * q && d % q == 0; i++) {
          int missed = 0;
          for (int j = min(0, i); j <= max(q, i); j++) missed += j % q != 0;
          if (i % q && missed <= u) offsets.insert((ll)i * d / q);
        }
      }
      const ll D = offsets.size();
      per_line = min<ll>(per_line, (T - 1 + D) / (k - 1));
      all = min<ll>(all, (n - d + D) / (k - 1));
    }
    // The most labels on l lines when a source has a labels and r of the u deletions are used.
    auto labels = [&](ll a, ll l, ll r) -> ll {
      if (a <= 0 || l <= 0) return 0;
      const ll g = min(all, l * per_line), w = f * a;
      const ll D = 2 * min((u - r) * w, (u - r) * a + (t - 1) * g) + u * (g - 1);
      const ll K = 2 * w - 1 + D, square = K * K - 4 * w * (w - 1);
      return min({l * c * a, c * a + D, max(w, square >= 0 ? (K + root_floor(square)) / 2 : 0)});
    };
    const ll h = min<ll>(H, min(W, v) + u), V = min(v, 2 * W - t);
    const ll z = min(X, e + h), Z = min(X, e + V), most = max(z, Z);
    auto count = [&](ll i, ll j) { return Count(i * X + j, i * Y + u * j); };
    auto lower = [](Count a, Count b) { return Count(min(a.first, b.first), min(a.second, b.second)); };
    auto upper = [](Count a, Count b) { return Count(max(a.first, b.first), max(a.second, b.second)); };
    auto on_lines = [&](ll l) {
      const ll a = labels(most, l, 0);
      const Count r = lower(count(c * l, 0), count(f, a));
      if (t != 2 || f != 2 || most <= z) return r;
      const ll A = labels(z, l, 0);
      Count q = upper(count(2, A), count(1, min(a, 3 * most + A)));
      if (u >= 2) q = upper(q, count(0, min(X + a, 2 * (u + 1) * most + A)));
      return lower(r, q);
    };
    const Count one = on_lines(1), others = count(0, labels(min(z, Z), lines - 1, 1));
    Count split = upper(count(0, labels(z, lines, 0)), Count(one.first + others.first, one.second + others.second));
    if (lines >= 2 && Z > z) split = upper(split, count(0, labels(Z, lines, 0)));
    Count r = lower(on_lines(lines), split);
    if (c == 1) {
      auto single = [&](ll a, ll l, ll j) { return a <= 0 || l <= 0 ? 0 : min(l * a, (2 * j + 1) * a + u * (l - 1)); };
      r.first = min(r.first, lines * e + max(single(z - e, lines, u), X - e + single(min(X - e, V), lines - 1, u - 1)));
    }
    return {min(r.first, r.second), min(r.second, u * r.first)};
  }

  Count cap() const {
    Count sum{0, 0};
    for (int d = 1; d * (k - 1) <= n - 1; d++) {
      Count r = pitch(d, false);
      const int t = shared(d, 1);
      if (t > 2 && k >= 2 * t - 3) {
        const Count s = pitch(d, true);
        r = {min(r.first, s.first), min(r.second, s.second)};
      }
      sum.first += r.first, sum.second += r.second;
    }
    return sum;
  }
};
