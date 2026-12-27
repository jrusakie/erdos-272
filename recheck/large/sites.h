// A common site in the short rows (large:root, "Keeping the position of the common site"), and the
// coverage of private triples through a site (six:root).
#pragma once
#include "base.h"

// Bounds for the ordinary and the other genuine rows of size at least m that contain a common site
// or have size at least L, with omitters of size u: {both, ordinary, others}.
inline array<ll, 3> root_bounds(int n, int m, int L, int u) {
  const ll V = (ll)u * (n - 2) - choose2(u);
  array<ll, 3> best{0, 0, 0};
  for (int h = 0; 2 * h <= n - 1; h++) {
    ll ordinary = 0, others = 0;
    for (int side = 0; side < 2; side++) {
      const ll a = side ? n - 1 - h : h, b = n - 1 - a;
      const ll W = choose2(n - 1) + a / 4 + b / 4 + 2 * (min(a, b) / 2);
      for (int w = 0; w <= b; w++) {
        const ll rooted = corner(a + 1, b - w + 1, m - w), omitted = w ? corner(w, b - w + 1, L) : 0;
        if (rooted + V + omitted <= ordinary) continue;
        ll eighth = 8 * (rooted + V);
        for (int i = 1; i <= 4; i++) {
          ll r = 0;  // a convex function has its maximum on the border of the rectangle
          auto at = [&](ll A, ll B) { r = max(r, 8 * (A + 1) * (B - w + 1) - i * choose2(A + B)); };
          for (ll A = 0; A <= a; A++) at(A, w), at(A, b);
          for (ll B = w; B <= b; B++) at(0, B), at(a, B);
          eighth = min(eighth, r + i * W + (8 - 2 * i) * V);
        }
        ordinary = max(ordinary, omitted + eighth / 8);
      }
    }
    for (int d = 2; d * (m - 1) <= n - 1; d++) {
      ll most = stock((n + d - 1) / d, L);
      for (int side = 0; side < 2; side++) {
        ll a = h / d, b = (n - 1 - h) / d;
        if (side) swap(a, b);
        for (ll w = 0; w <= b; w++) most = max(most, corner(a + 1, b - w + 1, m - w) + (w ? corner(w, b - w + 1, L) : 0));
      }
      others += most;
    }
    best = {max(best[0], ordinary + others), max(best[1], ordinary), max(best[2], others)};
  }
  return best;
}

// The coverage lost at a site for rows of size at least k (six:root): multiplicity * floor((n-1)/x).
inline ll site_loss(int n, int k) {
  auto sum = [&](std::initializer_list<pair<int, int>> terms) {
    ll r = 0;
    for (auto [x, times] : terms) r += (ll)times * ((n - 1) / x);
    return r;
  };
  switch (k) {
    case 5: return sum({{3, 1}, {4, 3}, {6, 2}});
    case 6: return sum({{3, 2}, {4, 3}, {6, 4}, {8, 1}, {9, 3}, {10, 2}, {12, 1}});
    case 7: return sum({{3, 1}, {4, 3}, {6, 4}, {8, 1}, {9, 2}, {10, 2}, {12, 1}});
    case 8: return sum({{3, 1}, {4, 2}, {5, 1}, {6, 3}, {8, 3}, {9, 1}, {10, 2}, {12, 2}, {14, 1}, {15, 1}});
    case 9: return sum({{4, 3}, {5, 3}, {6, 4}, {8, 3}, {9, 2}, {10, 4}, {12, 4}, {14, 1}, {18, 1}});
  }
  abort();
}

// Site h and a site c to its right that every ordinary row contains.
struct Position {
  int w;              // c - h
  ll with, without;   // ordinary rows that contain h, and the others
  ll others;          // genuine rows of other steps
  ll base, extra;     // pairs with h, less the fixed coverage; the allowance for rows with one deletion
};
// APs of step d in class z that contain c, contain or pass x, and have at least t sites.
inline ll in_class(int n, int d, int z, int c, int x, int t) {
  const ll i = floor_div(x - z, d), j = ceil_div(c - z, d), size = 1 + (n - 1 - z) / d;
  return i < 0 || j >= size ? 0 : corner(i + 1, size - j, t - j + i);
}
inline const vector<Position>& positions(int n, int m, int L) {
  static map<array<int, 3>, vector<Position>> table;
  return memo(table, {n, m, L}, [&] {
    vector<Position> all;
    const int D = (n - 1) / (m - 1);
    for (int c = 0; c < n; c++) {
      // The parity and the residue modulo 3 of the class are the same for all steps.
      vector<array<ll, 6>> free(D + 1);
      for (int d = 2; d <= D; d++)
        for (int phase = 0; phase < 6; phase++) {
          free[d][phase] = 0;
          for (int z = 0; z < d; z++)
            if ((z - phase) % gcd(6, d) == 0) free[d][phase] = max(free[d][phase], in_class(n, d, z, c, c, L));
        }
      for (int h = 0; h <= c; h++) {
        ll others = 0;
        for (int phase = 0; phase < 6; phase++) {
          ll s = 0;
          for (int d = 2; d <= D; d++) {
            ll v = free[d][phase];
            const int z = h % d;
            if ((h - phase) % gcd(6, d) == 0)
              v = max(v, in_class(n, d, z, c, c, L) + in_class(n, d, z, c, h, m) - in_class(n, d, z, c, h, L));
            s += v;
          }
          others = max(others, s);
        }
        const int a = h, b = n - 1 - h;
        all.push_back({c - h, in_class(n, 1, 0, c, h, m), in_class(n, 1, 0, c, c, L) - in_class(n, 1, 0, c, h, L), others,
                       choose2(a + b) - a / 2 - b / 2 - min(a, b), a / 4 + b / 4 + 2 * (min(a, b) / 2)});
      }
    }
    return all;
  });
}
// Entry [w][y]: the least coverage of pairs by at least y ordinary rows through h.
inline const vector<vector<ll>>& least_coverage(int n, int m) {
  static map<pair<int, int>, vector<vector<ll>>> table;
  return memo(table, {n, m}, [&] {
    vector<vector<ll>> all;
    const int M = (n + 1) * (n + 1) / 4 + 1;
    for (int w = 0; w < n; w++) {
      vector<ll> c(M + 1, INF);
      for (int A = 0; A + w < n; A++)
        for (int B = w; A + B < n; B++) {
          const ll rows = corner(A + 1, B - w + 1, m - w);
          if (rows > 0) c[rows] = min(c[rows], choose2(A + B) - A / 2 - B / 2 - min(A, B) - (A + 1LL) * (B - w + 1));
        }
      for (int y = M - 1; y >= 0; y--) c[y] = min(c[y], c[y + 1]);
      for (int y = 0; y <= M; y++) c[y] = c[y] >= INF ? INF : positive(c[y] + y);
      c[0] = 0;
      all.push_back(c);
    }
    return all;
  });
}

// The bound with charge `kind` (17, 18 or 24) for the box (n, m, M, a, b, L, s, p, h, g, G), when
// every row shorter than L contains a common site. U and V are the prices of P - p and N - g.
inline ll site_bound(const vector<ll>& box, int kind, int q, ll U, ll V) {
  const int n = box[0], m = box[1], M = box[2], a = box[3], b = box[4], L = box[5], s = box[6];
  const ll p = box[7], h = box[8], g = box[9], G = box[10];
  auto one = [&](int e, int A, int B, int least, int deletions) {
    return A <= 0 || B <= 0 ? 0 : best_value(block_value(n, deletions, {e, A, B, least}));
  };
  auto after = [&](int sites, ll last) {  // rows of size at least L without the common site
    for (int i = 1; i <= sites; i++) last += one(i, 1, b - 1, L, q);
    return last;
  };
  const ll each = after(M - 1, 0);
  ll meeting = 0, short_meeting = 0;
  for (int y = 1; y <= min(M - 1, b - 2); y++) meeting = max(meeting, after(y - 1, one(y, M - y, b - y, L, q)));
  for (int t = 1; t <= 2; t++) short_meeting = max(short_meeting, after(t, one(t + 1, 3 - t, 3 - t, L, q)));
  const ll far = min(each, meeting);
  const ll cap = one(0, 1, s, m, 1), cap2 = one(0, 1, s, m, 2);
  const ll third = (n - 1) / 3 + 3 * ((n - 1) / 4) + 2 * ((n - 1) / 6);

  // The rows through the site; quads bounds the rows of size four.
  auto rooted = [&](ll quads) -> ll {
    ll best = -1;
    const auto& coverage = least_coverage(n, m);
    for (const Position& P : positions(n, m, L)) {
      const ll most = min(h, P.with + P.without), other = V * min(G, P.others);
      if (P.others < g || most < p) continue;
      if (other + U * most + (kind == 17 ? q * cap : kind == 18 ? 4 * q * cap : cap2) <= best) continue;
      const auto& covered = coverage[P.w];
      for (ll y = positive(p - P.without); y <= positive(most - P.without); y++) {
        if (y >= (ll)covered.size() || covered[y] >= INF) break;
        const ll left = P.base - covered[y];
        ll charge;
        if (kind == 24) {
          const int k = min(9, m);
          const ll w = floor_div(left + site_loss(n, k), k - 3);
          if (w < 0) break;
          charge = min(cap2, w);
        } else {
          const ll fours = m == 4;
          ll X = min({cap, floor_div(left + P.extra, 2), floor_div(left + third + fours * (quads + P.extra), 3)});
          ll T = min(4 * X, left + third + fours * (2 * quads + P.extra));
          if (n <= 200 && m >= 6) {
            const int k = min(9, m);
            ll R = left + site_loss(n, k), rate = k - 3;
            if (m <= 7) R += m == 7 ? (n - 1) / 5 + (n - 1) / 8 + (n - 1) / 12 : 0, rate = m - 2;
            X = min(X, floor_div(R, rate));
            T = min(T, floor_div(3 * R, rate));
          }
          T = min(T, 4 * X);
          if (X < 0 || T < 0) break;
          charge = kind == 17 ? q * X : q * T;
        }
        best = max(best, other + U * min(most, y + P.without) + charge);
        if (U == 0) break;
      }
    }
    return best;
  };
  const ll times = kind == 18 ? 4 : 1;
  ll r;
  if (b == 4) r = max(rooted(s) + times * far, rooted((ll)n * n) + times * min(far, short_meeting));
  else if (m == 4 && a >= 5) r = max(rooted(1) + times * far, rooted(n - 2) + times * min(far, short_meeting));
  else r = rooted(m == 4 ? (ll)n * n : 0) + times * far;
  return r - U * p - V * g;
}
