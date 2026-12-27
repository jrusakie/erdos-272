// The bound for revenue less coverage of triples (large:triple) and the shared one-deletion
// correction (large:refund).
#pragma once
#include "base.h"

const ll UNIT = 10000000;  // prices are kept in units of 1/UNIT and rounded down
inline ll half_square(ll k) { return positive(k - 1) * positive(k - 1) / 2; }
inline ll intrinsic_max(ll h) { return h < 1 ? 0 : choose3(h) - (h - 1) * (h - 1) / 4; }

// Entry k: the coverage that can be charged to an AP with k of the H sites of its line, when the
// same triples may be covered on the finer steps with ratios Q (paragraph "Overlap of the grids").
inline const vector<ll>& coverage(int H, const vector<int>& Q) {
  static map<pair<int, vector<int>>, vector<ll>> table;
  return memo(table, {H, Q}, [&] {
    const wide ONE = (wide)1000000000 * 1000000000;
    auto share = [&](ll q) {
      wide best = 0;
      for (ll i = 3; i <= (H - 1) / q; i++) {
        const ll part = intrinsic_max(q * i + 1) - intrinsic_max(q * i - q + 1);
        best = max(best, (half_square(i) * ONE + part - 1) / part);
      }
      return best;
    };
    wide alpha = ONE;
    for (int q : Q) alpha -= share(q);
    const vector<int> first(Q.begin(), Q.begin() + min<size_t>(6, Q.size()));
    vector<ll> pairs;
    for (size_t i = 0; i < first.size(); i++)
      for (size_t j = i + 1; j < first.size(); j++) {
        pairs.push_back(lcm(first[i], first[j]));
        for (size_t k = j + 1; k < first.size(); k++) alpha -= share(lcm(pairs.back(), (ll)first[k]));
      }
    vector<ll> w(H + 1, 0);
    if (alpha < 0) return w;
    for (int k = 1; k <= H; k++) {
      w[k] = alpha * (half_square(k) - half_square(k - 1)) / (ONE / UNIT);
      for (ll q : pairs) {
        const ll i = (k + 1) / q - 1;
        if (i >= 1) w[k] += (half_square(i) - half_square(i - 1)) * UNIT / (q * q);
      }
    }
    return w;
  });
}
// The ratios e / gcd(d, e) for the steps e in d+1..D, without multiples of one another.
inline vector<int> ratios(int d, int D, int H) {
  std::set<int> all;
  for (int e = d + 1; e <= D; e++) all.insert(e / gcd(d, e));
  vector<int> r;
  for (int q : all) {
    bool least = 3 * q < H;
    for (int p : all) least = least && !(p < q && q % p == 0);
    if (least) r.push_back(q);
  }
  return r;
}
// The most that the APs of size at least k of step d gain at `price` each, less their coverage.
inline ll step_gain(int n, int k, int d, ll price, bool ordinary_only) {
  static map<array<ll, 5>, ll> table;
  return memo(table, {n, k, d, price, ordinary_only}, [&] {
    const int H = (n + d - 1) / d, t = k - 1;
    const auto& w = coverage(H, ratios(d, ordinary_only ? 1 : (n - 1) / (k - 1), H));
    const ll R = price * UNIT;
    vector<ll> paid(H + 1, 0), gain(2 * H + 4, 0), gains(2 * H + 5, 0);
    for (int i = 1; i <= H; i++) paid[i] = paid[i - 1] + w[i], gain[i] = i >= t ? positive(R - w[i]) : 0;
    for (size_t i = 1; i < gain.size(); i++) gains[i] = gains[i - 1] + gain[i];
    ll excess = 0, current = 0, best = 0;
    for (int i = 2; i < t; i++) excess += (i - 1) * min(w[min(i, H)], i + t < (int)gain.size() ? gain[i + t] : 0);
    for (int h = 1; h < H; h++) {
      const int a = (h + 1) / 2;
      current += (a >= t ? R : 0) - paid[a] + gains[h] - gains[a];
      best = max(best, h >= 4 * t - 5 ? current - excess : current);
    }
    return best;
  });
}
// The bound for T + rho P + sigma N with genuine rows of size at least k.
inline ll affine(int n, int k, ll rho, ll sigma) {
  auto sum = [&](bool ordinary_only) {
    ll s = intrinsic_max(n) * UNIT + step_gain(n, k, 1, rho, ordinary_only);
    for (int d = 2; d <= (n - 1) / (k - 1) && !ordinary_only; d++) s += step_gain(n, k, d, sigma, false);
    return floor_div(s, UNIT);
  };
  return sigma ? sum(false) : min(sum(true), sum(false));
}
// The same with at most ceilings[d-2] rows of step d: each step may be priced below sigma.
inline ll affine_ceilings(int n, int k, ll rho, ll sigma, const vector<ll>& ceilings) {
  ll s = intrinsic_max(n) * UNIT + step_gain(n, k, 1, rho, false);
  for (int d = 2; d <= (n - 1) / (k - 1); d++) {
    auto at = [&](ll x) { return step_gain(n, k, d, x, false) + (sigma - x) * ceilings[d - 2] * UNIT; };
    ll lo = 0, hi = sigma;  // at is convex
    while (lo < hi) {
      const ll middle = (lo + hi) / 2;
      if (at(middle) <= at(middle + 1)) hi = middle;
      else lo = middle + 1;
    }
    s += min({at(lo), at(0), at(sigma)});
  }
  return floor_div(s, UNIT);
}

// Pairs i < j in t..t+k-1 with greatest common divisor less than t.
inline int small_gcds(int t, int k) {
  static map<pair<int, int>, int> table;
  return memo(table, {t, k}, [&] {
    int count = 0;
    for (int j = t; j < t + k; j++)
      for (int i = t; i < j; i++) count += gcd(i, j) < t;
    return count;
  });
}
inline ll sieve(int k) {
  ll s = choose2(k);
  for (int p = 2; p < k; p++)
    if (euler_phi(p) == p - 1) s -= choose2((k + p - 1) / p);
  return s;
}
inline ll refund(int n, int m, ll most) {
  static map<array<ll, 3>, ll> table;
  return memo(table, {n, m, most}, [&] {
    ll s = 0;
    for (int t = 2; 2 * t + 1 < n && most; t++) {
      const int first = max(m - 1, t + 2);
      for (int d = 1; (first + t - 1) * d < n; d++) {
        ll best = 0;
        for (int k = first; (k + t - 1) * d < n; k++) {
          const ll price = min(most, choose2(k) - k / 2);
          if (sieve(k) < price) best = max(best, price - small_gcds(t, k));
        }
        s += 4 * t * best;
      }
    }
    return s;
  });
}
