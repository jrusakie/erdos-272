// A bound from the ordinary interval diagram (large:pivot): the rows that are not ordinary, when
// at least p ordinary rows and between g and G other genuine rows are present.
#pragma once
#include "base.h"

struct Pivot {
  int n;
  ll p;
  int sizes;  // 1: r >= 5; 2: every size is at least 5; 3: s >= 5; 0: none of them
  ll G, g;
  int step;    // the missing ordinary rows are taken in groups of this size
  ll ray;      // rows through one site
  using Ratios = vector<pair<int, int>>;

  // In a mode the steps of the even genuine rows, or of those divisible by 3, use one residue class.
  struct Mode {
    bool two, three;
    int phase2, phase3;
  };
  static vector<Mode> modes() {
    vector<Mode> all;
    for (bool two : {false, true})
      for (bool three : {false, true})
        for (int a = 0; a < (two ? 2 : 1); a++)
          for (int b = 0; b < (three ? 3 : 1); b++) all.push_back({two, three, a, b});
    return all;
  }

  // Twice, and three times, the most rows charged to the removed site at distance i, with at most t
  // absent cells. The terminal rectangle of the diagram has w by z cells of the x by y diagram.
  pair<ll, ll> anchor(ll x, ll y, ll w, ll z, ll i, ll t, bool no4, bool no3) const {
    static const Ratios FOUR{{1, 4}, {1, 6}, {-1, 2}}, FIVE{{-2, 3}, {-1, 4}, {1, 6}, {3, 4}};
    const ll u = x - w, v = y - z, A = x - i, right = y + i;
    auto removed = [&](ll from, ll to) {
      ll c = 0;
      for (ll e = from; e <= to; e++) c += (no4 && e % 4 == 0) || (no3 && e % 3 == 0);
      return c;
    };
    auto tags = [&](const Ratios& ratios, ll f, ll h) {
      ll r = 0;
      for (auto [a, b] : ratios) {
        if (a > 0) {
          for (ll d = 1; d * b <= A; d++) r += d * b > A - f;
          for (ll d = 1; d * b <= right; d++) r += d * a > i && d * b > right - h;
          continue;
        }
        for (auto [e, o] : {pair<ll, ll>(-a, b), pair<ll, ll>(b, -a)})
          for (ll d = 1; d * e <= A && d * o <= right; d++) r += d * o > i && (A + 1 - d * e) * (right + 1 - d * o) <= t;
      }
      return r;
    };
    const ll left = A - removed(1, u - i), rest = removed(i + 1, i + v), free = t - w * z;
    ll four = 0, five = 0;
    for (ll f = 0; f <= w && f * (v + 1) <= free; f++) {
      const ll top = min(z, (free - f * (v + 1)) / (u - i + 1));
      for (ll h = top; h >= 0; h--) {
        const ll pairs = f * left - choose2(f + 1) + h * (y - rest) - choose2(h + 1) +
                         min(left * (y - rest), t - f - h - f * rest - h * (A - left));
        const ll with4 = pairs + tags(FOUR, f, h);
        four = max(four, with4);
        if (!no4 && !no3) five = max(five, with4 + tags(FIVE, f, h));
        if (h < top && h < y - (A - left) - rest - 1) break;  // decreasing from here on
      }
    }
    return {four, five};
  }

  // For each mode, the most genuine rows of other steps when l and h sites are removed.
  vector<ll> other_steps(const vector<Mode>& all, ll x, ll y, ll u, ll v, ll l, ll h) const {
    vector<ll> sum(all.size(), 0);
    for (int d = 2; 3 * d <= n - 1; d++) {
      vector<ll> most(all.size(), 0);
      for (int r = 0; r < d; r++) {
        ll total = 0, inside = 0, banned = 0;
        for (ll i = (d - r) % d; i <= x; i += d)
          for (ll j = r; j <= y; j += d) {
            if (i + j < 3 * d) continue;
            total++;
            inside += i <= u && j <= v;
            banned += (i <= l - 1 && j <= v) || (i <= u && j <= h - 1);
          }
        for (size_t k = 0; k < all.size(); k++) {
          const Mode& m = all[k];
          if ((d % 2 == 0 && m.two && r % 2 != m.phase2) || (d % 3 == 0 && m.three && r % 3 != m.phase3)) continue;
          const bool absent = (d == 2 && !m.two) || (d == 3 && !m.three);
          most[k] = max(most[k], total - (absent ? inside : banned));
        }
      }
      for (size_t k = 0; k < all.size(); k++) sum[k] += most[k];
    }
    return sum;
  }

  ll cap() const {
    const vector<Mode> all = modes();
    ll best = 0;
    for (ll x = 1; 2 * x <= n - 1; x++) {
      const ll y = n - 1 - x, D = (x + 1) * (y + 1) - p;
      for (ll z = 0; z < y && D >= 0; z++) {
        const ll w = z * x / y, u = x - w, v = y - z;
        if (w * z > D) break;
        const ll lmax = (D - w * z) / (v + 1), hmax = (D - w * z) / (u + 1);
        if (lmax >= u || hmax >= v) return 1000000000;
        map<pair<ll, ll>, vector<ll>> others;
        for (ll l = 0; l <= lmax; l++)
          for (ll h = 0; h <= hmax && l * (v + 1) + h * (u + 1) - l * h + w * z <= D; h++)
            others[{l, h}] = other_steps(all, x, y, u, v, l, h);
        for (ll t0 = w * z; t0 <= D; t0 += step) {
          const ll t = min(D, t0 + step - 1);
          vector<array<pair<ll, ll>, 4>> left(lmax + 1), right(hmax + 1);
          for (int b = 0; b < 4; b++) {
            for (ll i = 0; i <= lmax; i++) left[i][b] = anchor(x, y, w, z, i, t, b & 1, b & 2);
            for (ll i = 1; i <= hmax; i++) right[i][b] = anchor(y, x, z, w, i, t, b & 1, b & 2);
          }
          for (auto& [removed, genuine] : others) {
            const auto [l, h] = removed;
            const ll cells = D - t0 - l * (v + 1) - h * (u + 1) + l * h;
            if (cells >= 0) best = max(best, rows(all, genuine, l, h, w, z, u - l, v - h, cells, t, left, right));
          }
        }
      }
    }
    return best;
  }

  // Paragraph "The remaining brackets" and the sum of all charges. The core has a by b cells.
  ll rows(const vector<Mode>& all, const vector<ll>& genuine, ll l, ll h, ll w, ll z, ll a, ll b, ll cells, ll t,
          const vector<array<pair<ll, ll>, 4>>& left, const vector<array<pair<ll, ll>, 4>>& right) const {
    const ll M = min(cells, a * b), J = t - w * z, low = min(a + w, b + z), high = max(a + w, b + z);
    ll K = min(M * (w + z), M * J / min(a, b));
    K = min(K, t <= low * (high - low) ? M * t / low : M * (low + high) - root_floor(4 * M * M * positive(low * high - t)));
    const ll side = a <= b ? a * z : b * w;
    K = min(K, M * min(J, side) / min(a, b) + M * positive(J - side) / max(a, b) + 1);
    const ll E = z * b + w * a, L = w + z;
    const ll K2 = min(K, (3 * K + E + J + L) / 4), K3 = min(K, (7 * K + 2 * E + 4 * J + 4 * L) / 9);
    const ll K6 = min({K2, K3, (21 * K + 15 * E + 19 * J + 22 * L) / 36});
    ll five = 0, peak = 0;
    for (ll i = 0; i <= l; i++) five += left[i][0].second, peak = max(peak, left[i][0].second / 2);
    for (ll i = 1; i <= h; i++) five += right[i][0].second, peak = max(peak, right[i][0].second / 2);
    ll star = (l + h + 1) * ray;
    if (sizes) star = min(star, (five + (sizes == 1 ? n - 2 : sizes == 2 ? 0 : (l + h) * (n - 2) + peak)) / 3);
    ll best = 0;
    for (size_t k = 0; k < all.size(); k++) {
      const Mode& m = all[k];
      if (genuine[k] < g) continue;
      auto outside = [&](ll c) {
        return (m.two && (c % 2 + 2) % 2 != m.phase2 ? 1 : 0) | (m.three && (c % 3 + 3) % 3 != m.phase3 ? 2 : 0);
      };
      ll sum = 0;
      for (ll i = 0; i <= l; i++) sum += left[i][outside(-i)].first / 2;
      for (ll i = 1; i <= h; i++) sum += right[i][outside(i)].first / 2;
      const ll brackets = m.two ? (m.three ? K6 : K2) : (m.three ? K3 : K);
      best = max(best, min(sum, star) + min(genuine[k], G) + brackets);
    }
    return best;
  }
};
