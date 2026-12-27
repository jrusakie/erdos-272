// Counting intervals on a residue line (large:centers) and vacancies (six:holes).
#pragma once
#include "contacts.h"
#include "sites.h"

// Rows of size at least k; witness and omitter sizes b and s; at least p ordinary rows. A class of
// rows with q deletions has at least w members. losses(level) gives, for each step d >= 2, a lower
// bound for the genuine rows that are missing. Level 1 also uses the position of the center.
struct Centres {
  int n, k, b, s;
  ll p;
  int q;
  ll w, credit;  // credit: further ordinary intervals known to be missing
  int zmax, reserve;
  vector<ll> star, block, strong, height;  // for a center of z sites
  vector<vector<ll>> missed;               // [c][x]: ordinary rows through c that miss x

  Centres(int n, int k, int b, int s, ll p, int q, ll w, ll credit)
      : n(n), k(k), b(b), s(s), p(p), q(q), w(w), credit(credit),
        zmax(min(min(k, 18), n - k - s)), reserve(max(0, k - 2 - q)) {
    const ll r1 = full_corrections(n, q).second;
    star = block = strong = height = vector<ll>(zmax + 1, 0);
    for (int z = 1; z <= zmax; z++) {
      star[z] = star[z - 1] + best_value(block_value(n, q, {z - 1, 1, s, k}));
      const BlockValue r = block_value(n, q, {0, z, b, k});
      block[z] = best_value(r);
      strong[z] = r.valid ? r.strong : 0;
      height[z] = r.valid ? r.h + r1 : -1;
    }
  }
  void set_missed() {
    missed.assign(n, vector<ll>(n, 0));
    for (int c = 0; c < n; c++)
      for (int x = 0; x < n; x++) {
        const int from = x < c ? n - 1 - c : c, to = x < c ? n - 1 - x : x;
        for (int t = from; t < to; t++) missed[c][x] += min<ll>(from + 1, positive(t + 2 - k));
      }
  }

  ll cover(int d, int z) const { return block_sum(n, q, chain(s, b - 1, z, k), positive(p - stock(d - 1, k)), k); }
  static int coprime_part(int d, int h) {
    for (int g; (g = gcd(d, h)) > 1;) d /= g;
    return d;
  }
  // Sites outside the ordinary rows through x and y.
  ll exterior(int x, int y) const {
    const ll N = p + credit - stock(n, k) + (ll)(x + 1) * (n - y) - triangle(k - (y - x) - 1);
    return N <= 0 ? n : n - (y - x - 1 + root_ceiling(4 * N));
  }
  // The most rows for one missing AP with h sites, t the most sites on a line of the finer step.
  ll score(ll E, ll used, int v, ll t, bool weak) const {
    const int N = ambient(n) - 1;
    ll r = positive(n - 2 - used - reserve + correction(N, q, v, reserve));
    if (E < n) r = min(r, E + full_correction(N, q, v));
    if (t < k) r = min(r, q * (positive(weak ? E : min(E, n - t - used)) / (k - t)));
    return r;
  }
  ll repeated(ll first, ll E, ll D) const {  // the same for a further AP of the same size
    return min(first, q * (min((n + D - 1) / D, E / D + 2) + root_floor(E)));
  }
  static ll largest(vector<ll>& values, ll count) {
    std::sort(values.rbegin(), values.rend());
    ll sum = 0;
    for (size_t i = 0; i < values.size() && (ll)i < count; i++) sum += values[i];
    return sum;
  }
  ll present(int T, int z) const { return (T + 2LL - z) * (T + 2 - z) / 4 - triangle(k - z); }

  // Can `missing` absent APs of step d around a center of z sites account for `need` rows?
  bool enough(int d, int z, ll missing, ll need) const {
    const int T = (n + d - 1) / d;
    const ll spare = T - z, a = ceil_div(spare - root_floor(spare % 2 + 4 * missing), 2);
    vector<ll> late;
    ll sum = 0;
    for (int h = z + 1; h <= T - 1 && h <= max(z, k) + missing; h++) {
      const int v = coprime_part(d, h);
      const ll D = (ll)d * h / v, x = max(0LL, d * (a - h + z));
      if (2 * x + (ll)d * h > n - 1) continue;
      const ll E = exterior(x, x + d * h), first = score(E, h - 1, v, (n + D - 1) / D, true), next = repeated(first, E, D);
      if (h <= k) sum += first + (h - z - 1) * next;
      else late.push_back(first), late.insert(late.end(), h - z - 1, next);
    }
    return sum + largest(late, missing) >= need;
  }
  // The same for a center that starts at l, with a and c places for its left and right ends.
  bool enough_at(int d, int z, int l, int a, int c, ll missing, ll need) const {
    const int R = l + d * (z - 1);
    vector<ll> late;
    ll sum = 0;
    for (int h = z + 1; h <= z - 1 + a + c && h <= max(z, k) + missing; h++) {
      const int v = coprime_part(d, h);
      const ll D = (ll)d * h / v;
      vector<ll> next;
      ll most = 0;
      for (int i = 1; i <= a; i++) {
        const int j = h + 1 - z - i;
        if (j < 1 || j > c) continue;
        const ll inside = (ll)i * j - triangle(k - z) + triangle(k - z - i) + triangle(k - z - j) - triangle(k - z - i - j);
        if (inside > missing) continue;
        const int x = l - d * i, y = R + d * j;
        const ll Q = missing - inside + triangle(k - h - 1);
        const ll left = positive(a - i - Q / (c - j + 1)), right = positive(c - j - Q / (a - i + 1));
        const ll E = exterior(x, y);
        const ll first = score(E, h - 1 + left - left / h + right - right / h, v, 1 + x / D + (n - 1 - x) / D, false);
        most = max(most, first);
        next.push_back(repeated(first, E, D));
      }
      if (next.empty()) continue;
      std::sort(next.begin(), next.end());
      next[0] = most;
      if (h <= k) sum += std::accumulate(next.begin(), next.end(), 0LL);
      else late.insert(late.end(), next.begin(), next.end());
    }
    return sum + largest(late, missing) >= need;
  }
  // The class rows that meet the center.
  ll meeting(int d, int z, int l) const {
    ll two = block[z];
    if (height[z] >= 0 && p > 0) {
      const ll H = height[z];
      ll saved = INF;
      for (int c = l; c <= l + d * (z - 1); c++) {
        ll v = 0;
        for (int j = 0; j < z; j++) v += positive(root_ceiling(4 * (p - missed[c][l + j * d]) - H * H) - H);
        saved = min(saved, v);
      }
      two = min(two, strong[z] - saved);
    }
    return min(star[z], max(two, cover(d, z)));
  }

  vector<ll> losses(int level) {
    if (level == 1) set_missed();
    vector<ll> result;
    for (int d = 2; d * (k - 1) <= n - 1; d++) {
      const int T = (n + d - 1) / d, first = max(1, 2 * k - T);
      ll best = 0;  // the most genuine rows of step d
      auto improve = [&](ll all, auto possible) {  // the least number of absent rows that is possible
        ll lo = 0, hi = all - best;
        while (lo < hi) {
          const ll middle = (lo + hi) / 2;
          if (possible(middle)) hi = middle;
          else lo = middle + 1;
        }
        best = max(best, all - hi);
      };
      for (int z = max(zmax + 1, first); z <= T; z++) best = max(best, present(T, z));
      for (int z = min(T, zmax); z >= first; z--) {
        if (level == 0) {
          const ll all = present(T, z), need = w - min(star[z], max(block[z], cover(d, z)));
          if (all > best) improve(all, [&](ll x) { return need <= 0 || enough(d, z, x, need); });
          continue;
        }
        for (int l = (n - 1 - d * (z - 1)) / 2; l >= 0; l--) {
          const int a = l / d, c = (n - 1 - l - d * (z - 1)) / d;
          const ll all = (a + 1LL) * (c + 1) - triangle(k - z);
          if (a + z < k || c + z < k || all <= best) continue;
          const ll need = w - meeting(d, z, l);
          improve(all, [&](ll x) { return need <= 0 || enough_at(d, z, l, a, c, x, need); });
        }
      }
      result.push_back(stock(T, k) - best);
    }
    return result;
  }
};

// Ordinary intervals that must be missing when a class with at least w rows has two deletions.
struct Vacancies {
  int n, k;
  ll p, w;
  ll loss = site_loss(n, k);
  map<array<ll, 5>, ll> known = {};

  // The class rows rooted at the i-th removed site of a side of x sites; the other side has y.
  ll at_site(ll x, ll y, ll l, ll i, ll absent) {
    return memo(known, {x, y, l, i, absent}, [&] {
      const ll a = x - i, t = absent + (x - l) * (y - l);
      ll best = 0;
      for (ll f = 0; f <= x - l && (l + 1) * f <= absent; f++) {
        const ll g = min(y - l, (absent - (l + 1) * f) / (l + 1 - i));
        best = max(best, loss + choose2(a) - choose2(a - f) + choose2(y) - choose2(y - g) + min(a * y, t - f - g));
      }
      return best / (k - 3);
    });
  }
  // Are fewer than `next` and at least `from` vacancies possible?
  bool open(ll from, ll next) {
    for (ll x = 0; 2 * x <= n - 1; x++) {
      const ll y = n - 1 - x, t = (x + 1) * (y + 1) - p - from;
      if (t < 0) continue;
      for (ll l = 0; l <= x; l++) {
        const ll absent = t - (x - l) * (y - l), h = min(next, from + absent);
        if (absent < 0) continue;
        if (h >= l * (l + 1)) return true;
        ll left = 0;
        for (ll u = 0; (l + 1) * u <= h; u++) {
          left += at_site(x, y, l, u, absent);
          ll right = 0;
          for (ll v = 0; (l + 1) * u + (l + 1 - u) * v <= h; v++) {
            if (v) right += at_site(y, x, l, v, absent);
            const ll count = h - (l + 1) * u - (l + 1 - u) * v;
            ll c1 = l - u, c2 = l - v, m1 = y - l, m2 = x - l;
            if (c1 > c2) swap(c1, c2), swap(m1, m2);
            const ll r = absent - c1 * m1;
            const ll other = r <= 0          ? count * absent / c1
                             : r >= c2 * m2 ? count * (m1 + m2)
                                            : (count * m1 * c2 + count * r) / c2;
            if (left + right + other >= w) return true;
          }
        }
      }
    }
    return false;
  }
  ll least(ll step) {
    const ll most = (n + 1LL) * (n + 1) / 4 - p + 1;
    if (p <= 0 || w <= 0) return 0;
    std::function<ll(ll, ll)> search = [&](ll a, ll b) {
      if (!open(a * step, min(b * step, most) - 1)) return most;
      if (a + 1 == b) return a * step;
      const ll found = search(a, (a + b) / 2);
      return found < most ? found : search((a + b) / 2, b);
    };
    return search(0, (most + step - 1) / step);
  }
};
