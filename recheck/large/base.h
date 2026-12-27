// Counts of intervals, corrections on a progression and the two-list bound, for section 22 of the
// article. Written from grids.tex, prices.tex and large.tex, not from the code of the checker.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>
using std::array, std::gcd, std::lcm, std::make_pair, std::map, std::max, std::min, std::pair, std::swap, std::vector;
using ll = long long;
using wide = __int128;
const ll INF = 4e18;

template <class K, class V, class F>
const V& memo(map<K, V>& table, const K& key, F make) {
  auto it = table.find(key);
  if (it == table.end()) it = table.emplace(key, make()).first;
  return it->second;
}

inline ll root_floor(ll v) {
  assert(v >= 0);
  ll r = sqrtl((long double)v);
  while (r * r > v) r--;
  while ((r + 1) * (r + 1) <= v) r++;
  return r;
}
inline ll root_ceiling(ll v) { return v <= 0 ? 0 : root_floor(v - 1) + 1; }
inline ll choose2(ll n) { return n < 2 ? 0 : n * (n - 1) / 2; }
inline ll choose3(ll n) { return n < 3 ? 0 : n * (n - 1) * (n - 2) / 6; }
inline ll positive(ll x) { return max(x, 0LL); }
inline ll triangle(ll z) { return z <= 0 ? 0 : z * (z + 1) / 2; }
inline ll floor_div(ll a, ll b) { return a / b - (a % b && (a < 0) != (b < 0)); }
inline ll ceil_div(ll a, ll b) { return -floor_div(-a, b); }
inline int euler_phi(int n) {
  int count = 0;
  for (int i = 1; i <= n; i++) count += gcd(i, n) == 1;
  return count;
}

// ---- Intervals and genuine rows

// Intervals of length at least k in L sites.
inline ll stock(int L, int k) {
  static map<pair<int, int>, ll> table;
  if (L <= 0) return 0;
  return memo(table, {L, k}, [&] {
    ll s = 0;
    for (int j = max(k, 1); j <= L; j++) s += min(j, L + 1 - j);
    return s;
  });
}
// Pairs 0 <= i < A, 0 <= j < D with 1 + i + j >= k.
inline ll corner(ll A, ll D, ll k) {
  if (A <= 0 || D <= 0) return 0;
  return A * D - triangle(k - 1) + triangle(k - 1 - A) + triangle(k - 1 - D) - triangle(k - 1 - A - D);
}
// The most ordinary rows with lengths m..k-1.
inline ll ordinary_short(int n, int m, int k) {
  ll s = 0;
  for (int j = m; j < k; j++) s += min(j - 1, n + 1 - j);
  return s;
}
// The most genuine rows of other steps with sizes m..k-1.
inline ll through(int n, int m, int k) {
  static map<array<int, 3>, ll> table;
  return memo(table, {n, m, k}, [&] {
    ll best = 0;
    for (int t = 1; t < n; t++) {
      ll s = 0;
      for (int d = 2; d <= t; d++) {
        if (t % d) continue;
        const int H = (n + d - 1) / d;
        for (int j = max(m, t / d + 1); j < k && j <= H; j++) s += min(j - t / d, H + 1 - j);
      }
      best = max(best, s);
    }
    return best;
  });
}
// The most genuine rows of steps at least 2 and size at least k.
inline ll nonunit(int n, int k) {
  ll s = 0;
  for (int d = 2; d * (k - 1) <= n - 1; d++) s += stock((n + d - 1) / d, k);
  return s;
}
inline ll ordinary_max(int n, int m, int a) { return stock(n, a) + ordinary_short(n, m, a); }
inline ll nonunit_max(int n, int m, int a) { return min(nonunit(n, m), nonunit(n, a) + through(n, m, a)); }

// ---- The correction for distances to a progression (lem:grid)

struct Ideal {  // a divisor-closed set of divisors of g with at least two primes, as a bit mask
  unsigned mask;
  ll phi_sum;                    // sum of phi over its members other than 1
  vector<int> boundary;          // minimal divisors of the lcm outside the ideal
  vector<int> maximal;           // its maximal members
  vector<int> points;            // 0 and the divisors of the lcm
  vector<vector<int>> cover;     // for each point x and member u, the least cover C_u(x)
  vector<vector<int>> by_prime;  // for each prime left out, the number of primes p with u p in the ideal
};
struct Grid {
  vector<int> divisors, phi, primes;
  vector<Ideal> ideals;
};

using Graph = vector<unsigned>;
inline int least_cover(const Graph& adjacent, unsigned active) {
  int v = -1, degree = 0, touched = 0;
  for (unsigned t = active; t; t &= t - 1) {
    const int i = __builtin_ctz(t), d = __builtin_popcount(adjacent[i] & active);
    touched += d > 0;
    if (d > degree) degree = d, v = i;
  }
  if (degree <= 1) return touched / 2;
  const unsigned rest = active & ~(1u << v);
  return min(1 + least_cover(adjacent, rest), degree + least_cover(adjacent, rest & ~adjacent[v]));
}
// The members above divisor u, and the pairs of them with greatest common divisor u.
inline unsigned pairs_above(const vector<int>& divisors, unsigned members, int u, Graph& adjacent) {
  const int size = divisors.size();
  unsigned active = 0;
  adjacent.assign(size, 0);
  for (int r = 0; r < size; r++)
    if ((members >> r & 1) && r != u && divisors[r] % divisors[u] == 0) active |= 1u << r;
  for (int r = 0; r < size; r++)
    for (int t = 0; t < size; t++)
      if (r != t && (active >> r & 1) && (active >> t & 1) && gcd(divisors[r], divisors[t]) == divisors[u])
        adjacent[r] |= 1u << t;
  return active;
}

inline Ideal make_ideal(const Grid& G, const map<int, int>& index, const vector<unsigned>& below, unsigned mask) {
  const int size = G.divisors.size();
  auto has = [&](int i) { return mask >> i & 1; };
  Ideal I{mask, 0, {}, {}, {0}, {}, {}};
  int whole = 1;
  for (int i = 0; i < size; i++)
    if (has(i)) whole = lcm(whole, G.divisors[i]), I.phi_sum += i ? G.phi[i] : 0;
  for (int i = 0; i < size; i++) {
    if (whole % G.divisors[i] == 0) I.points.push_back(G.divisors[i]);
    if (!has(i) && whole % G.divisors[i] == 0 && (below[i] & ~mask) == 0) I.boundary.push_back(i);
    bool top = has(i);
    for (int j = i + 1; j < size; j++) top = top && !(has(j) && G.divisors[j] % G.divisors[i] == 0);
    if (top) I.maximal.push_back(i);
  }
  for (int left_out : G.primes) {
    if (!has(index.at(left_out))) continue;
    vector<int> count(size, 0);
    for (int i = 0; i < size; i++)
      for (int p : G.primes) {
        const auto product = index.find(G.divisors[i] * p);
        count[i] += has(i) && p != left_out && product != index.end() && has(product->second);
      }
    I.by_prime.push_back(count);
  }
  I.cover.assign(I.points.size(), vector<int>(size, 0));
  for (int u = 0; u < size; u++) {
    if (!has(u)) continue;
    Graph adjacent;
    const unsigned active = pairs_above(G.divisors, mask, u, adjacent);
    for (size_t x = 0; x < I.points.size(); x++) {
      unsigned forced = 0;
      for (int r = 0; r < size && x; r++)
        if ((active >> r & 1) && gcd(G.divisors[r], I.points[x]) == G.divisors[u]) forced |= 1u << r;
      I.cover[x][u] = __builtin_popcount(forced) + least_cover(adjacent, active & ~forced);
    }
  }
  return I;
}

inline const Grid& grid(int g) {
  static map<int, Grid> table;
  return memo(table, g, [&] {
    Grid G;
    map<int, int> index;
    for (int d = 1; d <= g; d++) {
      if (g % d) continue;
      index[d] = G.divisors.size();
      G.divisors.push_back(d);
      G.phi.push_back(euler_phi(d));
      if (d > 1 && G.phi.back() == d - 1) G.primes.push_back(d);
    }
    const int size = G.divisors.size();
    vector<unsigned> below(size, 0);
    for (int i = 0; i < size; i++)
      for (int j = 0; j < i; j++)
        if (G.divisors[i] % G.divisors[j] == 0) below[i] |= 1u << j;
    std::function<void(int, unsigned)> choose = [&](int i, unsigned mask) {
      if (i < size) {
        choose(i + 1, mask);
        if ((below[i] & ~mask) == 0) choose(i + 1, mask | 1u << i);
        return;
      }
      int primes = 0;
      for (int p : G.primes) primes += mask >> index[p] & 1;
      if (primes >= 2) G.ideals.push_back(make_ideal(G, index, below, mask));
    };
    choose(1, 1);
    return G;
  });
}

// For a gap g on a board of N+1 sites and witnesses of q deletions, the two bounds of lem:grid for
// each ideal: outside bounds the correction without a further site, inside the best with one.
struct Correction {
  ll outside, inside;
  unsigned mask;
};
inline vector<ll> weights(const Grid& G, int N, int q, int g) {
  vector<ll> w;
  for (int d : G.divisors) w.push_back(min(2LL * q, (ll)(N - g) * d / g));
  return w;
}
inline ll weighted(const vector<ll>& w, const vector<int>& count) {
  return std::inner_product(w.begin(), w.end(), count.begin(), 0LL);
}
inline const vector<Correction>& corrections(int N, int q, int g) {
  static map<array<int, 3>, vector<Correction>> table;
  return memo(table, {N, q, g}, [&] {
    const Grid& G = grid(g);
    const int size = G.divisors.size();
    const vector<ll> w = weights(G, N, q, g);
    vector<Correction> all;
    for (const Ideal& I : G.ideals) {
      auto has = [&](int i) { return I.mask >> i & 1; };
      ll least = weighted(w, I.cover[0]);
      for (auto& count : I.by_prime) least = min(least, weighted(w, count));
      map<int, ll> at;  // the bound for each point x
      for (size_t i = 1; i < I.points.size(); i++) {
        const int x = I.points[i];
        ll s = weighted(w, I.cover[i]);
        for (int b : I.boundary) s += x % G.divisors[b] ? q : 0;
        for (int r = 0; r < size; r++) s -= has(r) && x % G.divisors[r] ? G.phi[r] : 0;
        at[x] = s;
      }
      ll inside = INF;
      for (int top : I.maximal) {
        const int v = G.divisors[top];
        vector<int> joins;  // multiples of v that are least common multiples of members
        for (size_t i = 1; i < I.points.size(); i++) {
          const int x = I.points[i];
          int join = 1;
          for (int r = 0; r < size; r++)
            if (has(r) && x % G.divisors[r] == 0) join = lcm(join, G.divisors[r]);
          if (x % v == 0 && join == x) joins.push_back(x);
        }
        ll most = -INF;
        for (int x : joins)
          for (int y : joins)
            if (gcd(x, y) == v) most = max(most, min(at[x], at[y]));
        inside = min(inside, most);
      }
      all.push_back({q * (ll)I.boundary.size() - I.phi_sum + least, inside, I.mask});
    }
    return all;
  });
}
inline ll correction(int N, int q, int g, int reserve) {
  static map<array<int, 4>, ll> table;
  return memo(table, {N, q, g, reserve}, [&] {
    ll r = 0;
    for (auto& c : corrections(N, q, g)) r = max(r, min(c.outside + reserve, c.inside));
    return r;
  });
}
inline ll correction(int N, int q, int g) { return q == 1 ? 0 : correction(N, q, g, 0); }

// The same correction when every divisor may occur.
inline ll full_correction(int N, int q, int g) {
  static map<array<int, 3>, ll> table;
  if (g == 1) return 0;
  return memo(table, {N, q, g}, [&] {
    const Grid& G = grid(g);
    const int size = G.divisors.size();
    const vector<ll> w = weights(G, N, q, g);
    ll least = 0;
    for (int u = 0; u < size; u++) {
      Graph adjacent;
      const unsigned active = pairs_above(G.divisors, ~0u, u, adjacent);
      least += w[u] * least_cover(adjacent, active);
    }
    for (int left_out : G.primes) {
      ll s = 0;
      for (int u = 0; u < size; u++)
        for (int p : G.primes) s += p != left_out && g % (G.divisors[u] * p) == 0 ? w[u] : 0;
      least = min(least, s);
    }
    return least;
  });
}

// Corrections are computed on the smallest of these boards that holds n sites.
inline int ambient(int n) {
  for (int v : {95, 110, 130, 150, 180, 210, 245, 270, 325, 380, 450, 530, 700, 999})
    if (v >= n) return v;
  abort();
}
inline vector<ll> partial_sums_down(vector<ll> values) {
  std::sort(values.rbegin(), values.rend());
  vector<ll> sums{0};
  for (ll v : values) sums.push_back(sums.back() + v);
  return sums;
}
// Entry j: the sum of the j largest corrections at the distances from one site.
inline const vector<ll>& contact_sums(int n, int q) {
  static map<pair<int, int>, vector<ll>> table;
  const int N = ambient(n) - 1;
  return memo(table, {N, q}, [&] {
    vector<ll> values;
    for (int g = 1; g <= N; g++) {
      const ll v = g == 1 ? 0 : correction(N, q, g);
      values.push_back(v);
      if (g <= N / 2) values.push_back(v);
    }
    return partial_sums_down(values);
  });
}
// The same with the correction of eq:rough, which does not depend on the board.
inline const vector<ll>& rough_sums(int q) {
  static map<int, vector<ll>> table;
  return memo(table, q, [&] {
    vector<ll> values;
    for (int g = 1; g <= 999; g++) {
      vector<int> primes;
      for (int p = 2, rest = g; rest > 1; p++)
        if (rest % p == 0)
          for (primes.push_back(p); rest % p == 0;) rest /= p;
      ll total = 0;
      for (int b = 2; b <= g && q > 1; b++) {
        if (g % b) continue;
        int least = 0, others = 0, smaller = 0;
        for (int p : primes)
          if (b % p == 0) {
            if (!least) least = p;
            others += p != primes[0];
          }
        for (int p : primes) smaller += p < least;
        total += positive((ll)q * (smaller + 2 * others) - euler_phi(b));
      }
      values.insert(values.end(), 2, total);
    }
    return partial_sums_down(values);
  });
}

// ---- The bound F of prices.tex, paragraph "Bounding F"

struct ListTable {  // value[j]: the most that j distances from one site contribute
  vector<ll> value;
  ll at(int j) const {
    const int K = value.size() - 1;
    if (j <= K) return value[max(j, 0)];
    ll best = INF;
    for (int i = 1; i <= K; i++) best = min(best, j * value[i] / i);
    return best;
  }
};
inline const ListTable& list_table(int n, int q, int reserve, int T, int L) {
  static map<array<int, 5>, ListTable> table;
  const int N = ambient(n) - 1;
  return memo(table, {N, q, reserve, T, L}, [&] {
    const int K = q <= 3 ? 12 : 7;
    struct Choice {  // a gain that forbids some other gaps
      ll gain;
      vector<int> forbidden;
    };
    vector<ll> fixed(N + 1, 0), most(N + 1, 0);
    vector<vector<Choice>> choices(N + 1);
    vector<int> order;
    for (int g = 2; g <= N; g++) {
      fixed[g] = correction(N, q, g, reserve);
      const Grid& G = grid(g);
      ll best = 0;
      for (auto& c : corrections(N, q, g)) {
        const ll v = min(c.outside + T, c.inside);
        if (v <= 0) continue;
        best = max(best, v);
        Choice choice{v * (L - 1), {}};
        for (int t = 1; t < g; t++) {
          const auto at = std::lower_bound(G.divisors.begin(), G.divisors.end(), g / gcd(g, t));
          if (c.mask >> (at - G.divisors.begin()) & 1) choice.forbidden.push_back(t);
        }
        choices[g].push_back(choice);
      }
      most[g] = fixed[g] + (L - 1) * best;
      if (most[g] > 0) order.push_back(g);
    }
    // The 28 gaps with the largest totals are chosen exactly; the others without the exclusions.
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return most[a] > most[b]; });
    vector<int> exact(order.begin(), order.begin() + min<size_t>(28, order.size()));
    vector<ll> others(K + 1, 0);
    for (int j = 1; j <= K; j++) {
      const size_t i = exact.size() + j - 1;
      others[j] = others[j - 1] + (i < order.size() ? most[order[i]] : 0);
    }
    std::sort(exact.rbegin(), exact.rend());
    const int size = exact.size();
    map<int, int> position;
    for (int i = 0; i < size; i++) position[exact[i]] = i;
    vector<vector<pair<ll, unsigned>>> options(size);
    for (int i = 0; i < size; i++) {
      map<unsigned, ll> gain{{0, 0}};
      for (auto& c : choices[exact[i]]) {
        unsigned forbidden = 0;
        for (int x : c.forbidden)
          if (position.count(x)) forbidden |= 1u << position[x];
        gain[forbidden] = max(gain[forbidden], c.gain);
      }
      for (auto& [a, v] : gain) {
        bool dominated = false;
        for (auto& [b, w] : gain) dominated = dominated || (a != b && (b & ~a) == 0 && w >= v);
        if (!dominated) options[i].push_back({v, a});
      }
    }
    std::unordered_map<unsigned long long, vector<ll>> known;
    std::function<const vector<ll>&(int, unsigned)> best = [&](int i, unsigned forbidden) -> const vector<ll>& {
      while (i < size && (forbidden >> i & 1)) i++;
      forbidden = forbidden >> i << i;
      const unsigned long long key = (unsigned long long)i << 32 | forbidden;
      const auto it = known.find(key);
      if (it != known.end()) return it->second;
      vector<ll> r(K + 1, 0);
      if (i < size) {
        r = best(i + 1, forbidden);
        for (auto& [gain, more] : options[i]) {
          const vector<ll>& s = best(i + 1, forbidden | more);
          for (int j = 1; j <= K; j++) r[j] = max(r[j], fixed[exact[i]] + gain + s[j - 1]);
        }
      }
      return known[key] = r;
    };
    const vector<ll> chosen = best(0, 0);
    ListTable result{vector<ll>(K + 1, 0)};
    for (int j = 1; j <= K; j++)
      for (int i = 0; i <= j; i++) result.value[j] = max(result.value[j], chosen[i] + others[j - i]);
    return result;
  });
}
inline ll bound_F(int n, int q, int reserve, int T, int L, int a, int b) {
  static map<array<int, 7>, ll> table;
  if (a > b) swap(a, b);
  return memo(table, {ambient(n), q, reserve, T, L, a, b}, [&] {
    const ListTable& f = list_table(n, q, reserve, T, L);
    vector<ll> both(b + 1, 0);  // distances to the two sides
    for (int j = 0; j <= b; j++)
      for (int i = 0; i <= j; i++) both[j] = max(both[j], f.at(i) + f.at(j - i));
    vector<vector<ll>> D(a + 1, vector<ll>(b + 1, 0));
    for (int i = 1; i <= a; i++)
      for (int j = 1; j <= b; j++) D[i][j] = max(f.at(j) + D[i - 1][j], f.at(i) + D[i][j - 1]);
    return min({D[a][b], a * both[b], b * both[a]});
  });
}

// ---- The two-list bound (lem:blocks)

// Rows that miss e earlier sites and meet two disjoint lists of a and b sites. Size at least m.
struct Block {
  int e, a, b, m;
};
struct BlockValue {
  ll basic, strong, h;  // eq:basic-block, eq:block, and the size from which eq:block has slack
  bool valid;           // whether eq:block applies
};
inline BlockValue block_value(int n, int q, const Block& B) {
  if (B.a <= 0 || B.b <= 0) return {0, 0, -1, true};
  const ll a = B.a, b = B.b, e = B.e;
  const auto& sums = contact_sums(n, q);
  BlockValue r{a * b * (n - e - 2) - a * choose2(b) - b * choose2(a) + min(a * sums[b], b * sums[a]), INF, 0, false};
  if (e + a + b + B.m > n) return r;
  const int reserve = max(0, B.m - 2 - q);
  for (int L : {3, 4, 5}) {
    if (L == 3 ? B.m < 5 : B.m < 8 || q < 2) continue;
    const int T = max(0, B.m - 2 - max(q, L - 1));
    const ll room = n - e - 2 - reserve + (L - 1) * (n - e - a - b - T);
    const pair<ll, ll> value{floor_div(a * b * room + bound_F(n, q, reserve, T, L, a, b), L), n - e - floor_div(room, L)};
    if (!r.valid || value < make_pair(r.strong, r.h)) r.strong = value.first, r.h = value.second, r.valid = true;
  }
  return r;
}
inline ll best_value(const BlockValue& r) { return min(r.basic, r.strong); }

// The largest full correction, and the largest one less g - 1.
inline pair<ll, ll> full_corrections(int n, int q) {
  static map<pair<int, int>, pair<ll, ll>> table;
  const int N = ambient(n) - 1;
  return memo(table, {N, q}, [&] {
    ll r0 = 0, r1 = -INF;
    for (int g = 1; g <= N; g++) {
      const ll v = full_correction(N, q, g);
      r0 = max(r0, v), r1 = max(r1, v + 1 - g);
    }
    return make_pair(r0, r1);
  });
}
// The common saving from p ordinary rows of length at least m (eq:length-save, eq:square-save).
inline ll saving(int n, int q, const vector<pair<Block, ll>>& blocks, ll p, int m) {
  if (p <= 0) return 0;
  const auto [r0, r1] = full_corrections(n, q);
  ll highest = -INF;
  vector<ll> sizes;
  for (auto& [B, h] : blocks) {
    if (B.a <= 0 || B.b <= 0) continue;
    highest = max(highest, h);
    sizes.insert(sizes.end(), B.a == 1 && B.b == 1 ? 1 : B.a == 1 || B.b == 1 ? 2 : 3, h + r1);
  }
  if (sizes.empty()) return 0;
  const ll H = max(m - 1LL, highest + r0), w = *std::max_element(sizes.begin(), sizes.end());
  ll squares = -w * w;
  for (ll c : sizes) squares += c * c;
  ll v = 4 * p > squares ? positive(root_ceiling(4 * p - squares) - w) : 0;
  auto enough = [&] {
    ll s = 0;
    for (ll j = m; j <= H + v && s < p; j++) s += j <= H ? j : min(j, positive(H + v - j + 1));
    return s >= p;
  };
  while (!enough()) v++;
  return v;
}
// Each block by its better bound, or all by eq:block with the common saving.
inline ll block_sum(int n, int q, const vector<Block>& blocks, ll p, int m) {
  ll separate = 0, together = 0;
  bool valid = true;
  vector<pair<Block, ll>> sizes;
  for (auto& B : blocks) {
    const BlockValue r = block_value(n, q, B);
    separate += best_value(r);
    valid = valid && r.valid;
    if (r.valid) together += r.strong, sizes.push_back({B, r.h});
  }
  return valid ? min(separate, together - saving(n, q, sizes, p, m)) : separate;
}
