// Lemma three:center of the article (three/links.tex): the rows of size at most three have exactly
// one common site h. Then |F| <= B(n). This program closes the orders 44 <= n <= 299.
//
// usage: centre N LARGEST [LESS]
//
// LARGEST is the largest size s of a shortest row missing h, one below the threshold of lem:star.
// LESS lowers the target by that amount; then groups should stay open.
//
// Written from the text, but after the author's links.rs had been read, so it is less independent than
// empty.cpp. Taken from the article: three:edge, three:marks, three:reserved, eq three:om,
// three:contact, three:shift, three:missing and three:test, and the savings per pair of lem:grid. The
// numbers o and y of ordinary and crooked rows that miss h are tried one by one; the author's program
// works with the ends of their ranges. Every order is treated separately, also from 240 on, where the
// article uses 87 groups of orders.
//
// Translate h to 0. The board is [-L,R] and w >= 0 is the pivot. For each s, L, w and each list of
// contact pairs (rho slots) there are two quick tests with gross counts. What is left ("detailed") is
// tested for every extent [-a,b] of the ordinary rows through h. Below 97 there are three more
// tools: weights of sites, two links that do not meet (rho = 4) or a fork and an edge (rho = 3), and
// bisection of the range of o (n <= 51). At 28 <= n <= 43 this is not enough at every order.
//
// Columns: detailed groups; extents; calculations of site weights; groups left open.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using ll = int64_t;
using Set = unsigned __int128;  // sites, moved by L
using Interval = pair<int, int>;
const ll FAR = 1ll << 40;

int n, N;   // N = n - 1
ll target;  // M = B(n) + 1
int most_repeats;
ll detailed, extents, weights, still_open;

ll choose2(ll x) { return x * (x - 1) / 2; }
ll stock(int m, int k) {  // S(m,k)
  ll sum = 0;
  for (int j = max(k, 1); j <= m; j++) sum += min(j, m + 1 - j);
  return sum;
}
ll half_down(ll x) { return x >= 0 ? x / 2 : -((-x + 1) / 2); }
int discount(int r, ll f) {  // D_r(f) = max(0, ceil(sqrt(4(f-r+1)_+)) - 2)
  const ll square = 4 * f - 4 * r + 4;
  if (square <= 0) return 0;
  ll root = (ll)sqrtl((long double)square);
  while (root * root >= square) root--;
  while (root * root < square) root++;
  return max(0ll, (long long)root - 2);
}
ll contact_saving(ll f) { return max(0, discount(2, f) - 1); }  // three:contact

int size(Set x) { return __builtin_popcountll(uint64_t(x)) + __builtin_popcountll(uint64_t(x >> 64)); }
int low(Set x) {
  const uint64_t first = x;
  return first ? __builtin_ctzll(first) : 64 + __builtin_ctzll(uint64_t(x >> 64));
}
Set bit(int i) { return Set(1) << i; }
bool is_ap(Set x) {
  if (!x) return false;
  const Set rest = x & (x - 1);
  if (!rest) return true;
  return (rest & (x << (low(rest) - low(x)))) == rest;
}
bool ap_with_zero(int x, int y) { return x + y == 0 || 2 * x == y || 2 * y == x; }

// The uniform saving b for two sites, reserve s-3 (lem:grid).
int pair_saving(int s) {
  if (n > 64) return 0;
  const int correction = n >= 37 ? 4 : s < 8 ? 1 : s < 14 ? 2 : 3;
  return max(0, s - 3 - correction);
}
// H(d) of three:marks, the largest value on boards with at most 96 sites.
int mark_correction(int d) {
  switch (d) {
    case 6: case 12: case 18: case 24: return 3;
    case 10: case 20: case 36: case 42: return 1;
    case 30: return 7;
  }
  return 0;
}
// I(d): pairs of divisors of d of which neither divides the other.
int incomparable(int d) {
  int count = 0;
  for (int i = 2; i < d; i++)
    for (int j = i + 1; j < d; j++) count += d % i == 0 && d % j == 0 && j % i != 0;
  return count;
}

// psi(a,j) and Psi(a,b) of the article
ll balanced(int a, ll j) { return a * choose2(j / a) + (j % a) * (j / a); }
ll balanced_inverse(int a, ll b) {
  ll j = 0;
  while (balanced(a, j + 1) <= b) j++;
  return j;
}

// ---- One group: s, L, w and a list of contact pairs ---------------------------------------------------

struct Extent {
  int a, b;
  ll H, J, shifted;  // bounds on W, on 2W-(4-k)t, and on 2W-(4-k)t+2o-2O
  ll F, F4;          // intervals through 0 in the extent, with at least k and at least 4 sites
};

struct Group {
  int s, b, L, R, w;
  int slots, k;     // rho and k of the table of contact pairs
  ll V, O;          // V_0(s); intervals missing 0
  ll F, G;          // intervals through 0; rows of steps d >= 2
  ll G4;            // the same with at least four sites through 0
  ll Y0, K;
  ll triples;       // triples set aside in the matching case, at most s
  ll pairs;         // rows of size two, at most s, only for n >= 52
  ll link_cap;      // bound on the number t of links
  const vector<vector<ll>>* edges;  // three:edge, [y][j]
  vector<int> degree;               // [x], for x > 0 and n <= 51
  map<pair<int, int>, ll> known_links;

  ll crooked_omitters(ll o) const {  // Y(o), three:om
    return Y0 - max(0ll, (long long)discount(1, max<ll>(0, o - K)) - b);
  }
  // If two sites are paired with 0, then y <= n-3.
  ll pairs_with(ll y) const { return pairs ? (y <= n - 3 ? s : 1) : 0; }

  ll rooted(int a, int c, int least) const {  // intervals [-i,j] through 0 and w, i <= a, j <= c
    ll count = 0;
    for (int i = 0; i <= a; i++) count += max(0, c - max(w, least - 1 - i) + 1);
    return count;
  }

  // "Links and ordinary intervals": t for at least o ordinary and y crooked omitters.
  ll interval_links(int o, int y) {
    if (o <= 0) return choose2(N);
    auto [it, fresh] = known_links.try_emplace({o, y}, 0);
    if (!fresh) return it->second;
    ll best = 0;
    for (int x = 0; x < w; x++)
      for (int j = w - x; x + j <= R; j++) {  // the intersection of the omitters is [x+1,x+j]
        const int right = R - j;
        ll count = 0;
        for (int i = 1; i <= x + 1; i++) count += max(0, R - max(x + j, i + s - 1) + 1);
        if (count < o) continue;
        ll incident = (*edges)[y][j];
        if (n <= 51) {
          ll sum = 0;
          for (int i = x + 1; i <= x + j; i++) sum += degree[i];
          incident = min(incident, sum);
        }
        best = max(best, incident + (ll)x * (right - x) - max(0, o - 1 - right));
      }
    return it->second = best;
  }

  ll weighted_crooked(ll o0, ll f0) const;                                       // B_0
  pair<ll, ll> joint_links(ll o0, ll f0, ll y0, ll twice_crooked) const;  // bounds on y and on t
  bool open(ll from, ll to, vector<Extent> list);
  vector<Extent> all_extents(const vector<ll>& off) const;
};

// "Weighted contacts": a bound B_0 on twice the crooked rows through 0 less the crooked triples, if at
// least o0 ordinary rows miss 0 and at least f0 contain it.
ll Group::weighted_crooked(ll o0, ll f0) const {
  weights++;
  vector<Set> omitters, rows;
  for (int i = -L; i <= w; i++) {
    Set x = 0;
    for (int j = i; j <= R; j++) {
      x |= bit(j + L);
      if (j < w) continue;
      if (i <= 0 && j - i + 1 >= k) rows.push_back(x);
      if (i > 0 && j - i + 1 >= s) omitters.push_back(x);
    }
  }
  const ll may_miss_omitters = (ll)omitters.size() - o0, may_miss_rows = (ll)rows.size() - f0;
  auto meets_enough = [](Set row, const vector<Set>& list, ll may_miss) {
    ll missed = 0;
    for (Set x : list)
      if (!is_ap(row & x) && ++missed > may_miss) return false;
    return true;
  };
  vector<Set> marked(n);  // E_x
  for (int d = 1; d <= N / 2; d++)
    for (int i = 0; i * d <= L; i++)
      for (int j = 0; j * d <= R; j++) {
        if (i + j < 2) continue;
        Set Q = 0, extra = 0;
        for (int t = -i; t <= j; t++) Q |= bit(t * d + L);
        for (int z = -L; z <= R; z++) {
          if (Q & bit(z + L)) continue;
          const Set row = Q | bit(z + L);
          if (is_ap(row) || min(z, -i * d) > w || max(z, j * d) < w) continue;
          if (meets_enough(row, omitters, may_miss_omitters) && meets_enough(row, rows, may_miss_rows))
            extra |= bit(z + L);
        }
        if (extra)
          for (int t = -i; t <= j; t++) marked[t * d + L] |= extra;
      }
  vector<pair<int, int>> value;  // (|E_x| + H(|x|), x), increasing
  for (int x = -L; x <= R; x++)
    if (x) value.push_back({size(marked[x + L]) + mark_correction(abs(x)), x});
  sort(value.begin(), value.end());
  vector<int> contact;  // the s largest values, increasing
  for (size_t i = value.size() - s; i < value.size(); i++) contact.push_back(value[i].first);
  int left = 0, right = 0;  // a shortest omitter has a site on each side of w
  for (const auto& [v, x] : value) {
    if (x <= w) left = max(left, v);
    if (x >= w) right = max(right, v);
  }
  contact[0] = min(contact[0], min(left, right));
  auto price = [&](int i, int v) { return (ll)min(2 * (n - 2 - i), n - 2 - i + v); };
  ll bound = 0;
  for (int i = 0; i < s; i++) bound += price(i, contact[i]);
  if (o0 > 0) {  // or take the contacts in one of the ordinary omitters
    vector<ll> sums;
    for (int i = 1; i <= w; i++)
      for (int j = max(w, i + s - 1); j <= R; j++) {
        ll sum = 0;
        int position = 0;
        for (const auto& [v, x] : value)
          if (x >= i && x <= j) sum += price(position++, v);
        sums.push_back(sum);
      }
    sort(sums.rbegin(), sums.rend());
    bound = min(bound, sums[o0 - 1]);
  }
  return bound;
}

// "Feasible links": two disjoint links (four slots), or a fork and an edge off its centre (three slots).
// Returns the largest feasible y and a bound on t.
pair<ll, ll> Group::joint_links(ll o0, ll f0, ll y0, ll twice_crooked) const {
  vector<Interval> omitters;
  for (int i = 1; i <= w; i++)
    for (int j = max(w, i + s - 1); j <= R; j++) omitters.push_back({i, j});
  const int count = omitters.size(), words = count / 64 + 1;
  vector<vector<uint64_t>> through(n, vector<uint64_t>(words));  // [site]: omitters through it
  for (int t = 0; t < count; t++)
    for (int x = omitters[t].first; x <= omitters[t].second; x++) through[x + L][t / 64] |= 1ull << (t % 64);
  // Bound for the crooked omitters through one contact pair, with forced ordinary omitters.
  vector<vector<ll>> price(n, vector<ll>(n));
  for (int a = 0; a < n; a++)
    for (int c = a + 1; c < n; c++) {
      ll both = 0;
      for (int t = 0; t < words; t++) both += __builtin_popcountll(through[a][t] & through[c][t]);
      const ll forced = o0 - count + both;
      ll p = N - 2 - b;
      if (forced > 0) {
        const ll extent = max(c - L, w) - min(a - L, w) + 1 + discount(1, forced);
        p = min(p, N - extent + min(2 * incomparable(c - a), most_repeats));
      }
      price[a][c] = price[c][a] = max<ll>(0, p);
    }
  struct Segment {
    int step, residue;
    Set sites;
    bool root;  // contains 0
  };
  vector<Segment> nonunit;
  vector<Set> rows;  // ordinary rows through 0
  for (int d = 1; d <= N / (k - 1); d++)
    for (int i = -L; i <= w; i++) {
      Set x = 0;
      int terms = 0;
      for (int j = i; j <= R; j += d) {
        x |= bit(j + L);
        terms++;
        const bool root = x >> L & 1;
        if (j < w || terms < (root ? k : s)) continue;
        if (d > 1) nonunit.push_back({d, ((i % d) + d) % d, x, root});
        else if (root) rows.push_back(x);
      }
    }
  auto crooked = [&](int a, int c) { return !ap_with_zero(a - L, c - L); };
  // Links that are possible alone.
  const ll all_rows = rooted(L, R, k);
  vector<pair<int, int>> links;
  for (int a = 0; a < n; a++)
    for (int c = a + 1; c < n; c++) {
      if (a == L || c == L || max(0, c - L) < w) continue;
      ll touched = 0;
      for (int t = 0; t < words; t++) touched += __builtin_popcountll(through[a][t] | through[c][t]);
      if (touched < o0) continue;
      if (crooked(a, c)) {  // no row through 0 contains both ends
        const int i = max(0, L - a), j = max(w, c - L);
        ll lost = 0;
        for (int q = i; q <= L; q++) lost += max(0, R - max(j, k - 1 - q) + 1);
        if (all_rows - lost < f0) continue;
      }
      links.push_back({a, c});
    }
  // The joint test: every omitter contains one of the pairs, no row through 0 a crooked link.
  auto feasible = [&](const vector<pair<int, int>>& contacts, const vector<pair<int, int>>& chosen, ll y) {
    if (y < y0) return false;
    ll touched = 0;
    for (int t = 0; t < words; t++) {
      uint64_t any = 0;
      for (auto [a, c] : contacts) any |= through[a][t] & through[c][t];
      touched += __builtin_popcountll(any);
    }
    if (touched < o0) return false;
    vector<Set> needed, forbidden;
    for (auto [a, c] : contacts) needed.push_back(bit(a) | bit(c));
    for (auto [a, c] : chosen)
      if (crooked(a, c)) forbidden.push_back(bit(a) | bit(c));
    auto contains = [](Set x, const vector<Set>& list) {
      return any_of(list.begin(), list.end(), [&](Set m) { return (x & m) == m; });
    };
    ll f = 0, g = 0;
    for (Set x : rows) f += !contains(x, forbidden);
    if (f < f0) return false;
    int residues[128] = {}, step = 0;
    auto close = [&] {
      g += *max_element(residues, residues + 128);
      fill(residues, residues + 128, 0);
    };
    for (const auto& x : nonunit) {
      if (x.step != step) close(), step = x.step;
      if (x.root ? !contains(x.sites, forbidden) : contains(x.sites, needed)) residues[x.residue]++;
    }
    close();
    const ll by_weight = (twice_crooked + (k == 3 ? choose2(N) : 0)) / 2;
    return f + touched + g + y + (k - 3) * s + min(V - contact_saving(f), by_weight) >= target;
  };
  ll most = -1;
  if (slots == 4) {
    const ll D = N - 2 - b;
    auto slot = [&](int a, int c, int excluded) { return max<ll>(0, min(price[a][c], D - excluded)); };
    for (size_t i = 0; i < links.size(); i++)
      for (size_t j = 0; j < i; j++) {
        const int e[2] = {links[i].first, links[i].second}, g[2] = {links[j].first, links[j].second};
        if (e[0] == g[0] || e[0] == g[1] || e[1] == g[0] || e[1] == g[1]) continue;
        ll y = FAR;  // a preferred end of each link
        for (int p = 0; p < 2; p++)
          for (int q = 0; q < 2; q++)
            y = min(y, slot(e[p], g[q], 0) + slot(e[p], g[1 - q], 1) + slot(e[1 - p], g[q], 1) +
                           slot(e[1 - p], g[1 - q], 2));
        if (y > most && feasible({{e[0], g[0]}, {e[0], g[1]}, {e[1], g[0]}, {e[1], g[1]}}, {links[i], links[j]}, y))
          most = y;
      }
    return {most, FAR};
  }
  ll most_links = -1;
  vector<vector<int>> neighbours(n);
  for (auto [a, c] : links) neighbours[a].push_back(c), neighbours[c].push_back(a);
  for (int x = 0; x < n; x++) {
    if (neighbours[x].size() < 2) continue;
    vector<array<int, 3>> forks;  // by decreasing price of the pair of its ends
    for (int y : neighbours[x])
      for (int z : neighbours[x])
        if (y < z) forks.push_back({(int)price[y][z], y, z});
    sort(forks.rbegin(), forks.rend());
    ll edges_off = 0;
    for (auto [a, c] : links) {
      if (a == x || c == x) continue;
      for (auto [p, y, z] : forks) {
        const ll sum = price[x][a] + price[x][c] + p;
        if (sum < y0) break;
        if (!feasible({{x, a}, {x, c}, {y, z}}, {{a, c}, {x, y}, {x, z}}, sum)) continue;
        edges_off++;
        most = max(most, sum);
        break;
      }
    }
    if (!edges_off) continue;
    int run = 0, longest = (n + 1) / 2;  // d_x: the neighbours of x lie in an AP missing 0 and x
    for (int q = 0; q < n; q++) longest = max(longest, run = q == L || q == x ? 0 : run + 1);
    most_links = max(most_links, edges_off + min<ll>(longest, neighbours[x].size()));
  }
  return {most, most_links};
}

// H, J and J' for every extent [-a,b] of the ordinary rows through 0. off[d]: rows of step d on lines
// that miss 0.
vector<Extent> Group::all_extents(const vector<ll>& off) const {
  struct Step {
    int d, l, r;
    vector<ll> best[3];  // [i(r+1)+j] for H, J, J'
  };
  vector<Step> steps;
  for (int d = 2; d <= N / (k - 1); d++) {
    Step t = {d, L / d, R / d, {}};
    const int l = t.l, r = t.r, from = (w + d - 1) / d, width = r + 1, cells = (l + 1) * width;
    auto at = [&](int i, int j) { return i * width + j; };
    ll away = 0;  // rows missing 0 on the line of 0
    for (int i = 1; i <= w / d; i++) away += max(0, r - max(from, s - 1 + i) + 1);
    for (int kind = 0; kind < 3; kind++) {
      // Q: rows through 0 in [-i,j], where kinds 1 and 2 count those with four or more sites twice.
      // P: the pairs that are reserved, primitive and not in AP with 0.
      vector<ll> Q(cells), P(cells), right(r + 1), left(l + 1), across(cells);
      for (int i = 0; i <= l; i++)
        for (int j = 0; j <= r; j++) {
          ll q = i ? Q[at(i - 1, j)] : 0;
          q += max(0, j - max(from, k - 1 - i) + 1);
          if (kind) q += max(0, j - max(from, 3 - i) + 1);
          Q[at(i, j)] = q;
        }
      for (int j = 3; j <= r; j++) {
        right[j] = right[j - 1];
        for (int x = 1; x < j; x++) {
          const bool nested = kind == 2 && x * d < w && w < j * d && (j - x) * d - 1 >= s;
          right[j] += gcd(x, j) == 1 && !nested && j != 2;
        }
      }
      for (int j = 3; j <= l; j++) {
        left[j] = left[j - 1];
        for (int x = 1; x < j; x++) left[j] += gcd(x, j) == 1;
      }
      for (int i = 1; i <= l; i++)
        for (int j = 1; j <= r; j++)
          across[at(i, j)] = across[at(i - 1, j)] + across[at(i, j - 1)] - across[at(i - 1, j - 1)] +
                             (gcd(i, j) == 1 && i * j > 1);
      for (int i = 0; i <= l; i++)
        for (int j = 0; j <= r; j++) P[at(i, j)] = right[j] + left[i] + across[at(i, j)];
      // Greatest Q less the new reservations P - P(intersection), over all unions of rows, in four
      // cases: inside the extent, beyond it on the right, on the left, on both sides.
      vector<ll> in(cells, -FAR), beyond_right(cells, -FAR), beyond_left(cells, -FAR), both(cells, -FAR);
      vector<ll> later((l + 2) * (width + 1), -FAR);
      for (int i = 0; i <= l; i++)
        for (int j = 0; j <= r; j++) {
          ll v = Q[at(i, j)];
          if (i) v = max(v, in[at(i - 1, j)]);
          if (j) v = max(v, in[at(i, j - 1)]);
          in[at(i, j)] = v;
        }
      for (int i = 0; i <= l; i++) {
        ll most = -FAR;
        for (int j = r; j >= 0; j--) {
          if (most > -FAR) beyond_right[at(i, j)] = most + P[at(i, j)];
          if (i) beyond_right[at(i, j)] = max(beyond_right[at(i, j)], beyond_right[at(i - 1, j)]);
          most = max(most, Q[at(i, j)] - P[at(i, j)]);
        }
      }
      for (int j = 0; j <= r; j++) {
        ll most = -FAR;
        for (int i = l; i >= 0; i--) {
          if (most > -FAR) beyond_left[at(i, j)] = most + P[at(i, j)];
          if (j) beyond_left[at(i, j)] = max(beyond_left[at(i, j)], beyond_left[at(i, j - 1)]);
          most = max(most, Q[at(i, j)] - P[at(i, j)]);
        }
      }
      for (int i = l; i >= 0; i--)
        for (int j = r; j >= 0; j--) {
          const ll inner = later[(i + 1) * (width + 1) + j + 1];
          if (inner > -FAR) both[at(i, j)] = inner + P[at(i, j)];
          later[i * (width + 1) + j] = max({Q[at(i, j)] - P[at(i, j)], later[(i + 1) * (width + 1) + j],
                                            later[i * (width + 1) + j + 1]});
        }
      const int times = kind ? 2 : 1;
      t.best[kind].resize(cells);
      for (int q = 0; q < cells; q++)
        t.best[kind][q] =
            max(max({in[q], beyond_right[q], beyond_left[q], both[q]}) + times * away, times * off[d]);
    }
    steps.push_back(t);
  }
  vector<int> nested(R + 2);  // pairs i, j reserved around a possible ordinary omitter
  for (int j = w + 1; j <= R; j++)
    for (int i = 1; i < w; i++) nested[j] += j - i - 1 >= s && j != 2 * i;
  auto aps_with_zero = [](int x, int y) { return x / 2 + y / 2 + min(x, y); };
  vector<Extent> list;
  for (int a = 0; a <= L; a++)
    for (int c = 0; c <= R; c++) {
      if ((a || c) && c < w) continue;
      const ll f = a || c ? rooted(a, c, k) : 0, f4 = a || c ? rooted(a, c, 4) : 0;
      ll g[3] = {};
      for (const auto& t : steps)
        for (int kind = 0; kind < 3; kind++) g[kind] += t.best[kind][a / t.d * (t.r + 1) + c / t.d];
      const ll free = choose2(N) - choose2(a + c) - aps_with_zero(L, R) + aps_with_zero(a, c);
      ll exceptions = 0;  // rows with a single deficient pair, outside the extent
      for (int d = 1; 4 * d <= N; d++) {
        auto side = [&](int all, int x) {
          return (4 * d <= all && 4 * d > x) || (6 * d <= all && 6 * d > x);
        };
        exceptions += side(L, a) + side(R, c);
        if (2 * d <= L && 2 * d <= R) exceptions += !(2 * d <= a && d <= c) + !(d <= a && 2 * d <= c);
      }
      const ll occupied = n <= 39 && (a || c) ? max(0, max(a + w, c) - 5) : 0;
      ll around = 0;
      for (int j = max(w, c) + 1; j <= R; j++) around += nested[j];
      list.push_back({a, c, min(free + f + g[0], V + f + G - max(occupied, contact_saving(f))),
                      free + exceptions + f + f4 + g[1], free + exceptions + f + f4 + g[2] - around, f, f4});
    }
  extents += list.size();
  return list;
}

// Can `from` <= o <= `to` occur? The lower bounds on o, f and y are improved in turn.
bool Group::open(ll from, ll to, vector<Extent> list) {
  ll twice_crooked = FAR, o0 = from, f0 = 0, y0 = 0;
  ll most_y = FAR, most_t = FAR;
  for (int round = 0; round < 8; round++) {
    ll least_o = FAR, least_f = FAR, least_y = FAR;
    vector<Extent> kept;
    for (const auto& e : list) {
      bool possible = false;
      const ll J = min(e.J, twice_crooked + e.F + e.F4 + G + G4);
      for (ll o = to; o >= o0; o--) {
        const ll genuine = min(J + 2 * o, e.shifted + 2 * O);
        const ll first = max<ll>(0, target - pairs - e.H - o - triples), last = crooked_omitters(o);
        if (first > last) break;
        for (ll y = max(first, y0); y <= min(last, most_y); y++) {
          const ll m = target - pairs_with(y);
          if (m - y > e.H + o + triples) continue;
          ll t = min({link_cap, most_t, (*edges)[y][s]});
          if (2 * (m - y) > (k - 2) * t + genuine) continue;
          if (slots != 4) t = min(t, interval_links(o, y));
          if (2 * (m - y) > (k - 2) * t + genuine) continue;
          const ll twice_fg = 2 * (m - y - o) - (k - 2) * t - twice_crooked;
          if (2 * (e.F + G) < twice_fg) continue;
          // Lower bounds on f: from the contact slots, from the weights, from three:missing.
          ll f = 0;
          const ll need = m - V - G - o - y - triples;
          while (f <= e.F && f - contact_saving(f) < need) f++;
          f = max(f, -half_down(-twice_fg) - G);
          ll missing = e.F;
          for (int turn = 0; turn < 3; turn++) {
            ll crossing = 0;  // exceptions with both units paid by one of the missing intervals
            for (int d = 1; d <= max(e.a, e.b); d++)
              for (auto [x, z] : {pair(2 * d, d), pair(d, 2 * d)}) {
                if (x > e.a || z > e.b) continue;
                ll around = 0;
                for (int i = x; i <= e.a; i++) around += max(0, e.b - max({w, z, k - 1 - i}) + 1);
                crossing += around <= missing;
              }
            missing = min(missing, e.J + 2 * o + (k - 2) * t - 2 * (m - y) + crossing);
          }
          f = max(f, e.F - missing);
          if (f > e.F) continue;
          possible = true;
          least_o = min(least_o, o), least_f = min(least_f, f), least_y = min(least_y, y);
        }
      }
      if (possible) kept.push_back(e);
    }
    list = kept;
    if (list.empty()) return false;
    if (n > 96 || (round && least_o == o0 && least_f == f0 && least_y == y0)) break;
    o0 = least_o, f0 = least_f, y0 = least_y;
    twice_crooked = min(twice_crooked, weighted_crooked(o0, f0));
    if ((slots == 4 && n <= 60) || (slots == 3 && n <= 51)) {
      const auto [y, t] = joint_links(o0, f0, y0, twice_crooked);
      most_y = min(most_y, y);
      if (slots == 3) most_t = min(most_t, t);
      if (most_y < y0) return false;
    }
  }
  if (n >= 52 || o0 >= to) return true;
  const ll middle = (o0 + to) / 2;
  return open(o0, middle, list) || open(middle + 1, to, list);
}

// ---- All groups of one order ---------------------------------------------------------------------------

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  n = atoi(argv[1]), N = n - 1;
  const int largest = atoi(argv[2]);
  if (n < 28 || n > 299 || largest < 4 || largest > n - 3) return 2;
  target = 2 + choose2(n) + (n - 1) / 4 - (argc > 3 ? atoi(argv[3]) : 0);
  most_repeats = n <= 39 ? 4 : 1000;
  for (int s = 4; s <= largest; s++) {
    Group x;
    x.s = s;
    x.b = pair_saving(s);
    x.V = (ll)s * (n - 2) - choose2(s);
    const int D = N - 2 - x.b;
    // three:edge for 0 <= z <= y crooked omitters
    vector<vector<ll>> edges(4 * D - 3, vector<ll>(N + 1));
    for (int z = 0; z <= 4 * D - 4; z++) {
      ll best = -FAR;
      for (int j = 1; j <= N; j++) {
        const ll square = (ll)z * z + 4ll * z * j * (j - 1) * D;
        ll root = (ll)sqrtl((long double)square);
        while (root * root > square) root--;
        while ((root + 1) * (root + 1) <= square) root++;
        best = max(best, (ll)j * (N - 1 - z) + (z + root) / 2);
        edges[z][j] = min(choose2(N) - choose2(N - j), j + best);
        if (z) edges[z][j] = min(edges[z][j], edges[z - 1][j]);
      }
    }
    x.edges = &edges;
    // No four-cycle: common neighbours of the sites of a shortest omitter.
    ll no_cycle = 0;
    for (ll i = 0; i <= choose2(s) && balanced(s, 2 * i) <= choose2(s); i++)
      no_cycle = max(no_cycle, i + balanced_inverse(N - s, choose2(s) - balanced(s, 2 * i)));
    no_cycle = min(no_cycle, balanced_inverse(N, choose2(N)) / 2);
    for (int L = 0; L <= N; L++) {
      const int R = N - L;
      x.L = L, x.R = R;
      vector<ll> off(N + 1);  // a longest line of step d that misses 0
      for (int d = 2; d <= N / 2; d++) {
        int length = 0;
        for (int c = 0; c < d; c++)
          if ((L - c) % d) length = max(length, (N - c) / d + 1);
        off[d] = stock(length, s);
      }
      // For n <= 51 the neighbours of x lie in an AP that misses 0 and x.
      x.degree.assign(R + 2, 0);
      ll all_degrees = 0, cover_degrees = 0;
      if (n <= 51) {
        vector<int> degrees;
        for (int v = -L; v <= R; v++) {
          if (!v) continue;
          int run = 0, longest = (n + 1) / 2;
          for (int q = -L; q <= R; q++) longest = max(longest, run = q == 0 || q == v ? 0 : run + 1);
          degrees.push_back(longest);
          if (v > 0) x.degree[v] = longest;
        }
        sort(degrees.rbegin(), degrees.rend());
        for (size_t i = 0; i < degrees.size(); i++) {
          all_degrees += degrees[i];
          if ((int)i < s) cover_degrees += degrees[i];
        }
      }
      for (int w = 0; w <= R; w++) {
        if (w == 0 && L > R) continue;  // reflection
        x.w = w;
        x.O = 0;
        for (int i = 1; i <= w; i++) x.O += max(0, R - max(w, i + s - 1) + 1);
        // Rows of steps d >= 2 with at least `least` sites through 0, one line for each step.
        auto gross = [&](int least) {
          ll sum = 0;
          for (int d = 2; d <= N / (least - 1); d++) {
            const int l = L / d, r = R / d, from = (w + d - 1) / d;
            ll count = 0;
            for (int i = 0; i <= l; i++) count += max(0, r - max(from, least - 1 - i) + 1);
            for (int i = 1; i <= w / d; i++) count += max(0, r - max(from, s - 1 + i) + 1);
            sum += max(count, off[d]);
          }
          return sum;
        };
        x.G4 = gross(4);
        for (int slots = 2; slots <= 4; slots++) {
          x.slots = slots;
          const int k = x.k = slots == 4 ? 4 : 3;
          x.G = k == 4 ? x.G4 : gross(3);
          x.F = x.rooted(L, R, k);
          x.Y0 = (ll)slots * D - 2 * (slots - 2);
          x.K = (slots - 1) * ((x.b + 2) * (x.b + 2) / 4);
          x.triples = k == 4 ? s : 0;
          x.pairs = slots == 2 && n >= 52 ? s : 0;
          const ll most = x.crooked_omitters(x.O);
          if (x.pairs + x.triples + x.O + most + x.V + x.F - contact_saving(x.F) + x.G < target) continue;
          x.link_cap = slots == 4 ? s : slots == 3 ? no_cycle : choose2(N);
          if (n <= 51) x.link_cap = min({x.link_cap, all_degrees / 2, cover_degrees});
          // Second quick test: extents of total length p, all of 0..N.
          const ll exceptions = L / 4 + R / 4 + 2 * min(L / 2, R / 2);
          bool left = false;
          for (int p = 0; p <= N && !left; p++) {
            if (p && p < w) continue;
            const int q = p - w + 2, arm = min(q / 2, min(L + 1, R - w + 1));
            const ll f = p ? min(x.F, (ll)arm * (q - arm)) : 0;
            const ll free = choose2(N) - choose2(p);
            const ll H = f + x.G + min(x.V - contact_saving(f), free), J = 2 * (f + x.G) + free + exceptions;
            for (ll y = max<ll>(0, target - x.pairs - H - x.O - x.triples); y <= most && !left; y++) {
              const ll m = target - x.pairs_with(y);
              left = m - y <= H + x.O + x.triples &&
                     2 * (m - y) <= (k - 2) * min(x.link_cap, edges[y][s]) + J + 2 * x.O;
            }
          }
          if (!left) continue;
          detailed++;
          x.known_links.clear();
          if (!x.open(0, x.O, x.all_extents(off))) continue;
          still_open++;
          printf("open: s %d L %d w %d slots %d\n", s, L, w, slots);
        }
      }
    }
  }
  printf("order %d sizes 4..%d detailed %lld extents %lld weights %lld open %lld\n", n, largest,
         (long long)detailed, (long long)extents, (long long)weights, (long long)still_open);
  return still_open ? 1 : 0;
}
