// The table of lem:bridge, for the orders 15 to 299, from bridge.tex.
//
// usage: thresholds FIRST LAST
//
// Up to order 151 the bound of section "Orders 15--151" is used, with every pivot. From order 152
// the bound of section "Orders 152--675" is used one order at a time; the checker groups the orders.
// "checks" counts pairs of an order and a target, "ranges" the size ranges of the shortest omitter,
// "pivots" the displacements that eq:distant leaves open.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using ll = long long;
using List = vector<ll>;
using Table = vector<List>;
const ll INF = 4e18;

ll positive(ll x) { return max(x, 0LL); }
ll choose2(ll x) { return x < 2 ? 0 : x * (x - 1) / 2; }
ll floor_div(ll a, ll b) { return a / b - (a % b && (a < 0) != (b < 0)); }
ll triangle(ll z) { return z <= 0 ? 0 : z * (z + 1) / 2; }
bool is_prime(ll p) {
  for (ll x = 2; x * x <= p; x++)
    if (p % x == 0) return false;
  return p > 1;
}
ll D3(ll j) { return j < 1 ? 0 : j * (j - 1) * (j - 2) / 6 - (j - 1) * (j - 1) / 4; }
// Slots with arms i < A, j < B and length 1 + i + j >= k.
ll R(ll A, ll B, ll k) {
  if (A <= 0 || B <= 0) return 0;
  k = max(k, 1LL);
  return A * B - triangle(k - 1) + triangle(k - 1 - A) + triangle(k - 1 - B) - triangle(k - 1 - A - B);
}
ll S(ll n, ll k) {
  ll s = 0;
  for (ll j = max(k, 1LL); j <= n; j++) s += min(j, n + 1 - j);
  return s;
}
ll V(ll n, ll r) { return r * (n - 2) - choose2(r); }
ll pairs(ll n) { return choose2(n - 1) + 3 * (n - 1) / 4; }                  // W
ll new_triples(ll i, ll j) { return i * j ? i + j - 1 - ((i + j) % 2 == 0) : 0; }  // c(i,j)

// ---- Tables that do not depend on the order

Table A;                      // coprime pairs in [1,i] x [1,j]
List phi, least_M, most_M;    // Euler's function; M_-(k) and M_+(k)
List gamma_bound;             // Gamma(g)
ll M(int i, int j) { return A[i][i] / 2 + A[j][j] / 2 + A[i][j]; }
void prepare(int N) {
  A.assign(N + 1, List(N + 1, 0));
  phi = least_M = most_M = gamma_bound = List(N + 1, 0);
  for (int i = 1; i <= N; i++)
    for (int j = 1; j <= N; j++) {
      const bool coprime = gcd(i, j) == 1;
      A[i][j] = A[i - 1][j] + A[i][j - 1] - A[i - 1][j - 1] + coprime;
      phi[i] += coprime && j < i;
    }
  for (int k = 0; k <= N; k++) {
    ll least = INF, most = 0;
    for (int i = 0; i <= k; i++) least = min(least, M(i, k - i)), most = max(most, M(i, k - i));
    least_M[k] = least;
    most_M[k] = max(most, k ? most_M[k - 1] : 0);
  }
  for (int g = 1; g <= N; g++) {
    ll incomparable = 0;
    for (int x = 1; x <= g; x++)
      for (int y = 1; y <= g; y++) incomparable += g % x == 0 && g % y == 0 && x % y && y % x;
    gamma_bound[g] = min<ll>(g - 1, incomparable);
  }
}

// ---- Paragraph "The price and shortfall": t and D_0 for omitters of size at least l

struct Price {
  ll t, shortfall;
};
Price price(ll n, ll l) {
  const ll N = n - 1, m = l - 1;
  auto U = [](ll k) {
    ll s = choose2(k);
    for (ll p = 2; p < k; p++) s -= is_prime(p) ? choose2((k + p - 1) / p) : 0;
    return s;
  };
  ll t = choose2(m), D = 0;
  for (ll k = 2; k <= N - 2; k++) {
    const ll a = max(l, k + 2);
    t = min(t, max((a - k) * U(k), (a - 1) * (a - k) - (a - 2)));
  }
  List lambda(m + 1, 0);
  for (ll g = 2; g <= m; g++) {
    ll I = 0;
    for (ll j = g; j < g + m; j++)
      for (ll i = g; i < j; i++) I += gcd(i, j) < g;
    lambda[g] = positive(t - I);
  }
  for (ll d = 1; d <= N / (m - 1); d++) {
    const ll H = N / d, b = min(m - 1, H + 1 - m), rho = H / (m - 1);
    if (b >= 2) {
      const ll p = b == m - 1 ? lambda[b] : 0;
      D += 2 * b * p * min(3LL, rho);
      for (ll j = 1; j <= b; j++) D += 2 * min(2LL, rho) * positive(*max_element(&lambda[j], &lambda[b] + 1) - p);
    }
    if (d % 2 == 0) D += m / 2 * (2 * N / d - 1);
  }
  return {t, D};
}

// ---- The bound eq:distant for every displacement w

ll Delta(ll N, ll w) {
  ll s = 0;
  for (ll d = 1; d <= N / 3; d++) {
    const ll H = N / d, r = (w + d - 1) / d;
    ll best = 0;
    for (ll j = r; j <= H; j++)
      for (ll i = 0; i + j <= H; i++)
        best = max(best, 2 * R(i + 1, j + 1 - r, 4 - r) - M(i, j) + (r >= 2 ? A[r - 1][j] - A[r - 1][r - 1] - 1 : 0));
    s += best;
  }
  return s;
}
// Entry [a][b]: the sum of (fee - c(i,j))_+ over i <= a, j <= b with 1 + i + j >= l.
Table reward_sums(ll n, ll l, ll fee) {
  Table K(n, List(n, 0));
  for (ll a = 0; a < n; a++)
    for (ll b = 0; a + b < n; b++)
      K[a][b] = (a ? K[a - 1][b] : 0) + (b ? K[a][b - 1] : 0) - (a && b ? K[a - 1][b - 1] : 0) +
                (1 + a + b >= l ? positive(fee - new_triples(a, b)) : 0);
  return K;
}
List distant(ll n, ll l, const Price& P, const List& delta) {
  const ll N = n - 1, t = P.t;
  ll base = 0;
  for (ll d = 2; d <= N / (l - 1); d++) base += S(1 + N / d, l);
  const List fees{0, t, min(t, N / 2), min(t, 2 * N / 3), min(t, 3 * N / 4)};
  vector<Table> K;
  for (ll fee : fees) K.push_back(reward_sums(n, l, fee));
  List result;
  for (ll w = 0; w < n; w++) {
    ll most = 0;
    for (ll a = 0; a < w; a++)
      for (ll b = 0; b <= N - w; b++) {
        const ll Lambda = R(a, b, l) + 2 * (a + b + 1);
        ll least = INF;
        for (size_t f = 0; f < fees.size(); f++)
          least = min(least, (t - fees[f]) * Lambda + 2 * (K[f][a][b] - D3(a + 1) - D3(b + 1)));
        most = max(most, least);
      }
    result.push_back(base + floor_div(t * (pairs(n) + delta[w]) + 2 * (D3(n) + P.shortfall) + most, 2 * t));
  }
  return result;
}

// ---- Orders 15 to 151: eq:jointprice

// The largest V(r') for which the target is proved at the pivot w.
class Fine {
  ll n, l, t, w, N, last, D;
  const Price P;
  Table common[2];  // [even pitches avoid the root][a][j]: the second bound for other pitches
  List all4, all;   // S(H+1, 4) and S(H+1, l) for each pitch
  Table omitted;    // [d][a]: slots of pitch d that miss the root, N - a sites to the right
  // Best allowance over the prices h, for each ordinary extent and parity.
  Table best[2][2];  // [some ordinary row is rooted][parity]

  ll right_slots(ll d, ll sites) const { return positive(1 + sites / d - (w + d - 1) / d); }
  static ll combine(ll d, bool avoid, ll rooted, ll missing) {
    return avoid ? (d % 2 ? max(rooted, missing) : missing) : d == 2 ? rooted : max(rooted, missing);
  }

  void common_position() {
    Table sum(2, List(last + 1, 0));
    for (ll L = 0; L <= last; L++)
      for (ll d = 2; d <= D; d++) {
        const ll rooted = R(1 + L / d, right_slots(d, N - L), 4 - (w + d - 1) / d) + omitted[d][L];
        for (int avoid = 0; avoid < 2; avoid++) sum[avoid][L] += combine(d, avoid, rooted, all[d]);
      }
    for (int avoid = 0; avoid < 2; avoid++) {
      common[avoid].assign(last + 1, List(last + 1, 0));
      for (ll a = 0; a <= last; a++)
        for (ll j = 0; a + j <= last; j++)
          common[avoid][a][j] = *max_element(&sum[avoid][a], &sum[avoid][last - j] + 1);
    }
  }
  // eq:gridreward for each number q of gaps in the ordinary union.
  List grid_reward(ll d, ll h, bool rooted) const {
    const ll H = N / d, r = (w + d - 1) / d;
    List T(H + 1, 0), B(H + 1, 0);
    for (ll k = 3; k <= H; k++)
      for (ll v = 3; v <= k; v++) T[k] += (k + 1 - v) * min(phi[v], t - h);
    for (ll q = 0; q <= H; q++)
      for (ll k = max(3LL, r); k <= H; k++)
        B[q] = max(B[q], t * S(k - r + 1, max(1LL, 4 - r)) - h * positive(least_M[k] - (rooted ? most_M[q] : 0)) -
                             positive(T[k] - T[q]));
    return B;
  }

  // The score of the ordinary rows for extents a, j when some of them are rooted.
  Table rooted_scores(ll h, ll J) const {
    auto reward = [&](ll left, ll right) {
      return positive(t - new_triples(w + left, right) - (left > 0 && right > 0 ? h : 0));
    };
    Table slots(last + 1, List(last + 1, 0));
    for (ll p = 0; p <= last; p++)
      for (ll v = 0; p + v <= last; v++)
        slots[p][v] = (p ? slots[p - 1][v] : 0) + (v ? slots[p][v - 1] : 0) - (p && v ? slots[p - 1][v - 1] : 0) +
                      (p + w + v >= 3 ? reward(p, v) : 0);
    // Savings from the nearest contacts on each side, and the slots that miss the root.
    List left(last + 1), right(last + 1), missing_root(last + 1, 0);
    for (ll a = 0; a <= last; a++) {
      ll missing = 0, least = INF;
      for (ll g = 1; g <= a; g++) {
        least = min(least, J * (a + w - 2 - gamma_bound[g]) + missing);
        if (g + w >= 3) missing += reward(g, 0);
      }
      left[a] = positive(min(least, missing));
      missing = 0, least = INF;
      for (ll v = w; v <= w + a; v++) {
        if (v > w) least = min(least, J * (w + a - 2 - gamma_bound[v]) + missing);
        if (v >= 3) missing += reward(0, v - w);
      }
      right[a] = positive(min(least, missing));
    }
    for (ll j = 0; j <= last; j++) {
      missing_root[j] = j ? missing_root[j - 1] : 0;
      for (ll u = 1; u <= w; u++)
        if (w + j - u + 1 >= l) missing_root[j] += positive(t - new_triples(w - u, j));
    }
    const ll contact = *max_element(gamma_bound.begin(), gamma_bound.begin() + w + 1);
    Table score(last + 1, List(last + 1, 0));
    for (ll a = 0; a <= last; a++)
      for (ll j = 0; a + j <= last; j++) {
        ll most = -INF;
        for (ll q = w ? 0 : j; q <= j; q++) {
          const ll b = w + q;
          ll saved = left[a] + right[q];
          if (w) saved = min(saved, J * positive(a + b - 1 - contact));
          most = max(most, slots[a][q] - h * (choose2(a) + choose2(b) + a * w) - saved);
        }
        score[a][j] = most + missing_root[j] - D3(a + w + 1) - D3(j + 1);
      }
    return score;
  }

  void with_price(ll h, ll target) {
    const ll J = t - 3 - 2 * h;
    const ll room = t * (target + 1) - 1 - (D3(n) + P.shortfall + 2 * N + h * pairs(n));
    auto record = [&](bool rooted, const vector<List>& reward, ll i, ll j, ll left, ll gaps, ll score) {
      ll sum[2] = {0, 0};
      for (ll d = 2; d <= D; d++) {
        const ll most = min(reward[d][gaps / d] + t * omitted[d][left], t * all4[d]);
        for (int avoid = 0; avoid < 2; avoid++) sum[avoid] += combine(d, avoid, most, t * all[d]);
      }
      for (int avoid = 0; avoid < 2; avoid++) {
        const ll rest = room - score - min(sum[avoid], t * common[avoid][left][j]);
        ll& entry = best[rooted][avoid][i][j];
        entry = max(entry, J ? floor_div(rest, J) : rest >= 0 ? INF : -INF);
      }
    };
    vector<List> reward[2];
    for (int rooted = 0; rooted < 2; rooted++) {
      reward[rooted].resize(D + 1);
      for (ll d = 2; d <= D; d++) reward[rooted][d] = grid_reward(d, h, rooted);
    }
    for (ll i = 0; i < max(w, 1LL); i++)
      for (ll j = 0; j <= last; j++) {
        ll slots = 0;
        for (ll u = 0; u <= i && w; u++)
          for (ll v = 0; v <= j; v++)
            if (1 + u + v >= l) slots += positive(t - new_triples(u, v));
        record(false, reward[0], i, j, 0, i + j, slots - D3(i + 1) - D3(j + 1));
      }
    const Table score = rooted_scores(h, J);
    for (ll a = 0; a <= last; a++)
      for (ll j = 0; a + j <= last; j++) record(true, reward[1], a, j, a, a + w + j, score[a][j]);
  }

 public:
  Fine(ll n, ll l, const Price& P, ll w)
      : n(n), l(l), t(P.t), w(w), N(n - 1), last(N - w), D(N / 3), P(P), all4(D + 1), all(D + 1), omitted(D + 1) {
    for (ll d = 2; d <= D; d++) {
      all4[d] = S(N / d + 1, 4), all[d] = S(N / d + 1, l);
      for (ll a = 0; a <= last; a++) omitted[d].push_back(R(w / d, right_slots(d, N - a), l - (w % d != 0)));
    }
    common_position();
  }
  ll allowance(ll target) {
    for (int avoid = 0; avoid < 2; avoid++) {
      best[0][avoid].assign(max(w, 1LL), List(last + 1, -INF));
      best[1][avoid].assign(last + 1, List(last + 1, -INF));
    }
    with_price((t - 3) / 2, target);
    for (ll c : {0, 10, 12, 15, 20, 25, 35, 48})
      if (2 * (c * t / 100) <= t - 3) with_price(c * t / 100, target);
    ll least = INF;
    for (int avoid = 0; avoid < 2; avoid++) {
      for (auto& row : best[0][avoid]) least = min(least, *min_element(row.begin(), row.end()));
      for (ll a = 0; a <= last; a++) {
        const ll* row = best[1][avoid][a].data();
        least = min(least, *min_element(row, row + last - a + 1));
      }
    }
    return least;
  }
};

// ---- Orders from 152: eq:joint with r' = l, over the displacements that eq:distant leaves open

ll joint(ll n, ll l, const Price& P, const List& far, ll target) {
  const ll N = n - 1, W = pairs(n), t = P.t, v0 = min(V(n, l), W / 2);
  ll fees[2] = {t, min(t, n)}, K[2] = {0, 0}, best = 0;
  for (int f = 0; f < 2; f++) {
    const Table sums = reward_sums(n, 1, fees[f]);
    for (ll i = 0; i < n; i++)
      for (ll j = 0; i + j < n; j++) K[f] = max(K[f], sums[i][j] - D3(i + 1) - D3(j + 1));
  }
  for (ll a = 0; a <= N; a++) {
    const ll b = N - a;
    ll others = 0;  // G_0
    for (ll d = 2; d <= N / 3; d++) {
      ll most = S(1 + N / d, l);
      for (auto [i, j] : {pair<ll, ll>(a / d, b / d), pair<ll, ll>(b / d, a / d)})
        for (ll z = 0; z <= j; z++) most = max(most, R(1 + i, 1 + j - z, 4 - z) + R(z, j - z + 1, l));
      others += most;
    }
    for (ll w = 0; w <= b; w++) {
      if (far[w] <= target) continue;
      ll Z = v0;
      for (ll k = w; k <= N; k++) {
        const ll z = min({(k + 2 - w) / 2, a + 1, b - w + 1});
        Z = max(Z, z * (k + 2 - w - z) + min(v0, floor_div(W - choose2(k), 2)));
      }
      const ll J = R(w, b - w + 1, l) + min(v0 + R(1 + a, 1 + b - w, 4 - w), Z);
      ll least = INF;
      for (int f = 0; f < 2; f++)
        least = min(least, others + floor_div(D3(n) + P.shortfall + 2 * N + K[f] + (fees[f] - 3) * v0 + (t - fees[f]) * J, t));
      best = max(best, least);
    }
  }
  return best;
}

// ---- The table

ll threshold(ll n, bool saving) {
  struct Line {
    int last, plain, saving;
  };
  for (auto [last, plain, saved] : {Line{20, 8, 8}, {24, 9, 9}, {30, 10, 10}, {54, 14, 14}, {60, 14, 15}, {64, 15, 15},
                                    {70, 15, 16}, {74, 16, 16}, {79, 16, 17}, {129, 16, 18}, {140, 17, 18},
                                    {151, 18, 18}, {249, 28, 28}, {379, 30, 30}})
    if (n <= last) return saving ? saved : plain;
  exit(2);
}

int main(int argc, char** argv) {
  if (argc != 3) return fprintf(stderr, "usage: thresholds FIRST LAST\n"), 2;
  const int first = atoi(argv[1]), last = atoi(argv[2]);
  if (first < 15 || last > 379 || first > last) return 2;
  prepare(last);
  ll checks = 0, ranges = 0, pivots = 0;
  for (ll n = first; n <= last; n++) {
    const ll N = n - 1, B = 1 + choose2(n) + N / 4;
    List delta;
    for (ll w = 0; w < n; w++) delta.push_back(Delta(N, w));
    vector<pair<ll, ll>> tests{{threshold(n, true), N}};  // least size of the omitter, rows below B(n)
    if (threshold(n, false) < threshold(n, true)) tests.push_back({threshold(n, false), 0});
    if (n >= 24 && n <= 27) tests.push_back({n == 24 ? 8 : 9, 4});
    for (auto [least, saved] : tests) {
      checks++;
      const ll target = B - saved;
      for (ll l = least, r; l <= N; l = r + 1) {  // one proof for the sizes l..r
        ranges++;
        const Price P = price(n, l);
        const List far = distant(n, l, P, delta);
        ll most = INF;
        if (n <= 151) {
          for (ll w = 0; w < n; w++)
            if (far[w] > target) pivots++, most = min(most, Fine(n, l, P, w).allowance(target));
        } else if (*max_element(far.begin(), far.end()) > target) {
          most = V(n, l) + target - joint(n, l, P, far, target);
        }
        if (most < V(n, l)) return printf("order %lld, %lld rows below B(n), size %lld: OPEN\n", n, saved, l), 1;
        for (r = l; r < N && V(n, r + 1) <= most;) r++;
      }
    }
  }
  printf("orders %d-%d: %lld checks, %lld ranges, %lld pivots, all proved\n", first, last, checks, ranges, pivots);
}
