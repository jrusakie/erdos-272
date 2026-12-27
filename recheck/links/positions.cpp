// Case T with one common site h of all triples, orders 13 to 27: which positions survive the
// counting inequalities. Written from the text (paper, Appendix B) before short/linkproof.cpp was
// opened, and later corrected in the same place as that program: a neighbour j of v satisfies
// max(h,v,j) >= h+w, not only max(v,j) >= h+w.
//
// usage: positions FIRST LAST
//
// A position is (n, h, w, s, rho): order, common site, pivot h+w, least size of a row without h,
// number of lists. Output, one line for each survivor: n h w s rho p g' t m, where p, g', t are lower
// bounds for the ordinary rows, the other genuine rows and all genuine rows, and m for all rows.
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using ll = long long;

ll choose2(ll x) { return x < 2 ? 0 : x * (x - 1) / 2; }
ll grid(ll v) { return (v + 2) * (v + 2) / 4; }

// d_j(r) = least d >= 0 with floor((d+2)^2/4) + j - 1 >= r.
ll saving(int j, ll r) {
  ll d = 0;
  while (grid(d) + j - 1 < r) d++;
  return d;
}

// psi(a,b): the least sum of C(j_i,2) over a nonnegative integers with sum b.
ll psi(ll a, ll b) {
  if (a == 0) return b == 0 ? 0 : LLONG_MAX / 4;
  ll q = b / a, r = b % a;
  return (a - r) * choose2(q) + r * choose2(q + 1);
}

// Psi(a,c): the largest b with psi(a,b) <= c.
ll Psi(ll a, ll c) {
  if (c < 0) return -1;
  if (a == 0) return 0;
  ll lo = 0, hi = 1;
  while (psi(a, hi) <= c) hi *= 2;
  while (hi - lo > 1) {
    ll middle = (lo + hi) / 2;
    (psi(a, middle) <= c ? lo : hi) = middle;
  }
  return lo;
}

// I(r): pairs of divisors of r of which neither divides the other.
int incomparable(int r) {
  int count = 0;
  for (int i = 1; i <= r; i++)
    for (int j = i + 1; j <= r; j++) count += r % i == 0 && r % j == 0 && j % i;
  return count;
}

bool crooked_with_zero(int u, int v) { return !(u == -v || u == 2 * v || v == 2 * u); }

// APs with x sites on the left (0..i), y on the right (from..j) and at least k sites with the root.
ll segments(int i, int j, int from, int k) {
  ll count = 0;
  for (int x = 0; x <= i; x++)
    for (int y = from; y <= j; y++) count += 1 + x + y >= k;
  return count;
}

struct Position {
  int n, h, w, s, rho;
};

// T(y) of the appendix for y = 0..most: the largest number of links.
vector<ll> link_bounds(const Position& q, vector<int> degree, ll D, ll most) {
  const int N = q.n - 1, s = q.s;
  sort(degree.rbegin(), degree.rend());
  ll start = accumulate(degree.begin(), degree.end(), 0LL) / 2, plain = 0, ordered = 0;
  for (int i = 0; i < s; i++) {
    plain += degree[i];
    ordered += min(degree[i], N - s + i);
  }
  start = min({start, plain, choose2(N) - choose2(N - s)});
  if (q.n > 20) start = min(start, ordered);
  if (q.rho == 3) {  // no cycle of length four
    ll most_links = 0;
    for (ll i = 0; i <= choose2(s); i++) {
      ll rest = choose2(s) - psi(s, 2 * i);
      if (rest >= 0) most_links = max(most_links, i + Psi(N - s, rest));
    }
    start = min({start, Psi(N, choose2(N)) / 2, most_links});
  }
  if (q.rho == 4) start = min<ll>(start, s);
  vector<ll> T(most + 1);
  T[0] = start;
  for (ll z = 1; z <= most; z++) {
    auto degrees = [&](int sites) {  // the sum of the degrees at so many sites
      ll best = 0;
      for (ll a = 0; a <= sites; a++) {
        ll shared = a ? min(z * a, Psi(z, D * choose2(a))) : 0;
        best = max(best, sites - a + a * (N - 1 - z) + shared);
      }
      return best;
    };
    T[z] = min({T[z - 1], degrees(s), degrees(N) / 2});
  }
  return T;
}

bool survives(const Position& q, const vector<int>& degree, ll floors[3], ll& m, ll& states) {
  const int n = q.n, w = q.w, s = q.s, rho = q.rho, N = n - 1, L = q.h, R = N - q.h, pivot = q.h + w;
  const int k = rho == 4 ? 4 : 3, u = rho == 2;
  m = choose2(n) + (n + 3) / 4 + 1 - u - (ll)(k - 3) * s;

  // Omitters: Y(o) bounds the crooked ones when o are ordinary.
  const int b = s - 4 - (s >= 8) - (s >= 14);
  const ll D = N - 2 - b, K = (rho - 1) * grid(b);
  auto Y = [&](ll o) { return rho * D - 2 * (rho - 2) - (n < 20) - max(0LL, saving(1, o - K) - b); };
  const vector<ll> T = link_bounds(q, degree, D, max(0LL, Y(0)));

  // Genuine omitters by step, on the line of h and on the best other line.
  const int steps = N / (k - 1);
  vector<ll> same(N + 1, 0), other(N + 1, 0);
  for (int d = 1; d <= steps; d++)
    for (int r = 0; r < d; r++) {
      const bool root = (L - r) % d == 0;
      ll count = 0;
      for (int a = r; a <= pivot; a += d)
        for (int e = a + (s - 1) * d; e <= N; e += d) count += e >= pivot && !(root && a <= L && L <= e);
      if (root) same[d] = count;
      else other[d] = max(other[d], count);
    }
  const ll O = same[1];
  ll wide_omitters = 0, G = 0;
  for (int d = 2; d <= steps; d++) {
    wide_omitters += max(same[d], other[d]);
    G += max(other[d], same[d] + segments(L / d, R / d, (w + d - 1) / d, k));
  }
  const ll V = (ll)s * (n - 2) - choose2(s);

  bool any = false;
  floors[0] = floors[1] = floors[2] = LLONG_MAX;
  vector<pair<int, int>> extents = {{-1, -1}};  // the first one: no ordinary row through h
  for (int a = 0; a <= L; a++)
    for (int c = w; c <= R; c++)
      if (1 + a + c >= k) extents.push_back({a, c});
  for (auto [left, right] : extents) {
    const bool none = left < 0;
    const int alpha = none ? 0 : left, beta = none ? 0 : right;
    const ll F = none ? 0 : segments(alpha, beta, w, k), F4 = none ? 0 : segments(alpha, beta, w, 4);
    auto outside = [&](int i, int j) { return i < -alpha || j > beta || i > beta || j < -alpha; };  // i < j
    ll D0 = 0;
    for (int i = -L; i <= R; i++)
      for (int j = i + 1; j <= R; j++) D0 += i && j && crooked_with_zero(i, j) && outside(i, j);

    // Exceptions with one deficient pair. absent: intervals that must be missing for a crossing one.
    ll e = 0;
    for (int d = 1; 4 * d <= max(L, R); d++) {
      e += 4 * d <= R && (4 * d > beta || (6 * d <= R && 6 * d > beta));
      e += 4 * d <= L && (4 * d > alpha || (6 * d <= L && 6 * d > alpha));
    }
    vector<ll> absent;
    for (int d = 1; 2 * d <= min(L, R); d++)
      for (auto [l, r] : {pair<int, int>{2 * d, d}, {d, 2 * d}}) {
        e++;
        if (!none && l <= alpha && r <= beta) absent.push_back((ll)(alpha - l + 1) * max(0, beta - max(w, r) + 1));
      }

    ll H = D0 + F, J = D0 + F4 + e;
    for (int d = 2; d <= steps; d++) {
      const int from = (w + d - 1) / d;
      ll one = max(other[d], same[d]), two = 2 * one;
      for (int i = 0; i <= L / d; i++)
        for (int j = from; j <= R / d; j++) {
          if (1 + i + j < k) continue;
          ll P = 0;
          for (int x = -i; x <= j; x++)
            for (int y = x + 1; y <= j; y++)
              P += x && y && gcd(x, y) == 1 && crooked_with_zero(x, y) && outside(x * d, y * d);
          const ll f = segments(i, j, from, k), f4 = segments(i, j, from, 4);
          one = max(one, f + same[d] - P);
          two = max(two, f + f4 + 2 * same[d] - P);
        }
      H += one, J += two;
    }

    // C(f): crooked rows through h, by their contacts with a shortest omitter.
    vector<ll> contact;
    for (int x = -L; x <= R; x++) {
      if (!x) continue;
      const int arm = x > 0 ? beta : alpha;
      ll value = n - 2;
      if (!none && abs(x) <= arm) value = min<ll>(value, n - 1 - arm + 2 * incomparable(abs(x)));
      contact.push_back(value);
    }
    sort(contact.rbegin(), contact.rend());
    ll C_star = 0;
    for (int i = 0; i < s; i++) C_star += min<ll>(contact[s - 1 - i], n - 2 - i);
    vector<ll> C(F + 1);
    for (ll f = 0; f <= F; f++) C[f] = min(C_star, V - max(0LL, saving(2, f) - 1));

    for (ll o = O; o >= 0; o--) {
      const ll top = Y(o), bottom = max(0LL, n + 1 - u - o - wide_omitters);
      for (ll y = top; y >= bottom; y--) {
        states++;
        const ll z = m - o - y + (n > 20 && u && y == top);
        if (z > H) break;  // z grows as y falls
        ll f = max({0LL, z - G - C_star, 2 * z - J - (4 - k) * T[y]});
        if (f > F) continue;
        if (n > 20) {
          const ll paid = count_if(absent.begin(), absent.end(), [&](ll x) { return x > F - f; });
          f = max(f, 2 * z - (J - paid) - (4 - k) * T[y]);
        }
        while (f <= F && f + C[f] + G < z) f++;
        if (f > F) continue;
        any = true;
        floors[0] = min(floors[0], o + f);
        floors[1] = min(floors[1], max(0LL, z - F - C[F]));
        floors[2] = min(floors[2], max(o + f, z + o - C[f]));
      }
    }
  }
  return any;
}

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  for (int n = atoi(argv[1]); n <= atoi(argv[2]); n++) {
    const int N = n - 1;
    ll positions = 0, survivors = 0, states = 0;
    for (int h = 0; h <= N; h++)
      for (int w = 0; w <= N - h; w++) {
        if (w == 0 && 2 * h >= n) continue;  // reflection
        vector<int> degree;                  // at each site v, the largest number of neighbours
        for (int v = 0; v <= N; v++) {
          if (v == h) continue;
          int best = 0;
          for (int d = 1; d <= N; d++)
            for (int a = 0; a <= N; a++) {
              int count = 0;
              for (int j = a; j <= N && j != h && j != v; j += d) count += max({h, v, j}) >= h + w;
              best = max(best, count);
            }
          degree.push_back(best);
        }
        for (int rho = 2; rho <= (n < 20 ? 2 : n < 24 ? 3 : 4); rho++) {
          vector<int> allowed = degree;
          if (rho == 2) *min_element(allowed.begin(), allowed.end()) = N - 1;  // the site x
          for (int s = rho == 4 ? 5 : 4; s <= n - 3; s++) {
            positions++;
            ll floors[3], m;
            if (!survives({n, h, w, s, rho}, allowed, floors, m, states)) continue;
            survivors++;
            printf("%d %d %d %d %d %lld %lld %lld %lld\n", n, h, w, s, rho, floors[0], floors[1], floors[2], m);
          }
        }
      }
    printf("order %d positions %lld survivors %lld states %lld\n", n, positions, survivors, states);
    fflush(stdout);
  }
}
