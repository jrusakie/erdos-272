// lem:star at orders 32 to 239: the comparison of star.tex, section "Comparison of the bounds
// at orders 32--239", computed from the text of the article. The code of checker/check/star was
// not opened before this program was finished.
//
// usage: finite [lower]
// With "lower" every threshold s_* above order 32 is reduced by one. The bounds must then fail
// at some orders, which shows that the comparison can fail.
//
// Notation of the article: N = n-1, P0 = C(N,2), q = floor(N/4). The common site is 0 on [-L,R].
// Excesses are in hundredths, so a value below 100 proves the lemma at that order.
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using ll = long long;

const int LAST = 239, SIZE = LAST + 1;
const int PRICES = 14;
const int THETA[PRICES] = {0, 8, 10, 12, 14, 15, 16, 17, 18, 20, 25, 30, 40, 50};

int gcds[SIZE + 2][SIZE + 2];
ll coprime[SIZE + 2][SIZE + 2];  // C(i,j) of the article
ll sieve[SIZE + 2];              // U(k): pairs of a k-set less a bound for its AP triples
ll missed[SIZE + 2][SIZE + 2];   // pairs t <= i < j < t+k with gcd(i,j) < t

ll choose2(ll v) { return v * (v - 1) / 2; }
ll floor_div(ll a, ll b) {
  ll q = a / b;
  return a % b && (a < 0) != (b < 0) ? q - 1 : q;
}
ll ceil_div(ll a, ll b) { return -floor_div(-a, b); }

// S(L,k) of lem:stock.
ll stock(int L, int k) {
  ll sum = 0;
  for (int j = k; j <= L; j++) sum += min(j, L + 1 - j);
  return sum;
}

// R(A,B;k): pairs 0 <= i < A, 0 <= j < B with 1+i+j >= k.
ll rectangle(int A, int B, int k) {
  ll absent = 0;
  for (int i = 0; i < A && i < k - 1; i++) absent += min(B, max(0, k - 1 - i));
  return (ll)A * B - absent;
}

bool is_prime(int p) {
  for (int q = 2; q * q <= p; q++)
    if (p % q == 0) return false;
  return p > 1;
}

// The thresholds s_* of lem:star, read from the table of the article.
int threshold(int n) {
  static const int last[] = {32,  33,  38,  40,  41,  44,  47,  48,  50,  51,  52,  54,  60,
                             66,  72,  79,  85,  93,  102, 108, 115, 123, 130, 138, 144, 152,
                             160, 168, 176, 184, 192, 200, 208, 216, 225, 234, 239};
  static const int value[] = {21, 20, 21, 22, 23, 22, 23, 21, 24, 21, 19, 18, 19,
                              20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
                              33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43};
  for (int i = 0; i < 37; i++)
    if (n <= last[i]) return value[i];
  abort();
}

// b_j: triples of a row of size j that needs two or more deletions.
ll far_row(int j) { return choose2(j - 1) - (j - 1) / 2; }

// refund(n,m,z) of large.tex, section "Sharing the one-deletion correction".
ll refund(int n, int m, ll ceiling) {
  ll total = 0;
  for (int t = 2; t < n; t++) {
    int first = max(m - 1, t + 2);
    vector<ll> best(n + 2, 0);
    for (int k = first; k + t - 1 < n; k++) {
      ll wanted = min(ceiling, choose2(k) - k / 2), excess = 0;
      if (sieve[k] < wanted) excess = max(0LL, wanted - missed[t][k]);
      best[k] = max(k > first ? best[k - 1] : 0, excess);
    }
    for (int d = 1; (first + t - 1) * d < n; d++) {
      int k = (n - 1) / d - t + 1;
      if (k >= first) total += 4LL * t * best[k];
    }
  }
  return total;
}

struct Group {
  ll least;  // least number m of missing edges in the group
  int Y, t;  // most crooked omitters, least size of an omitter
};

vector<Group> groups(int n, int s) {
  int N = n - 1;
  ll P0 = choose2(N);
  vector<ll> a(N + 2, LLONG_MAX);
  for (int j = N; j >= s; j--) a[j] = min(a[j + 1], sieve[j - 1]);
  vector<ll> ceilings = {0, far_row(N)};
  for (int i = 0; i <= 7; i++) ceilings.push_back(far_row(s) * (5 + i) / 5);
  vector<int> slopes = {1, 3 * s};
  for (int d = 2; d <= 2 * s; d += s / 5) slopes.push_back(d);

  ll most = LLONG_MAX;
  vector<ll> budget;           // H_z
  vector<vector<ll>> reduced;  // min over j of c_j(z) - d*j
  for (ll z : ceilings) {
    ll H = (ll)N * (N - 1) * (N - 2) / 6 - (ll)N * N / 4 + N + refund(n, s, z);
    auto cost = [&](int j) { return max(a[j], min(far_row(j), z)); };
    ll least = LLONG_MAX;
    for (int j = s; j <= N; j++) least = min(least, cost(j));
    most = min(most, H / least);
    budget.push_back(H);
    reduced.emplace_back();
    for (int d : slopes) {
      ll value = LLONG_MAX;
      for (int j = s; j <= N; j++) value = min(value, cost(j) - (ll)d * j);
      reduced.back().push_back(value);
    }
  }

  // low[y]: fewest missing edges with y crooked omitters, by star:missing and star:link.
  int top = min(most, (ll)3 * N);
  vector<ll> low(top + 1, 0);
  for (int y = 2; y <= top; y++) {
    ll sizes = (ll)N * y;  // S_0
    for (size_t i = 0; i < ceilings.size(); i++)
      for (size_t j = 0; j < slopes.size(); j++)
        sizes = min(sizes, floor_div(budget[i] - y * reduced[i][j], slopes[j]));
    ll best = LLONG_MAX;
    for (int b = 0; b <= N; b++)
      best = min(best, max(P0 - choose2(N - b) - b,
                           ceil_div((ll)(N - b) * y - sizes + (ll)b * (N - 2) - 3, 2)));
    low[y] = max(best, 0LL);
  }
  for (int y = 0; y <= top; y++) low[y] = max(low[y], ceil_div((ll)N * (y - N), 4));

  vector<Group> out;
  ll width = max(1, n * n / 950);
  for (ll l = 0; l <= P0; l += width) {
    ll u = min(P0, l + width - 1);
    int Y = 0, i = N;
    for (int y = 0; y <= top; y++)
      if (low[y] <= u) Y = y;
    while (i > 0 && choose2(i) > u) i--;
    int t = max(s, N - i);
    if (out.empty() || out.back().Y != Y || out.back().t != t) out.push_back({l, Y, t});
  }
  return out;
}

// Largest value of star:angular over the arms, summed over the pitches, for every order, theta
// and left arm L. "odd" leaves out the even pitches (the opposite case).
using ByLeft = vector<ll>;
vector<ByLeft> plain[2][PRICES], positive[PRICES], ordinary[2][PRICES];

void angular_sums() {
  const int M = LAST - 1;
  vector<vector<vector<int>>> F(M + 1), D, top;
  for (int w = 0; w <= M; w++) {
    F[w].resize(M - w + 1);
    for (int A = 0; A + w <= M; A++) F[w][A].assign(M - A - w + 1, 0);
  }
  D = top = F;
  for (int w = 0; w <= M; w++)
    for (int a = 0; a + w <= M; a++)
      for (int b = w; a + b <= M; b++) {
        ll usable = coprime[a][a] / 2 + coprime[b][b] / 2 + coprime[a][b] - (a >= 2) - (b >= 2) -
                    (a * b > 0);
        if (w >= 2) usable -= coprime[w - 1][b] - coprime[w - 1][w - 1] - 1;
        F[w][a][b - w] = rectangle(a + 1, b + 1 - w, 4 - w);
        D[w][a][b - w] = usable;
      }
  for (int p = 0; p < PRICES; p++) {
    int rest = 100 - THETA[p];
    for (int w = 0; w <= M; w++)
      for (int a = 0; a + w <= M; a++)
        for (int b = w; a + b <= M; b++) {
          int v = max(0, 100 * F[w][a][b - w] - rest * D[w][a][b - w]);
          if (a) v = max(v, top[w][a - 1][b - w]);
          if (b > w) v = max(v, top[w][a][b - w - 1]);
          top[w][a][b - w] = v;
        }
    for (int o = 0; o < 2; o++) plain[o][p].resize(SIZE), ordinary[o][p].resize(SIZE);
    positive[p].resize(SIZE);
    for (int n = 32; n <= LAST; n++) {
      int N = n - 1;
      for (int o = 0; o < 2; o++) {
        plain[o][p][n].assign(N + 1, 0);
        ordinary[o][p][n].assign(N + 1, LLONG_MIN);
      }
      positive[p][n].assign(N + 1, 0);
      for (int L = 0; L <= N; L++) {
        int R = N - L;
        for (int d = 1; 3 * d <= N; d++) {
          ll v = top[0][L / d][R / d];
          plain[0][p][n][L] += v;
          if (d & 1) plain[1][p][n][L] += v;
          if (R / d >= 1) positive[p][n][L] += top[1][L / d][R / d - 1];
        }
        positive[p][n][L] -= (ll)rest * (L / 2);
        for (int c = 1; c <= R; c++) {
          ll all = 0, odd = 0;
          for (int d = 1; 3 * d <= N; d++) {
            int w = (c + d - 1) / d;
            if (R / d < w) continue;
            ll v = top[w][L / d][R / d - w];
            all += v;
            if (d & 1) odd += v;
          }
          int g1 = L / 2, g2 = (c - 1) / 2, g3 = min(L, c - 1);
          all -= (ll)rest * (g1 + g2 + g3);
          odd -= (ll)rest * ((g1 + 1) / 2 + (g2 + 1) / 2 + (g3 + 1) / 2);
          ordinary[0][p][n][L] = max(ordinary[0][p][n][L], all);
          ordinary[1][p][n][L] = max(ordinary[1][p][n][L], odd);
        }
      }
    }
  }
}

void tables() {
  for (int i = 0; i <= SIZE + 1; i++)
    for (int j = 0; j <= SIZE + 1; j++) gcds[i][j] = gcd(i, j);
  for (int i = 1; i <= SIZE + 1; i++)
    for (int j = 1; j <= SIZE + 1; j++)
      coprime[i][j] = coprime[i - 1][j] + coprime[i][j - 1] - coprime[i - 1][j - 1] +
                      (gcds[i][j] == 1);
  for (int k = 0; k <= SIZE + 1; k++) {
    sieve[k] = choose2(k);
    for (int p = 2; p < k; p++)
      if (is_prime(p)) sieve[k] -= choose2((k + p - 1) / p);
  }
  for (int t = 1; t <= SIZE; t++)
    for (int k = 2; t + k - 1 <= SIZE; k++) {
      int j = t + k - 1;
      missed[t][k] = missed[t][k - 1];
      for (int i = t; i < j; i++) missed[t][k] += gcds[i][j] < t;
    }
}

int main(int argc, char** argv) {
  bool lower = argc > 1 && string(argv[1]) == "lower";
  tables();
  angular_sums();
  ll all_groups = 0, tests = 0, highest = LLONG_MIN;
  int highest_at = 0, failed = 0;
  puts("order  s_*  groups  worst excess in hundredths  at (case, ordinary omitter, L, l, Y, t)");
  for (int n = 32; n <= LAST; n++) {
    int N = n - 1, q = N / 4, s = threshold(n) - (lower && n > 32);
    vector<Group> list = groups(n, s);
    all_groups += list.size();

    // tail[p][L][b]: max over b' >= b of 100 b' - theta (C(L+b',2) - b'^2/4)
    vector<vector<vector<ll>>> tail(PRICES, vector<vector<ll>>(N + 1));
    for (int p = 0; p < PRICES; p++)
      for (int L = 0; L <= N; L++) {
        int R = N - L;
        vector<ll>& v = tail[p][L];
        v.assign(R + 1, LLONG_MIN);
        for (int b = R - 1; b >= 0; b--)
          v[b] = max(v[b + 1], 100LL * b - THETA[p] * (choose2(L + b) - (ll)b * b / 4));
      }

    ll worst = LLONG_MIN;
    string place;
    auto record = [&](ll value, int kind, bool with, int L, const Group& g) {
      tests++;
      if (value <= worst) return;
      worst = value;
      place = "(" + to_string(kind) + ", " + (with ? "yes" : "no") + ", " + to_string(L) + ", " +
              to_string(g.least) + ", " + to_string(g.Y) + ", " + to_string(g.t) + ")";
    };
    for (const Group& g : list) {
      ll wide = 0;  // Z_3
      for (int d = 3; d <= N; d++) wide += stock(1 + N / d, g.t);
      for (int L = 0; L <= N; L++) {
        int R = N - L;
        ll beta = L / 4 + R / 4 + 2 * (min(L, R) / 2);
        for (int kind = 0; kind < 4; kind++) {
          int H = kind == 0 ? N : kind == 1 ? (n + 2) / 3 : kind == 2 ? (n + 1) / 2 : R / 2;
          if (g.t > H) continue;
          ll Z = kind == 0 ? 0 : kind == 1 ? wide : wide + stock(H, g.t);
          ll m0 = max(g.least, choose2(N - H));
          ll V = kind == 2 ? choose2(L / 2 + R / 2) : 0;
          ll A = kind == 0 ? g.Y + 1 : max(N, g.Y + 1);
          int odd = kind == 2;
          if (kind || g.Y > N) {  // no ordinary omitter
            ll m = m0, best = LLONG_MAX;
            if (kind == 0) m = max(m, (ll)(N - 1) * (N - 1 - max({L, R, (n + 1) / 2})) / 2);
            for (int p = 0; p < PRICES; p++) {
              ll delta = kind == 3 ? positive[p][n][L] : plain[odd][p][n][L];
              best = min(best, 100 * (A + Z - N - 1 - q) + delta + THETA[p] * (beta - m) -
                                   (100 - 2 * THETA[p]) * V);
            }
            record(best, kind, false, L, g);
          }
          if (R >= g.t) {  // some ordinary omitter
            ll outside = max(0LL, V - (ll)(R + 1) * (R + 1) / 16), best = LLONG_MAX;
            int turn = 0;
            while (turn < R && choose2(L + turn) < m0) turn++;
            for (int p = 0; p < PRICES; p++) {
              ll gain = LLONG_MIN;
              if (turn > 0)
                gain = 100LL * (turn - 1) - THETA[p] * (m0 - (ll)(turn - 1) * (turn - 1) / 4);
              if (turn < R) gain = max(gain, tail[p][L][turn]);
              best = min(best, 100 * (A + Z - N - q) + ordinary[odd][p][n][L] + THETA[p] * beta -
                                   (100 - 2 * THETA[p]) * outside + gain);
            }
            record(best, kind, true, L, g);
          }
        }
      }
    }
    printf("%d %d %zu %lld %s\n", n, s, list.size(), worst, place.c_str());
    failed += worst >= 100;
    if (worst > highest) highest = worst, highest_at = n;
  }
  printf("%lld groups, %lld tests, largest excess %lld/100 at order %d, %d orders fail\n",
         all_groups, tests, highest, highest_at, failed);
  return lower ? failed == 0 : failed != 0;
}
