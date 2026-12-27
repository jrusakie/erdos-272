// The numbers U_d(n,k,u) of lemma six:pitch: the greatest profit of the rows of step d on one line, if
// each covered interval of at least k terms earns u and each pair of endpoints costs the triples charged
// to it.
//
// usage: gains [brute]       input lines: T k u d; output: the values for 1, ..., T terms on the line
//
// Written from the text; whether before or after reading the author's program was not recorded. The
// covered intervals [-i,j] around the common site 0 form a downset. The recurrence of the article finds
// the best one; "brute" goes through all downsets instead (T <= 9). All 30 phases are tried.
#include <algorithm>
#include <cstdio>
#include <functional>
#include <numeric>
#include <vector>
using namespace std;
using ll = long long;

int smallest_prime(int n) {
  int p = 2;
  while (n % p) p++;
  return p;
}
int largest_prime(int n) {
  int largest = 1;
  for (int p = 2; p <= n; p++)
    for (; n % p == 0; n /= p) largest = p;
  return largest;
}

// Triples with ends i and i+a that are charged at step d, if the common residue is `phase`.
ll cost(int i, int a, int d, int phase) {
  ll sum = 0;
  for (int y = 1; y < a; y++) {
    const int g = gcd(y, a);
    if (a / g < 3) continue;
    if (g > 1) {
      const int f = smallest_prime(g);
      if (f < largest_prime(d) || f > 5 || (i - phase) % f == 0) continue;
    }
    sum++;
  }
  return sum;
}

int main(int argc, char**) {
  const bool brute = argc > 1;
  const ll none = -(1ll << 60);
  int T, k, d, known_T = 0, known_d = 0;
  ll u;
  vector<vector<ll>> table[30];  // [i+T][a]
  while (scanf("%d %d %lld %d", &T, &k, &u, &d) == 4) {
    if (T != known_T || d != known_d)
      for (int phase = 0; phase < 30; phase++) {
        table[phase].assign(2 * T + 1, vector<ll>(T + 1));
        for (int i = -T; i <= T; i++)
          for (int a = 0; a < T && i + a <= T; a++) table[phase][i + T][a] = cost(i, a, d, phase);
      }
    known_T = T, known_d = d;
    vector<ll> best(T + 1);
    for (const auto& w : table) {
      auto value = [&](int i, int j) { return (i + j + 1 >= k ? u : 0) - w[-i + T][i + j]; };
      vector<ll> left(T), right(T);  // the two arms: all pairs on one side of 0, and the intervals from 0
      ll left_cost = 0, right_cost = 0;
      for (int a = 0; a < T; a++) {
        for (int h = 1; h <= a; h++) left_cost += w[-a + T][h], right_cost += w[a - h + T][h];
        left[a] = u * max(0, a + 2 - k) - left_cost;
        right[a] = u * max(0, a + 2 - k) - right_cost;
      }
      for (int b = 0; b < T; b++) {
        vector<ll> F(b + 1);  // F[t]: the rows 1..a have at least t cells each
        for (int a = 0; a + b < T; a++) {
          if (brute) {
            function<void(int, int, ll)> choose = [&](int i, int longest, ll sum) {
              if (i > a) {
                best[a + b + 1] = max(best[a + b + 1], left[a] + right[b] + sum);
                return;
              }
              choose(i + 1, 0, sum);
              for (int j = 1; j <= longest; j++) choose(i + 1, j, sum += value(i, j));
            };
            choose(1, b, 0);
            continue;
          }
          if (a) {
            vector<ll> row(b + 1);
            for (int j = 1; j <= b; j++) row[j] = row[j - 1] + value(a, j);
            ll most = none;
            for (int t = b; t >= 0; t--) F[t] = most = max(most, F[t] + row[t]);
          }
          best[a + b + 1] = max(best[a + b + 1], left[a] + right[b] + F[0]);
        }
      }
    }
    for (int i = 1; i <= T; i++) printf("%lld ", best[i] = max(best[i], best[i - 1]));
    puts("");
  }
}
