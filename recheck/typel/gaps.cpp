// The test of lemma six:holes: may H, the number of vacancies under the ordinary intervals, lie in [A,B]
// if at least p ordinary rows occur and W >= w?
//
// usage: gaps        input lines: n k G p w A B, with G = Gamma_k(n); output: 1 if possible, 0 if excluded
//
// Written from the text; whether before or after reading the author's program was not recorded. The
// names are those of the lemma. Every x <= y, l, f, g, u, v is tried.
#include <algorithm>
#include <cstdio>
#include <utility>
using namespace std;
using ll = long long;

ll choose2(ll a) { return a * (a - 1) / 2; }

bool possible(ll n, ll k, ll G, ll p, ll w, ll A, ll B) {
  for (ll x = 0; x <= (n - 1) / 2; x++) {
    const ll y = n - 1 - x, t = (x + 1) * (y + 1) - p - A;
    if (t < 0) continue;
    for (ll l = 0; l <= x; l++) {
      const ll b = t - (x - l) * (y - l);  // cells outside the square and the opposite rectangle
      if (b < 0) continue;
      const ll h = min(B, A + b);
      if (h >= l * (l + 1)) return true;
      // The weight at a root i sites from the pivot, towards the arm of length X.
      auto root = [&](ll X, ll Y, ll i) {
        const ll a = X - i;
        ll most = 0;
        for (ll f = 0; f <= X - l; f++)
          for (ll g = 0; g <= Y - l && (l + 1) * f + (l + 1 - i) * g <= b; g++) {
            const ll pairs = choose2(a) - choose2(a - f) + choose2(Y) - choose2(Y - g) + min(a * Y, t - f - g);
            most = max(most, (G + pairs) / (k - 3));
          }
        return most;
      };
      ll left[256] = {root(x, y, 0)}, right[256] = {}, count = 1;
      for (; count < l && (l + 1) * count <= h; count++) {
        left[count] = left[count - 1] + root(x, y, count);
        right[count] = right[count - 1] + root(y, x, count);
      }
      for (ll u = 0; u < count; u++)
        for (ll v = 0; v < count; v++) {
          const ll pairs = h - (l + 1) * u - (l + 1 - u) * v;  // the remaining contact pairs
          if (pairs < 0) break;
          // Greatest R + C with (l-u)R + (l-v)C <= b, R <= y-l, C <= x-l: the cheaper one first.
          ll cost = l - u, most = y - l, other_cost = l - v, other_most = x - l;
          if (other_cost < cost) swap(cost, other_cost), swap(most, other_most);
          const ll rest = b - cost * most;
          const ll marks = rest <= 0                          ? pairs * b / cost
                           : other_cost * other_most <= rest ? pairs * (most + other_most)
                                                             : (pairs * most * other_cost + pairs * rest) / other_cost;
          if (left[u] + right[v] + marks >= w) return true;
        }
    }
  }
  return false;
}

int main() {
  ll n, k, G, p, w, A, B;
  while (scanf("%lld %lld %lld %lld %lld %lld %lld", &n, &k, &G, &p, &w, &A, &B) == 7) {
    puts(possible(n, k, G, p, w, A, B) ? "1" : "0");
    fflush(stdout);
  }
}
