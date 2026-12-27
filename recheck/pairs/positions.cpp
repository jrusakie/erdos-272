// Case U with both endpoints of the pair common to all triples: which positions survive the
// counting inequalities. Written from the text (paper, Appendix A; article, pairs.tex, roots.tex,
// grids.tex) before short/pairproof.cpp was opened.
//
// usage: positions FIRST LAST [common]
//
// Every order n in the range, every pair x < Y, every pivot x+w with 0 <= w <= g = Y-x, and every
// pair of least sizes a <= b of the rows through x only and Y only are treated one by one.
// "common" also uses the saving on common rows at steps 2 and 3 (pairs.tex, "Paying for the common
// rows"), as section pairs:both of the article does.
//
// Output, one line for each position that survives: n x g w p g' t count, where p, g' and t are the
// least numbers of ordinary rows, of other genuine rows and of all genuine rows. At n = 13 the
// cases with p >= 13 are kept apart. Then one line for each order with the totals.
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using ll = long long;
const int SHIFT = 32;

// Extra weights j of the primitive pairs (u,v) in lem:rates; k = 4 is lem:double.
struct Extra {
  int u, v, j;
};
const vector<Extra> RATES[10] = {
    {}, {}, {}, {},
    {{1, 4, 1}, {1, 6, 1}, {-1, 2, 1}},
    {{-2, 3, 1}, {-1, 4, 1}, {1, 4, 1}, {1, 6, 2}, {3, 4, 1}},
    {{-2, 3, 1}, {-1, 4, 1}, {1, 6, 2}},
    {{-1, 4, 1}, {-2, 5, 1}, {1, 6, 2}, {1, 8, 1}, {1, 10, 1}, {1, 12, 1}},
    {{-1, 4, 2}, {-2, 5, 1}, {-2, 3, 1}, {1, 6, 3}, {1, 8, 2}, {1, 9, 1}, {1, 10, 2}, {1, 12, 2}},
    {{-3, 4, 2}, {-2, 7, 2}, {1, 6, 4}, {1, 8, 2}, {1, 9, 1}, {1, 10, 3}, {1, 12, 3}, {1, 14, 1}, {1, 18, 1}}};
int price(int k) { return k == 4 ? 2 : max(3, k - 3); }

// weight[k][u][v] of the pair u, v (shifted) for rows of size at least k; 0 for an AP with 0.
int weight[10][64][64];

bool ap_with_zero(int u, int v) { return u == -v || u == 2 * v || v == 2 * u; }

void weights() {
  for (int k = 4; k <= 9; k++)
    for (int u = -31; u < 32; u++)
      for (int v = -31; v < 32; v++) {
        if (!u || !v || u == v || ap_with_zero(u, v)) continue;
        int g = gcd(u, v), p = u / g, q = v / g;
        if (abs(p) > abs(q)) swap(p, q);
        if (q < 0) p = -p, q = -q;
        int& value = weight[k][u + SHIFT][v + SHIFT];
        value = 1;
        for (const Extra& e : RATES[k])
          if (e.u == p && e.v == q) value += e.j;
      }
}

// c_j(f): least v >= 0 with floor((v+2)^2/4) + j - 1 >= f.
int contact_saving(int j, int f) {
  int v = 0;
  while ((v + 2) * (v + 2) / 4 + j - 1 < f) v++;
  return v;
}

// I(g): pairs of divisors of g of which neither divides the other.
int incomparable(int g) {
  int count = 0;
  for (int i = 1; i <= g; i++)
    for (int j = i + 1; j <= g; j++) count += g % i == 0 && g % j == 0 && j % i;
  return count;
}

// Bounds for the crooked rows through 0 that miss g, on the board [-L,R] with pivot w.
struct Side {
  int L, R, g, w, beta, constant[10];
  map<ll, int> known;

  bool usable(int u, int v) const { return u && v && u != g && v != g; }

  Side(int L, int R, int g, int w) : L(L), R(R), g(g), w(w) {
    beta = L / 4 + R / 4 + 2 * (min(L, R) / 2);
    ll sum[10] = {};
    int pairs = 0;
    for (int u = -L; u <= R; u++)
      for (int v = u + 1; v <= R; v++) {
        if (!usable(u, v) || !weight[4][u + SHIFT][v + SHIFT]) continue;
        pairs++;
        for (int k = 4; k <= 9; k++) sum[k] += weight[k][u + SHIFT][v + SHIFT];
      }
    for (int k = 4; k <= 9; k++) constant[k] = sum[k] / price(k);
    constant[4] = min(constant[4], (pairs + beta) / 2);
  }

  // The bound without ordinary rows when the least size is a.
  int plain(int a) const { return *min_element(constant + 4, constant + min(a, 9) + 1); }

  // The bound when f ordinary rows contain only 0 and t contain 0 and g; -1 if this is impossible.
  int with_ordinary(int f, int t, int a) {
    if (f + t == 0) return INT_MAX;
    ll key = ((ll)f * 100000 + t) * 100 + a;
    auto it = known.find(key);
    if (it != known.end()) return it->second;
    const int k = min(a, 9);
    int best = -1;
    for (int l = -L; l <= 0; l++)
      for (int r = w; r <= R; r++) {  // the union of these rows is [l,r]
        if ((r >= g) != (t > 0)) continue;
        int absent[2] = {0, 0}, possible = 0;
        for (int s = l; s <= 0; s++)
          for (int e = w; e <= r; e++) {
            int length = e - s + 1;
            if (length < 3) continue;
            absent[e >= g]++;
            possible += e < g && length >= a;
          }
        if (possible < f || absent[1] < t) continue;
        absent[0] -= f, absent[1] -= t;
        ll sum = 0;
        vector<int> inner[2];
        for (int u = -L; u <= R; u++)
          for (int v = u + 1; v <= R; v++) {
            if (!usable(u, v)) continue;
            int value = weight[k][u + SHIFT][v + SHIFT];
            if (!value) continue;
            if (u < l || v > r) {
              sum += value;
              continue;
            }
            if (u >= 0 || v <= w) continue;
            int left = u - l + 1;  // intervals of either kind that contain u and v
            if (left * max(0, min(r, g - 1) - v + 1) > absent[0]) continue;
            if (left * max(0, r - max(v, g) + 1) > absent[1]) continue;
            inner[v >= g].push_back(value);
          }
        for (int i = 0; i < 2; i++) {
          sort(inner[i].rbegin(), inner[i].rend());
          for (int j = 0; j < (int)inner[i].size() && j < absent[i]; j++) sum += inner[i][j];
        }
        best = max(best, (int)(sum / price(k)));
      }
    return known[key] = best;
  }
};

struct Totals {
  ll places = 0, cases = 0, survivors = 0, groups = 0;
};

enum { ONLY_X, ONLY_Y, BOTH };

void position(int n, int x, int Y, int w, bool common, Totals& totals) {
  const int N = n - 1, B = 1 + n * (n - 1) / 2 + N / 4, Z = (n - 2) * (n - 3) / 2;
  const int g = Y - x, pivot = x + w;
  Side at_x(x, N - x, g, w), at_y(N - Y, Y, g, g - w);

  // slots[type][d][residue][k]: APs of step d and length at least k through the pivot's span.
  vector<vector<vector<vector<int>>>> slots(3, vector<vector<vector<int>>>(n));
  for (auto& type : slots)
    for (int d = 1; d < n; d++) type[d].assign(d, vector<int>(n + 2, 0));
  vector<int> inside_x(n + 2, 0), inside_y(n + 2, 0);  // the number q of lem:enclosure
  for (int d = 1; d <= N; d++)
    for (int s = 0; s <= N; s++)
      for (int length = 3; s + (length - 1) * d <= N; length++) {
        int e = s + (length - 1) * d;
        if (s > pivot || e < pivot) continue;
        bool has_x = x >= s && x <= e && (x - s) % d == 0, has_y = Y >= s && Y <= e && (Y - s) % d == 0;
        if (!has_x && !has_y) continue;
        int type = has_x && has_y ? BOTH : has_x ? ONLY_X : ONLY_Y;
        slots[type][d][s % d][length]++;
        if (d == 1 && type == ONLY_Y && s > x + 1 && e < N) inside_y[length]++;
        if (d == 1 && type == ONLY_X && s > 0 && e < Y - 1) inside_x[length]++;
      }
  for (int k = n; k >= 0; k--) {
    for (auto& type : slots)
      for (int d = 1; d < n; d++)
        for (auto& row : type[d]) row[k] += row[k + 1];
    inside_x[k] += inside_x[k + 1], inside_y[k] += inside_y[k + 1];
  }

  // saving[t]: crooked rows through both sites are at most n-2 less this when t rows are ordinary.
  const int J = slots[BOTH][1][0][3];
  vector<int> saving(J + 1, 0);
  for (int t = 1; t <= J; t++) {
    int best = INT_MAX;
    for (int i = 0; i <= x; i++)
      for (int j = 0; j <= N - Y; j++)
        if ((1 + i) * (1 + j) >= t) best = min(best, i + j);
    saving[t] = max(0, g - 1 - 2 * incomparable(g)) + best;
  }
  for (int d = 2; common && d <= 3; d++)
    if (g % d == 0 && g >= 2 * d)
      for (int& value : saving) value = max(value, x / d + (N - Y) / d);

  int least_p[2] = {INT_MAX, INT_MAX}, least_g[2] = {INT_MAX, INT_MAX}, least_t[2] = {INT_MAX, INT_MAX};
  ll count[2] = {0, 0};
  auto contacts = [&](int k) { return (k - 1) * (n - 3) - (k - 1) * (k - 2) / 2; };
  totals.places++;
  for (int a = 4; a <= N; a++)
    for (int b = a; b <= N; b++) {
      totals.cases++;
      const int P = slots[ONLY_X][1][0][a], Q = slots[ONLY_Y][1][0][b];
      int others = 0;  // genuine rows of step at least two: one residue class for each step
      for (int d = 2; d <= N; d++) {
        int most = 0;
        for (int r = 0; r < d; r++)
          most = max(most, slots[ONLY_X][d][r][a] + slots[ONLY_Y][d][r][b] + slots[BOTH][d][r][3]);
        others += most;
      }
      const int with_h = (Z + at_x.beta + 2 * Q - inside_y[b]) / 2;  // bounds C_x + h
      const int with_f = (Z + at_y.beta + 2 * P - inside_x[a]) / 2;  // bounds C_Y + f
      const int plain_x = at_x.plain(a), plain_y = at_y.plain(b);
      vector<int> bound_x(P + 1), bound_y(Q + 1);
      int most_x = INT_MIN, most_y = INT_MIN;  // largest f + C_x and h + C_Y
      for (int f = 0; f <= P; f++) {
        bound_x[f] = min(plain_x, contacts(b) - contact_saving(b - 1, f));
        most_x = max(most_x, f + bound_x[f]);
      }
      for (int h = 0; h <= Q; h++) {
        bound_y[h] = min(plain_y, contacts(a) - contact_saving(a - 1, h));
        most_y = max(most_y, h + bound_y[h]);
      }
      for (int t = 0; t <= J; t++) {
        const int need = B + 1 - N - others - t + saving[t];  // needed for f + h + C_x + C_Y
        if (most_x + most_y < need) continue;
        vector<int> fine_y(Q + 1, INT_MIN);
        int fine_most = INT_MIN;
        for (int h = 0; h <= Q; h++) {
          if (h + bound_y[h] + most_x < need) continue;
          int value = min(bound_y[h], at_y.with_ordinary(h, t, b));
          if (value < 0) continue;
          fine_y[h] = value;
          fine_most = max(fine_most, h + value);
        }
        if (fine_most == INT_MIN) continue;
        for (int f = 0; f <= P; f++) {
          if (f + bound_x[f] + fine_most < need) continue;
          int fine_x = min(bound_x[f], at_x.with_ordinary(f, t, a));
          if (fine_x < 0 || f + fine_x + fine_most < need) continue;
          for (int h = 0; h <= Q; h++) {
            if (fine_y[h] == INT_MIN) continue;
            int C_x = min(fine_x, with_h - h), C_y = min(fine_y[h], with_f - f);
            if (C_x < 0 || C_y < 0 || f + h + C_x + C_y < need) continue;
            int p = f + h + t, all = max(p, B + 1 - N - C_x - C_y + saving[t]);
            int apart = n == 13 && p >= 13;
            totals.survivors++, count[apart]++;
            least_p[apart] = min(least_p[apart], p);
            least_g[apart] = min(least_g[apart], all - p);
            least_t[apart] = min(least_t[apart], all);
          }
        }
      }
    }
  for (int i = 0; i < 2; i++)
    if (count[i]) {
      totals.groups++;
      printf("%d %d %d %d %d %d %d %lld\n", n, x, g, w, least_p[i], least_g[i], least_t[i], count[i]);
    }
}

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  weights();
  for (int n = atoi(argv[1]); n <= atoi(argv[2]); n++) {
    Totals totals;
    for (int x = 0; x < n - 1; x++)
      for (int Y = x + 1; Y < n; Y++)
        for (int w = 0; w <= Y - x; w++) position(n, x, Y, w, argc > 3, totals);
    printf("order %d placements %lld cases %lld survivors %lld groups %lld\n", n, totals.places,
           totals.cases, totals.survivors, totals.groups);
    fflush(stdout);
  }
}
