// A search for counterexamples to five counting steps, among real legal families on small boards.
//
// usage: search TEST [control]
//
//   one, two, nested, missing   three/links.tex: the bounds three:one, three:two, three:shift and
//                               three:missing for rows through a common site h
//   group         pairs.tex, lemma pairs:gap: rows with the same nearest sites x, z on both sides
//                 of the ordinary omitters, at most 1 + D(x,z)
//   assigned      roots.tex, lemma lem:enclosure: ordinary omitters plus rows assigned to an
//                 absent interval, at most |D| + |Q| - q
//   nested-units  three/links.tex: units paid by nested intervals, at most two per absent interval
//   marks         three/links.tex, lemma three:marks, without the term H(d)
//   radial        three/thresholds.tex, lemma three:radial: rows left unpaid, at most E
//
// Simulated annealing over legal families maximises (left side) - (right side). A positive margin
// would refute the step. Boards have 6 to 15 sites, so margins <= 0 are evidence for the argument
// and not a proof; they say nothing about the computations of the article at 28..299.
// With "control" a term that the proof needs is removed. Where the control gives no positive
// margin the search does not test that term.
//
// Columns: largest margin over families with at least 0, 1, 2, 4 rows that use the step.
#include <algorithm>
#include <array>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Row = uint32_t;
using Family = vector<Row>;

const int NONE = -1000;  // the test does not apply to this family
int n, N, h, second, L, R, control;
string test;
int size_min;  // 3 or 4: the parameter k of three/links.tex
int active;    // rows of the last family that use the step under test
vector<char> is_ap;
vector<Row> pool;

int size(Row x) { return __builtin_popcount(x); }
int low(Row x) { return __builtin_ctz(x); }
int high(Row x) { return 31 - __builtin_clz(x); }
int step(Row x) { return size(x) < 2 ? 0 : low(x & (x - 1)) - low(x); }
bool has(Row x, int i) { return x >> i & 1; }
Row interval(int a, int b) { return b < a ? 0 : ((2u << b) - 1) & ~((1u << a) - 1); }
int choose2(int v) { return v * (v - 1) / 2; }

// R(A,B;k): pairs 0 <= i < A, 0 <= j < B with 1+i+j >= k.
int rectangle(int A, int B, int k) {
  int sum = 0;
  for (int i = 0; i < A; i++)
    for (int j = 0; j < B; j++) sum += 1 + i + j >= k;
  return sum;
}

// Do u, v, 0 form an AP?
bool ap_with_zero(int u, int v) { return u == -v || u == 2 * v || v == 2 * u; }

// Is the pair u, v deficient in x with respect to r: all three in x, their AP hull not?
bool deficient(Row x, int r, int u, int v) {
  if (u == r || v == r || u == v || !has(x, u) || !has(x, v)) return false;
  int a = min({r, u, v}), b = max({r, u, v}), g = gcd(gcd(u - a, v - a), r - a);
  for (int i = a; i <= b; i += g)
    if (!has(x, i)) return true;
  return false;
}

// The four bounds of three/links.tex with common pivot h + w. Sites are measured from h.
int links(const Family& F, int w) {
  const int k = size_min;
  const bool one = test == "one", shift = test == "nested", missing = test == "missing";
  int s = 99;
  for (Row x : F)
    if (!has(x, h)) s = min(s, size(x));
  active = 0;
  int C = 0, f = 0, g = 0, o = 0, t = 0, a = 0, b = 0;
  array<int, 32> line, left{}, right{};  // by pitch: residue class, extent of rooted rows
  line.fill(-1);
  for (Row x : F) {
    bool rooted = has(x, h);
    t += rooted && size(x) == 3;
    if (size(x) < 3 || (rooted && size(x) < k)) continue;
    if (!is_ap[x]) {
      C += rooted;
    } else if (int d = step(x); d == 1) {
      if (rooted) f++, a = max(a, h - low(x)), b = max(b, high(x) - h);
      else o++;
    } else {
      g++;
      line[d] = low(x) % d;
      if (rooted) left[d] = max(left[d], (h - low(x)) / d), right[d] = max(right[d], (high(x) - h) / d);
    }
  }
  const int W = C + f + g;
  if (one || test == "two") active = C;

  // Segments through 0 and w of length at least m in [-i,j], at pitch d.
  auto segments = [&](int i, int j, int d, int m) {
    int q = 0;
    for (int p = 0; p <= i; p++)
      for (int e = 0; e <= j; e++) q += p + e + 1 >= m && e * d >= w;
    return q;
  };
  const bool any = f > 0;
  const int F_k = any ? segments(a, b, 1, k) : 0, F_4 = any ? segments(a, b, 1, 4) : 0;
  int O = 0;
  for (int p = 1; p <= min(R, w); p++)
    for (int e = max(w, p + s - 1); e <= R; e++) O++;

  static char reserved[64][64];
  memset(reserved, 0, sizeof reserved);
  auto mark = [&](int u, int v) { reserved[min(u, v) + 32][max(u, v) + 32] = 1; };
  auto marked = [&](int u, int v) { return reserved[min(u, v) + 32][max(u, v) + 32] == 1; };
  auto in_union = [&](int u, int v) { return any && min(u, v) >= -a && max(u, v) <= b; };
  auto nested = [&](int i, int j) { return j - i - 1 >= s && j != 2 * i; };
  for (int u = -L; u <= R; u++)
    for (int v = u + 1; v <= R; v++)
      if (u && v && (ap_with_zero(u, v) || in_union(u, v))) mark(u, v);
  if (shift) {
    for (int i = 1; i < w; i++)
      for (int j = max(w, b) + 1; j <= R; j++)
        if (nested(i, j)) mark(i, j);
    for (Row x : F)
      if (has(x, h) && !is_ap[x] && size(x) >= k) {
        bool uses = false;
        for (int i = 1; i < w; i++)
          for (int j = max(w, b) + 1; j <= R; j++)
            uses |= nested(i, j) && deficient(x, h, h + i, h + j);
        active += uses;
      }
  }

  int S = 0;  // the sums over d > 1
  for (int d = 2; d <= N; d++) {
    if (line[d] < 0) continue;
    const bool root_line = line[d] == h % d;
    int O_d = 0, F_d = 0, F_d4 = 0;
    for (int p = line[d]; p < n; p += d)
      for (int e = p + (s - 1) * d; e < n; e += d)
        O_d += p <= h + w && e >= h + w && !(root_line && p <= h && e >= h);
    if (root_line && (left[d] || right[d])) {
      F_d = segments(left[d], right[d], d, k);
      F_d4 = segments(left[d], right[d], d, 4);
      for (int u = -left[d]; u <= right[d]; u++)
        for (int v = u + 1; v <= right[d]; v++)
          if (u && v && gcd(abs(u), abs(v)) == 1) mark(d * u, d * v);
    }
    S += one ? F_d + O_d : F_d + F_d4 + 2 * O_d;
  }
  int Q = 0;
  for (int u = -L; u <= R; u++)
    for (int v = u + 1; v <= R; v++) Q += u && v && marked(u, v);
  const int Z = choose2(N);
  if (one) return W - (Z - Q + F_k + S);

  int e = 0;  // possible rows with one deficiency
  auto open = [&](int u, int v) { return shift ? !in_union(u, v) : !marked(u, v); };
  for (int d = 1; d <= N; d++) {
    e += 4 * d <= R && (open(d, 4 * d) || (6 * d <= R && open(d, 6 * d)));
    e += 4 * d <= L && (open(-d, -4 * d) || (6 * d <= L && open(-d, -6 * d)));
    if (2 * d <= min(L, R)) e += open(-2 * d, d) + open(-d, 2 * d);
  }
  if (control && !missing) e = 0;
  const int J = Z - Q + e + F_k + F_4 + S, left_side = 2 * W - (4 - k) * t;
  if (shift) return left_side + 2 * o - J - 2 * O;
  if (!missing) return left_side - J;

  for (Row x : F)
    if (has(x, h) && !is_ap[x] && size(x) >= 4) {
      int all = 0, inside = 0;
      for (int u = -L; u <= R; u++)
        for (int v = u + 1; v <= R; v++)
          if (u && v && deficient(x, h, h + u, h + v)) all++, inside += in_union(u, v);
      active += all == 1 && inside == 1;
    }
  const int l = F_k - f;
  int crossing = 0;  // e_l
  for (int d = 1; any && 2 * d <= N; d++)
    for (auto [u, v] : {pair<int, int>{-2 * d, d}, {-d, 2 * d}})
      if (in_union(u, v)) {
        int q = 0;
        for (int p = -u; p <= a; p++)
          for (int end = max(w, v); end <= b; end++) q += p + end + 1 >= k;
        crossing += q <= l;
      }
  return left_side - (J - l + (control ? 0 : crossing));
}

// pairs:gap. The ordinary omitters of h lie to its right; K is their intersection [c,e].
int group(const Family& F) {
  int o = 0, c = 0, e = 99, s = 99;
  active = 0;
  for (Row x : F)
    if (is_ap[x] && step(x) <= 1 && !has(x, h)) {
      if (low(x) < h) return NONE;
      o++, c = max(c, low(x) - h), e = min(e, high(x) - h), s = min(s, size(x));
    }
  if (!o) return NONE;
  const int k = e - c + 1;
  const Row K = interval(c + h, e + h);
  auto M = [&](int p, int q) { return rectangle(p, R - q + 1, s + p - q); };
  static int members[32][32];
  memset(members, 0, sizeof members);
  for (Row x : F)
    if (has(x, h) && !is_ap[x] && !(x & K)) {
      int p = 0, z = 0;
      for (int i = 1; i < c; i++)
        if (has(x, h + i)) p = i;
      for (int i = R; i > e; i--)
        if (has(x, h + i)) z = i;
      members[p][z]++;
    }
  int best = NONE;
  for (int x = 1; x < c; x++)
    for (int z = e + 1; z <= R; z++) {
      if (members[x][z] < 2) continue;
      int d = z - x, D = 0;
      if (x % d) return 999;  // a repeated gap must divide x
      for (int i = 0; i < x; i++)
        for (int j = 0; j <= R - z; j++) {
          int v = R - j + 1;
          if (rectangle(c - x, z - e, s - k + 1) + M(i, z) + M(x, v) - M(i, v) <= M(c, e) - o)
            D = max(D, L + i - i / d + j - 1);
        }
      int margin = members[x][z] - 1 - D;
      if (margin > best || (margin == best && members[x][z] > active))
        best = margin, active = members[x][z] - 1;
    }
  return best == NONE ? -50 : best;
}

// lem:enclosure for x = h, Y = second and pivot h + w. The control allows two deficiencies outside.
int assigned(const Family& F, int w) {
  const int x = h, Y = second, p = x + w;
  int o = 0, b = 99;
  vector<pair<int, int>> omitters;
  for (Row r : F)
    if (has(r, Y) && !has(r, x)) {
      b = min(b, size(r));
      if (is_ap[r] && step(r) == 1) o++, omitters.push_back({low(r), high(r)});
    }
  if (b == 99) return NONE;
  int Q = 0, q = 0, pairs = 0, rows = 0;
  for (int s = x + 1; s <= p; s++)
    for (int e = max(Y, s + b - 1); e <= N; e++) Q++, q += s > x + 1 && e < N;
  static bool D[32][32];
  for (int u = 0; u < n; u++)
    for (int v = u + 1; v < n; v++) {
      D[u][v] = false;
      if (u > x && u < p && v > Y)
        for (auto& [s, e] : omitters) D[u][v] |= s > u && e < v;
      pairs += D[u][v];
    }
  for (Row r : F)
    if (has(r, x) && !has(r, Y) && !is_ap[r]) {
      int inside = 0, outside = 0;
      for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++)
          if (deficient(r, x, u, v)) (D[u][v] ? inside : outside)++;
      rows += inside && outside < (control ? 3 : 2);
    }
  active = rows;
  return pairs > q ? 999 : o + rows - (pairs + Q - q);
}

// The units that nested intervals pay for in three:shift. The control allows one unit, not two.
int nested_units(const Family& F, int w) {
  int o = 0, s = 99, b = 0, O = 0, units = 0;
  for (Row x : F) {
    if (!has(x, h)) s = min(s, size(x));
    if (is_ap[x] && step(x) == 1) {
      if (has(x, h)) b = max(b, high(x) - h);
      else o++;
    }
  }
  if (s == 99) return NONE;
  for (int p = 1; p <= w; p++)
    for (int e = max(w, p + s - 1); e <= R; e++) O++;
  active = 0;
  for (Row x : F)
    if (has(x, h) && !is_ap[x]) {
      int inside = 0, outside = 0;
      for (int u = -L; u <= R; u++)
        for (int v = u + 1; v <= R; v++)
          if (u && v && deficient(x, h, h + u, h + v))
            (u >= 1 && u < w && v > max(w, b) && v - u - 1 >= s && v != 2 * u ? inside : outside)++;
      int needed = size(x) == 3 || inside + outside == 1 ? 1 : 2;
      if (inside) units += max(0, needed - outside), active += outside < needed;
    }
  return units - (control ? 1 : 2) * (O - o);
}

// three:marks for the pair h, second. The control leaves out |E|.
int marks(const Family& F) {
  Row V = 0, E = 0, pair = 1u << h | 1u << second;
  int left_side = 0, triples = 0;
  for (Row x : F) {
    V |= x;
    left_side += 2;
    if (size(x) == 3) left_side--, triples++;
    else
      for (int i = 0; i < n; i++)
        if (has(x, i) && !has(pair, i) && is_ap[x & ~(1u << i)]) E |= 1u << i;
  }
  active = F.size() - triples;
  if (left_side > 2 * (size(V) - 2)) return 999;
  return left_side - (size(V) - 2 + (control ? 0 : size(E)));
}

// three:radial: rows with neither a deficiency outside every ordinary row nor two deficiencies at
// each site. control 1: E = 0; 2: without floor(R/4); 3: without the sum of u-1.
int radial(const Family& F, int w) {
  vector<pair<int, int>> ordinary;
  for (Row x : F)
    if (is_ap[x] && step(x) == 1) ordinary.push_back({low(x), high(x)});
  int p = ordinary.size(), E = 0, unpaid = 0;
  if (w > 0 && control != 1) {
    E = control == 2 ? 0 : R / 4;
    for (int u = 1; 3 * u <= R; u++)
      for (int d = 1; d < u; d++) E += u % d == 0;
    for (int u = 1; 2 * u <= R; u++)
      if (control != 3 && u < w && w < 2 * u && p <= (w - u) * (n - h - w) + (2 * u - w) * (h + u + 1))
        E += u - 1;
  }
  for (Row x : F)
    if (has(x, h) && !is_ap[x]) {
      int degree[32] = {};
      bool paid = false;
      for (int u = 0; u < n && !paid; u++)
        for (int v = u + 1; v < n; v++)
          if (deficient(x, h, u, v)) {
            degree[u]++, degree[v]++;
            bool covered = false;
            for (auto& [a, b] : ordinary) covered |= a <= u && v <= b;
            if (!covered) {
              paid = true;
              break;
            }
          }
      bool light = false;
      for (int i = 0; i < n; i++) light |= i != h && has(x, i) && degree[i] <= 1;
      unpaid += !paid && light;
    }
  active = unpaid;
  return unpaid - E;
}

// ---- the search

const int LEVELS[4] = {0, 1, 2, 4};
int best_margin[4];
Family best_family[4];
double reward;  // per active row, so that the search does not stay at families without any

double value(const Family& F) {
  if (F.empty()) return NONE;
  int A = 0, B = n - 1;  // the common pivots of the family are [A,B]
  for (Row x : F) A = max(A, low(x)), B = min(B, high(x));
  double best = NONE;
  auto record = [&](int margin) {
    if (margin == NONE) return;
    for (int j = 0; j < 4; j++)
      if (active >= LEVELS[j] && margin > best_margin[j]) best_margin[j] = margin, best_family[j] = F;
    best = max(best, margin + reward * min(active, 8));
  };
  active = 0;
  if (test == "marks") record(marks(F));
  else if (test == "group") record(group(F));
  else
    for (int c = max(A, h); c <= B; c++) {
      int w = c - h;
      if (test == "assigned") {
        if (c <= second) record(assigned(F, w));
      } else if (test == "nested-units") record(nested_units(F, w));
      else if (test == "radial") record(radial(F, w));
      else record(links(F, w));
    }
  return best;
}

bool allowed(Row x) {
  const int z = size(x);
  const bool rooted = has(x, h);
  if (test == "group") return rooted || (is_ap[x] && step(x) == 1 && low(x) > h);
  if (test == "nested-units") return z >= 2 && (z > 2 || !rooted);
  if (test == "assigned") return (rooted || has(x, second)) && z >= 2;
  if (test == "radial") return z >= 4;
  if (test == "marks") return rooted && has(x, second) && z >= 3 && !is_ap[x];
  return z >= (rooted ? 3 : 1);
}

void search(int seed, int steps) {
  mt19937 random(seed);
  N = n - 1, L = h, R = N - h;
  fill(best_margin, best_margin + 4, NONE);
  for (Family& F : best_family) F.clear();
  is_ap.assign(1u << n, 0);
  for (int a = 0; a < n; a++) {
    is_ap[1u << a] = 1;
    for (int d = 1; d < n; d++) {
      Row m = 1u << a;
      for (int b = a + d; b < n; b += d) is_ap[m |= 1u << b] = 1;
    }
  }
  pool.clear();
  for (Row x = 1; x < 1u << n; x++)
    if (allowed(x)) pool.push_back(x);

  for (int run = 0; run < 8; run++) {
    reward = run % 4;
    Family F;
    double current = NONE;
    for (int it = 0; it < steps; it++) {
      double temperature = 3.0 * (1 - (double)it / steps) + 0.05;
      Family G;
      if (F.size() && random() % 6 == 0) {  // remove a row
        G = F;
        int i = random() % G.size();
        G[i] = G.back();
        G.pop_back();
      } else {  // add a row, and remove the rows that meet it badly
        Row x;
        if (F.size() && random() % 2) {
          x = F[random() % F.size()];
          x ^= 1u << random() % n;
          if (random() % 2) x ^= 1u << random() % n;
          if (!binary_search(pool.begin(), pool.end(), x)) continue;
        } else {
          x = pool[random() % pool.size()];
        }
        if (find(F.begin(), F.end(), x) != F.end()) continue;
        for (Row y : F)
          if (is_ap[x & y]) G.push_back(y);
        G.push_back(x);
      }
      double after = value(G), change = after - current;
      if (change >= 0 || exp(change / temperature) > (random() % 1000000) / 1e6) F = G, current = after;
    }
  }
}

struct Board {
  int n, h, second;
};

int main(int argc, char** argv) {
  test = argc > 1 ? argv[1] : "";
  control = argc > 2 ? atoi(argv[2]) : 0;
  vector<Board> boards;
  vector<int> sizes = {0};
  int steps = 60000;
  if (test == "one" || test == "two" || test == "missing") {
    boards = {{6, 0, 0}, {6, 2, 0}, {7, 2, 0}, {7, 3, 0}, {8, 3, 0}, {8, 2, 0}, {9, 3, 0}, {9, 4, 0}};
    sizes = {4, 3};
  } else if (test == "nested") {
    boards = {{8, 0, 0}, {9, 1, 0}, {10, 1, 0}, {11, 2, 0}};
    sizes = {4, 3};
  } else if (test == "group") {
    boards = {{8, 0, 0}, {9, 1, 0}, {10, 0, 0}, {11, 0, 0}, {11, 1, 0}, {12, 0, 0}};
    steps = 100000;
  } else if (test == "assigned") {
    boards = {{8, 0, 3}, {8, 1, 4}, {10, 0, 4}, {11, 0, 5}, {12, 0, 5}};
    steps = 100000;
  } else if (test == "nested-units") {
    boards = {{8, 0, 0}, {9, 0, 0}, {10, 0, 0}, {11, 0, 0}};
    steps = 100000;
  } else if (test == "marks") {
    boards = {{8, 0, 4},  {9, 1, 5},   {9, 0, 6},   {10, 1, 7},  {12, 2, 8},  {13, 3, 9}, {14, 4, 10},
              {12, 2, 10}, {13, 2, 11}, {13, 1, 11}, {14, 1, 13}, {15, 1, 13}, {14, 1, 11}};
  } else if (test == "radial") {
    boards = {{8, 0, 0}, {9, 0, 0}, {10, 0, 0}, {11, 0, 0}, {12, 0, 0}, {11, 1, 0}, {12, 1, 0}, {13, 0, 0}, {13, 1, 0}};
  } else {
    fprintf(stderr, "usage: search one|two|nested|missing|group|assigned|nested-units|marks|radial [control]\n");
    return 2;
  }
  int runs = 0, positive = 0, top = NONE;
  for (int k : sizes)
    for (Board board : boards)
      for (int seed = 1; seed <= 2; seed++) {
        n = board.n, h = board.h, second = board.second, size_min = k;
        search(seed, steps);
        printf("%s%s n=%d h=%d", test.c_str(), k ? (" k=" + to_string(k)).c_str() : "", n, h);
        if (second) printf(" second=%d", second);
        printf(" seed=%d margins", seed);
        for (int m : best_margin) m == NONE ? printf(" -") : printf(" %d", m);
        puts("");
        if (best_margin[0] > 0) {
          printf("  family with a positive margin:");
          for (Row x : best_family[0]) {
            printf(" {");
            for (int i = 0; i < n; i++)
              if (has(x, i)) printf("%s%d", i > low(x) ? "," : "", i - h);
            printf("}");
          }
          puts("");
        }
        runs++, positive += best_margin[0] > 0, top = max(top, best_margin[0]);
      }
  printf("%s%s: %d runs, largest margin %d, %d runs with a positive margin\n", test.c_str(),
         control ? (" control " + to_string(control)).c_str() : "", runs, top, positive);
  return !control && positive;
}
