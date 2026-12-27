// teen:centre (teen.tex) for 20 <= n <= 27: a legal family of minimum size at least three that
// contains three triples without a common site has at most B(n) rows.
//
// usage: three_triples N [PART PARTS]
//
// Every placement of the two forms of the article is treated, up to reflection, with every pivot.
// Written from the text; the first bound is simpler than that of the article, so more positions
// need a colouring. A colouring divides the rows still possible into classes of rows that cannot
// be together. PART of PARTS selects a share of the placements.
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using Row = uint32_t;
using Bits = array<uint64_t, 20>;  // a set of APs

const int TRIES = 8;
const int EXCEPTION = 1000;  // marks the trace xyz of form 1, which contains no listed pair
int n, words;
Row line[32][32];  // all sites a, a+d, a+2d, ...

int size(Row x) { return __builtin_popcount(x); }
int low(Row x) { return __builtin_ctz(x); }
int high(Row x) { return 31 - __builtin_clz(x); }
Row pair_of(int i, int j) { return 1u << i | 1u << j; }

bool is_ap(Row x) {
  if (!x) return false;
  Row rest = x & (x - 1);
  return !rest || x == (line[low(x)][low(rest) - low(x)] & ((2u << high(x)) - 1));
}

Row hull(Row x) {
  int a = low(x), g = 0;
  for (Row r = x & (x - 1); r; r &= r - 1) g = gcd(g, low(r) - a);
  return line[a][g] & ((2u << high(x)) - 1);
}

struct Progression {
  Row row;
  int start, step;
};
vector<Progression> aps;
Bits through[32], mod12[12], mod5[5], mod7[7];
vector<Bits> meets;                     // for each triple the APs that can stand beside it
vector<vector<vector<int>>> triple_id;

void put(Bits& b, int i) { b[i / 64] |= 1ull << (i % 64); }

// The least total cost of the classes of crooked rows, by the first listed pair in the trace. The
// order of the pairs is free. `genuine` says which of the three triples are APs.
int class_cost(int form, int genuine) {
  // Displayed sites: a b c x y z = 0..5 in form 1, a b x y z = 0..4 in form 2.
  const int k = form == 1 ? 6 : 5;
  const vector<Row> triple = form == 1 ? vector<Row>{1 | 2 | 8, 1 | 4 | 16, 2 | 4 | 32}
                                       : vector<Row>{1 | 2 | 4, 1 | 2 | 8, 4 | 8 | 16};
  const vector<Row> pairs =
      form == 1 ? vector<Row>{1 | 2, 1 | 4, 2 | 4, 1 | 32, 2 | 16, 4 | 8}
                : vector<Row>{4 | 8, 1 | 4, 2 | 4, 1 | 8, 2 | 8, 1 | 16, 2 | 16};
  auto has_pair = [](Row s, Row p) { return (s & p) == p; };
  vector<Row> traces;
  bool exception = false;
  for (Row s = 0; s < 1u << k; s++) {
    bool possible = true;
    for (int i = 0; i < 3; i++) {
      Row t = s & triple[i];
      if (!t || (t == triple[i] && !(genuine >> i & 1))) possible = false;
    }
    if (!possible) continue;
    if (any_of(pairs.begin(), pairs.end(), [&](Row p) { return has_pair(s, p); })) traces.push_back(s);
    else if (form == 1 && s == (8 | 16 | 32)) exception = true;
    else puts("a trace without a listed pair"), exit(1);
  }
  const int m = pairs.size();
  vector<int> least(1 << m, INT_MAX);
  least[0] = 0;
  for (int used = 0; used < 1 << m; used++)
    for (int j = 0; j < m; j++) {
      if (used >> j & 1) continue;
      Row sites = 0;
      for (Row s : traces) {
        bool earlier = false;
        for (int i = 0; i < m; i++) earlier |= (used >> i & 1) && has_pair(s, pairs[i]);
        if (has_pair(s, pairs[j]) && !earlier) sites |= s;
      }
      int cost = sites ? size(sites) + n - k - 2 : 0;
      least[used | 1 << j] = min(least[used | 1 << j], least[used] + cost);
    }
  return least.back() + (exception ? EXCEPTION : 0);
}

// Colours for the rows that contain one of `pairs`, for one pivot (or all pivots if negative).
// Each crooked triple (listed pair + site) gives one class: the rows containing it, among which
// it is private. The other rows are put greedily into classes of rows that conflict pairwise.
int colours(const Row* witness, const vector<Row>& pairs, int pivot, int target, int tries) {
  auto is_witness = [&](Row x) { return x == witness[0] || x == witness[1] || x == witness[2]; };
  vector<Row> triples;
  for (Row p : pairs)
    for (int i = 0; i < n; i++)
      if (Row t = p | 1u << i; !(p >> i & 1) && !is_ap(t) && !is_witness(t)) triples.push_back(t);
  sort(triples.begin(), triples.end());
  triples.erase(unique(triples.begin(), triples.end()), triples.end());

  // Rows without an open hull at a listed pair are unions of hulls of that pair and a site.
  unordered_set<Row> closed;
  for (Row p : pairs) {
    vector<Row> list = {p};
    unordered_set<Row> seen = {p};
    for (int i = 0; i < n; i++) {
      if (p >> i & 1) continue;
      Row h = hull(p | 1u << i);
      for (size_t j = 0, end = list.size(); j < end; j++)
        if (seen.insert(list[j] | h).second) list.push_back(list[j] | h);
    }
    for (Row x : list)
      if (size(x) >= 3) closed.insert(x);
  }
  const Row left = pivot < 0 ? ~0u : (2u << pivot) - 1, right = pivot < 0 ? ~0u : ~((1u << pivot) - 1);
  vector<Row> rows;
  for (Row x : closed) {
    if (!(x & left) || !(x & right) || is_witness(x)) continue;
    if (!is_ap(x & witness[0]) || !is_ap(x & witness[1]) || !is_ap(x & witness[2])) continue;
    if (none_of(triples.begin(), triples.end(), [&](Row t) { return (x & t) == t && (hull(t) & ~x); }))
      rows.push_back(x);
  }

  int best = INT_MAX;
  mt19937 random(1);
  sort(rows.begin(), rows.end());
  for (int attempt = 0; attempt < tries && best > target; attempt++) {
    if (attempt < 2) {
      sort(rows.begin(), rows.end(), [&](Row a, Row b) {
        if (size(a) != size(b)) return attempt ? size(a) > size(b) : size(a) < size(b);
        return a < b;
      });
    } else {
      for (size_t i = rows.size(); i > 1; i--) swap(rows[i - 1], rows[random() % i]);
    }
    vector<vector<Row>> classes(triples.size());
    for (Row x : rows) {
      size_t i = 0;
      for (; i < classes.size(); i++) {
        if (i < triples.size() && (x & triples[i]) != triples[i]) continue;
        if (none_of(classes[i].begin(), classes[i].end(), [&](Row y) { return is_ap(x & y); })) break;
      }
      if (i == classes.size()) classes.emplace_back();
      classes[i].push_back(x);
    }
    best = min(best, (int)classes.size() + 3);
  }
  return best;
}

struct Results {
  long placements = 0, open = 0, open_pivots = 0, failures = 0;
  int most_colours = 0, most_simple = 0;
} results;
int cost_table[3][8];

void place(int form, const int (&t)[3][3]) {
  const int B = n * (n - 1) / 2 + (n + 3) / 4;
  Row witness[3];
  int first = 0, last = n - 1, genuine = 0, crooked = 0;
  for (int i = 0; i < 3; i++) {
    witness[i] = 1u << t[i][0] | 1u << t[i][1] | 1u << t[i][2];
    first = max(first, low(witness[i])), last = min(last, high(witness[i]));
    if (is_ap(witness[i])) genuine |= 1 << i;
    else crooked++;
  }
  results.placements++;
  int cost = cost_table[form][genuine];
  if (cost >= EXCEPTION) {
    Row h = hull(1u << t[0][2] | 1u << t[1][2] | 1u << t[2][2]);
    Row abc = 1u << t[0][0] | 1u << t[0][1] | 1u << t[1][1];
    cost += -EXCEPTION + (h & abc ? 1 : max(1, n - 3 - size(h)));
  }
  Bits legal;
  for (int i = 0; i < words; i++) {
    legal[i] = ~0ull;
    for (auto& s : t) legal[i] &= meets[triple_id[s[0]][s[1]][s[2]]][i];
  }

  vector<vector<Row>> lists;  // lists of pairs; one good list is enough
  if (form == 1) {
    int a = t[0][0], b = t[0][1], c = t[1][1], x = t[0][2], y = t[1][2], z = t[2][2];
    for (Row extra : {pair_of(x, y), pair_of(x, z), pair_of(y, z)})
      lists.push_back({pair_of(a, b), pair_of(a, c), pair_of(b, c), pair_of(a, z), pair_of(b, y),
                       pair_of(c, x), extra});
  } else {
    int a = t[0][0], b = t[0][1], x = t[0][2], y = t[1][2], z = t[2][2];
    lists.push_back({pair_of(x, y), pair_of(a, x), pair_of(b, x), pair_of(a, y), pair_of(b, y),
                     pair_of(a, z), pair_of(b, z)});
  }
  auto colour = [&](int pivot, int tries) {
    int best = INT_MAX;
    for (auto& pairs : lists) {
      best = min(best, colours(witness, pairs, pivot, B, tries));
      if (best <= B) break;
    }
    return best;
  };

  bool any = false, settled = false;  // settled: one colouring serves all pivots
  for (int pivot = first; pivot <= last; pivot++) {
    auto count = [&](const Bits& residue) {
      int sum = 0;
      for (int i = 0; i < words; i++) sum += __builtin_popcountll(legal[i] & through[pivot][i] & residue[i]);
      return sum;
    };
    int g12 = 0, g5 = 0, g7 = 0;
    for (auto& m : mod12) g12 = max(g12, count(m));
    for (auto& m : mod5) g5 = max(g5, count(m));
    for (auto& m : mod7) g7 = max(g7, count(m));
    int simple = g12 + g5 + g7 + cost + crooked;
    if (simple <= B) {
      results.most_simple = max(results.most_simple, simple);
      continue;
    }
    results.open_pivots++;
    if (settled) continue;
    int best = INT_MAX;
    if (!any) {
      results.open++;
      any = true;
      best = colour(-1, 1);
      settled = best <= B;
    }
    if (best > B) best = min(best, colour(pivot, TRIES));
    results.most_colours = max(results.most_colours, best);
    if (best > B) {
      results.failures++;
      printf("OPEN form %d, triples %x %x %x, pivot %d, %d colours\n", form, witness[0], witness[1],
             witness[2], pivot, best);
    }
  }
}

void tables() {
  for (int a = 0; a < n; a++)
    for (int d = 0; d < n; d++) {
      line[a][d] = 1u << a;
      for (int i = a; d && i < n; i += d) line[a][d] |= 1u << i;
    }
  for (int d = 1; d < n; d++)
    for (int a = 0; a < n; a++) {
      Row m = 1u << a;
      for (int e = a + d; e < n; e += d) {
        m |= 1u << e;
        if (size(m) >= 3) aps.push_back({m, a, d});
      }
    }
  words = (aps.size() + 63) / 64;
  if (words > (int)Bits().size()) exit(2);
  for (int i = 0; i < (int)aps.size(); i++) {
    const Progression& x = aps[i];
    for (int c = x.start; c <= high(x.row); c++) put(through[c], i);
    if (x.step == 5) put(mod5[x.start % 5], i);
    else if (x.step == 7) put(mod7[x.start % 7], i);
    else
      for (int r = 0; r < 12; r++)
        if ((r - x.start) % gcd(12, x.step) == 0) put(mod12[r], i);
  }
  triple_id.assign(n, vector<vector<int>>(n, vector<int>(n, -1)));
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      for (int k = j + 1; k < n; k++) {
        const Row t = 1u << i | 1u << j | 1u << k;
        Bits b{};
        for (int q = 0; q < (int)aps.size(); q++) {
          Row s = aps[q].row & t;
          if (s && (s != t || is_ap(t))) put(b, q);
        }
        int p[3] = {i, j, k};
        do triple_id[p[0]][p[1]][p[2]] = meets.size();
        while (next_permutation(p, p + 3));
        meets.push_back(b);
      }
  for (int form = 1; form <= 2; form++)
    for (int g = 0; g < 8; g++) cost_table[form][g] = class_cost(form, g);
}

int main(int argc, char** argv) {
  if (argc < 2) return 2;
  n = atoi(argv[1]);
  const int part = argc > 3 ? atoi(argv[2]) : 0, parts = argc > 3 ? atoi(argv[3]) : 1, N = n - 1;
  tables();
  long turn = 0;
  auto distinct = [](const int* s, int count) {
    for (int i = 0; i < count; i++)
      for (int j = 0; j < i; j++)
        if (s[i] == s[j]) return false;
    return true;
  };
  int s[6];
  for (s[0] = 0; s[0] < n; s[0]++)
    for (s[1] = s[0] + 1; s[1] < n; s[1]++)
      for (s[2] = s[1] + 1; s[2] < n; s[2]++) {
        if (turn++ % parts != part) continue;
        for (s[3] = 0; s[3] < n; s[3]++)
          for (s[4] = 0; s[4] < n; s[4]++)
            for (s[5] = 0; s[5] < n; s[5]++) {
              if (!distinct(s, 6)) continue;
              const int r[6] = {N - s[2], N - s[1], N - s[0], N - s[5], N - s[4], N - s[3]};
              if (lexicographical_compare(r, r + 6, s, s + 6)) continue;
              place(1, {{s[0], s[1], s[3]}, {s[0], s[2], s[4]}, {s[1], s[2], s[5]}});
            }
      }
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++)
      for (int x = 0; x < n; x++) {
        if (turn++ % parts != part) continue;
        for (int y = x + 1; y < n; y++)
          for (int z = 0; z < n; z++) {
            const int q[5] = {a, b, x, y, z}, r[5] = {N - b, N - a, N - y, N - x, N - z};
            if (!distinct(q, 5) || lexicographical_compare(r, r + 5, q, q + 5)) continue;
            place(2, {{a, b, x}, {a, b, y}, {x, y, z}});
          }
      }
  printf("n=%d part %d of %d: %ld placements, %ld need a colouring (%ld with pivots), "
         "at most %d colours, B=%d, %ld open\n",
         n, part, parts, results.placements, results.open, results.open_pivots, results.most_colours,
         n * (n - 1) / 2 + (n + 3) / 4, results.failures);
  return results.failures != 0;
}
