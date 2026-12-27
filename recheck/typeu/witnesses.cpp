// Section 14.2 of the article (pairs.tex, "Several pairs"), second line of the table: the family has
// one pair {a,b} and two triples {a,c,x} and {b,c,y}. Then |F| <= B(n). Orders 13 <= n <= 27.
//
// usage: witnesses FIRST LAST [control]
//
// Written from the text by a reader who also read the author's early.py; which came first was not
// recorded. Taken from the article: lem:sparse, lem:support and the reduction to these placements.
// For each placement and each pivot in the three spans the program adds the crooked rows, by the
// first listed pair they contain, and the APs that meet the witnesses. If the sum is above B it
// tries all sets of ordinary intervals and uses them as supports. What is left must have a
// colouring with at most B - 3 classes of rows that exclude each other.
//
// Columns: placements with x != y and with x = y (both compared with the formulas of the text);
// pivots; positions above B before supports; positions left for a colouring; survivors.
// "control" leaves out the supports and the colouring and must leave positions.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
using namespace std;
using Row = uint32_t;
const int MOST = 640;
using Set = bitset<MOST>;  // a set of APs through a pivot

int n;
int width[32];  // largest set of divisors of g without divisibility

struct Progression {
  int first, last, step;
  Row row;
};
struct Pair {
  Row pair, sites;  // S of the article: sites that its crooked rows can use
  int width;
};

int size(Row x) { return __builtin_popcount(x); }
int low(Row x) { return __builtin_ctz(x); }
int high(Row x) { return 31 - __builtin_clz(x); }

bool is_ap(Row x) {
  if (!x) return false;
  if (size(x) <= 2) return true;
  const int step = low(x & (x - 1)) - low(x);
  int terms = 0;
  for (int i = low(x); i < 32 && (x >> i & 1); i += step) terms++;
  return terms == size(x);
}

int divisor_width(int g) {
  vector<int> d;
  for (int i = 1; i <= g; i++)
    if (g % i == 0) d.push_back(i);
  int best = 0;
  for (int m = 0; m < 1 << d.size(); m++) {
    bool good = true;
    for (size_t i = 0; i < d.size(); i++)
      for (size_t j = i + 1; j < d.size(); j++)
        if ((m >> i & 1) && (m >> j & 1) && d[j] % d[i] == 0) good = false;
    if (good) best = max(best, size(m));
  }
  return best;
}

// Can the total stay above `limit`? Right ends y are treated in decreasing order; `least` is the
// least start chosen so far, `starts[y]` the candidate intervals ending at y, `support[i]` the union
// of the chosen intervals through pair i. `total` is the bound without supports.
bool above(const vector<Row>& starts, int pivot, int y, int least, const vector<Pair>& pairs,
           const vector<Row>& support, int total, int limit) {
  int value = total;
  for (size_t i = 0; i < pairs.size(); i++) {
    int most = size(pairs[i].sites) - 2;
    if (support[i]) most = min(most, pairs[i].width * size(pairs[i].sites & ~support[i]));
    value += most;
  }
  if (value <= limit) return false;
  if (y < pivot || least == 0) return true;
  const Row candidates = starts[y] & ((1u << least) - 1);
  if (above(starts, pivot, y - 1, least, pairs, support, total - size(candidates), limit)) return true;
  int excluded = 0;
  for (Row r = candidates; r; r &= r - 1, excluded++) {
    const int s = low(r);
    const Row interval = ((2u << y) - 1) & ~((1u << s) - 1);
    vector<Row> larger = support;
    for (size_t i = 0; i < pairs.size(); i++)
      if ((pairs[i].pair & ~interval) == 0) larger[i] |= interval;
    if (above(starts, pivot, y - 1, s, pairs, larger, total - excluded, limit)) return true;
  }
  return false;
}

// First fit in four orders: at most `budget` classes of rows that exclude each other?
bool colours(const Row* witness, int pivot, int budget) {
  vector<Row> rows;
  for (Row s = 1u << pivot; s < 1u << n; s++) {
    if (!(s & ((2u << pivot) - 1)) || size(s) < 3) continue;
    bool possible = true;
    for (int i = 0; i < 3; i++) possible &= s != witness[i] && is_ap(s & witness[i]);
    if (possible) rows.push_back(s);
  }
  for (int order = 0; order < 4; order++) {
    auto key = [&](Row s) {
      const int terms = size(s), extent = high(s) - low(s);
      const int value = order % 2 ? extent * 100 + terms : terms * 100 + extent;
      return order < 2 ? value : -value;
    };
    stable_sort(rows.begin(), rows.end(), [&](Row a, Row b) { return key(a) < key(b); });
    vector<vector<Row>> classes;
    for (Row s : rows) {
      auto c = find_if(classes.begin(), classes.end(), [&](const vector<Row>& members) {
        return none_of(members.begin(), members.end(), [&](Row t) { return is_ap(s & t); });
      });
      if (c == classes.end()) classes.push_back({s});
      else c->push_back(s);
      if ((int)classes.size() > budget) break;
    }
    if ((int)classes.size() <= budget) return true;
  }
  return false;
}

bool order(bool control) {
  const int B = 1 + n * (n - 1) / 2 + (n - 1) / 4;
  const Row board = (1u << n) - 1;
  map<Row, int> number;  // the sets of two or three sites
  vector<Row> sets;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      sets.push_back(1u << i | 1u << j);
      for (int k = j + 1; k < n; k++) sets.push_back(1u << i | 1u << j | 1u << k);
    }
  for (size_t i = 0; i < sets.size(); i++) number[sets[i]] = i;
  vector<vector<Progression>> aps(n);
  vector<vector<Set>> meets(n);          // [pivot][set]: the APs that meet the set in a nonempty AP
  vector<vector<vector<Set>>> lines(n);  // [pivot][step][residue]
  for (int p = 0; p < n; p++) {
    for (int d = 1; 2 * d < n; d++)
      for (int first = 0; first <= p; first++) {
        Row s = 0;
        int terms = 0;
        for (int last = first; last < n; last += d) {
          s |= 1u << last;
          if (++terms >= 3 && last >= p) aps[p].push_back({first, last, d, s});
        }
      }
    if (aps[p].size() > MOST) puts("FAIL: too many APs for the bit sets"), exit(1);
    lines[p].resize(n);
    for (int d = 1; d < n; d++) lines[p][d].resize(d);
    meets[p].resize(sets.size());
    for (size_t i = 0; i < aps[p].size(); i++) {
      lines[p][aps[p][i].step][aps[p][i].first % aps[p][i].step].set(i);
      for (size_t t = 0; t < sets.size(); t++)
        if (is_ap(aps[p][i].row & sets[t])) meets[p][t].set(i);
    }
  }
  long long placed[2] = {}, pivots = 0, above_B = 0, left = 0, survivors = 0;
  // One placement with all its pivots.
  auto placement = [&](int a, int b, int c, int x, int y) {
    const Row w[3] = {1u << a | 1u << b, 1u << a | 1u << c | 1u << x, 1u << b | 1u << c | 1u << y};
    const Row sites = w[0] | w[1] | w[2];
    const bool genuine[3] = {true, is_ap(w[1]), is_ap(w[2])};
    vector<Pair> pairs;  // the pairs that meet all three witnesses, in lexicographic order
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++) {
        const Row q = 1u << i | 1u << j;
        if ((q & ~sites) == 0 && (q & w[0]) && (q & w[1]) && (q & w[2]))
          pairs.push_back({q, board & ~sites, width[j - i]});
      }
    if (pairs.size() != 5) puts("FAIL: not five pairs"), exit(1);
    for (Row t = sites; t; t = (t - 1) & sites) {  // possible traces
      bool possible = true;
      for (int i = 0; i < 3; i++) possible &= (t & w[i]) && (genuine[i] || (t & w[i]) != w[i]);
      if (!possible) continue;
      auto first = find_if(pairs.begin(), pairs.end(), [&](const Pair& q) { return (q.pair & ~t) == 0; });
      if (first == pairs.end()) puts("FAIL: a trace without a listed pair"), exit(1);
      first->sites |= t;
    }
    const int fixed = 1 + !genuine[1] + !genuine[2];  // the pair and the crooked witnesses
    int crooked = 0;
    for (const auto& q : pairs) crooked += size(q.sites) - 2;
    const int from = max({low(w[0]), low(w[1]), low(w[2])}), to = min({high(w[0]), high(w[1]), high(w[2])});
    const int id[3] = {number[w[0]], number[w[1]], number[w[2]]};
    for (int p = from; p <= to; p++) {
      pivots++;
      const Set legal = meets[p][id[0]] & meets[p][id[1]] & meets[p][id[2]];
      const int ordinary = (legal & lines[p][1][0]).count();
      int count[14][13] = {}, quick = 0;
      for (int d = 2; d <= 13 && 2 * d < n; d++) {
        for (int r = 0; r < d; r++) count[d][r] = (legal & lines[p][d][r]).count();
        quick += *max_element(count[d], count[d] + d);
      }
      if (fixed + crooked + ordinary + quick <= B) continue;
      int nonunit = 0;  // one residue modulo 360 for the steps that divide it
      for (int r = 0; r < 360; r++) {
        int sum = 0;
        for (int d : {2, 3, 4, 5, 6, 8, 9, 10, 12}) sum += count[d][r % d];
        nonunit = max(nonunit, sum);
      }
      for (int d : {7, 11, 13}) nonunit += *max_element(count[d], count[d] + d);
      if (fixed + crooked + ordinary + nonunit <= B) continue;
      above_B++;
      if (!control) {
        vector<Row> starts(n);
        for (size_t i = 0; i < aps[p].size(); i++)
          if (legal[i] && aps[p][i].step == 1) starts[aps[p][i].last] |= 1u << aps[p][i].first;
        if (!above(starts, p, n - 1, p + 1, pairs, vector<Row>(5), fixed + ordinary + nonunit, B)) continue;
      }
      left++;
      if (control || colours(w, p, B - 3)) continue;
      if (survivors++ < 5) printf("survivor: a %d b %d c %d x %d y %d pivot %d\n", a, b, c, x, y, p);
    }
  };
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++)
      for (int c = 0; c < n; c++)
        for (int x = 0; x < n; x++)
          for (int y = 0; y < n; y++) {
            if (c == a || c == b || x == a || x == b || x == c || y == a || y == b || y == c) continue;
            if (x == y && x < c) continue;  // c and x have the same role
            placed[x == y]++;
            placement(a, b, c, x, y);
          }
  const long long falling = (long long)n * (n - 1) * (n - 2) * (n - 3);
  const bool all = placed[0] == falling * (n - 4) / 2 && placed[1] == falling / 4;
  printf("order %d placements %lld %lld%s pivots %lld above %lld left %lld survivors %lld\n", n, placed[0],
         placed[1], all ? "" : " WRONG NUMBER", pivots, above_B, left, survivors);
  fflush(stdout);
  return all && survivors == 0 && (!control || left > 0);
}

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  const bool control = argc > 3 && !strcmp(argv[3], "control");
  for (int g = 1; g < 32; g++) width[g] = divisor_width(g);
  bool passed = true;
  for (n = atoi(argv[1]); n <= atoi(argv[2]); n++) passed &= order(control);
  return passed ? 0 : 1;
}
