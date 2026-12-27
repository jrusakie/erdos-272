// Colourings at a fixed pivot c and residue z modulo six (article, color.tex, lemma four:colors), and
// the bound E for the quartets in case V (four.tex, "An additional bound for the quartets in V").
// Boards of at most 64 sites.
//
// usage: colour       input lines, each with one line of output:
//   position n k c z     sets the pivot and the residue; prints the numbers of genuine and crooked rows
//   colours i s h p g    rows of at least i sites that become genuine by one deletion, if P >= p and
//                        G' >= g; rows shorter than s contain h (h = -1: no condition). Prints the
//                        number of colours and, for each colour, the greatest genuine total
//   quartets s h p g     the bound on E, then n k c z
//
// Written from the text; whether before or after reading the author's program was not recorded.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using Set = uint64_t;      // sites
using List = vector<Set>;  // a subset of the genuine rows, by index

struct Range { int first, last; };                 // indices of the rows of one step and residue
struct Count { int ordinary, larger; };            // bounds on P and G'
struct Row { Set sites; List compatible; int total; };

int n, k, c, z;
vector<Set> genuine;
vector<vector<Range>> steps;  // [d-1]
vector<Row> crooked;          // all rows at deletion distance one

int size(Set x) { return __builtin_popcountll(x); }
int low(Set x) { return __builtin_ctzll(x); }
int high(Set x) { return 63 - __builtin_clzll(x); }
bool ap(Set m) {
  if (!m) return false;
  const Set rest = m & (m - 1);
  return !rest || (rest & m << (low(rest) - low(m))) == rest;
}

int count_range(const List& x, const List* y, Range range) {
  int sum = 0;
  for (int i = range.first / 64; i * 64 < range.last; i++) {
    Set word = y ? x[i] & (*y)[i] : x[i];
    if (i == range.first / 64) word &= ~Set(0) << range.first % 64;
    if (i == range.last / 64) word &= (Set(1) << range.last % 64) - 1;
    sum += size(word);
  }
  return sum;
}
Count measure(const List& x, const List* y = nullptr) {
  Count result = {count_range(x, y, steps[0][0]), 0};
  for (size_t d = 1; d < steps.size(); d++) {
    int most = 0;
    for (Range range : steps[d]) most = max(most, count_range(x, y, range));
    result.larger += most;
  }
  return result;
}

void set_position() {
  genuine.clear(), steps.clear(), crooked.clear();
  for (int d = 1; d * (k - 1) < n; d++) {
    steps.push_back({});
    const int modulus = d % 6 == 0 ? 6 : d % 3 == 0 ? 3 : d % 2 == 0 ? 2 : 1;
    for (int r = 0; r < d; r++) {
      if (z < 6 && (r - z + 6 * d) % modulus) continue;
      const int first = genuine.size();
      for (int a = r; a <= c; a += d) {
        Set m = 0;
        for (int b = a, terms = 1; b < n; b += d, terms++) {
          m |= Set(1) << b;
          if (b >= c && terms >= k) genuine.push_back(m);
        }
      }
      if ((int)genuine.size() > first) steps.back().push_back({first, (int)genuine.size()});
    }
  }
  set<Set> found;
  for (int d = 1; d * (k - 2) < n; d++)
    for (int a = 0; a < n; a++) {
      Set core = 0;
      for (int b = a, terms = 1; b < n; b += d, terms++) {
        core |= Set(1) << b;
        if (terms < k - 1) continue;
        for (int x = 0; x < n; x++) {
          const Set row = core | Set(1) << x;
          if (row == core || ap(row) || low(row) > c || high(row) < c || !found.insert(row).second) continue;
          List compatible((genuine.size() + 63) / 64);
          for (size_t i = 0; i < genuine.size(); i++)
            if (ap(genuine[i] & row)) compatible[i / 64] |= Set(1) << i % 64;
          crooked.push_back({row, compatible, 0});
        }
      }
    }
  printf("%zu %zu\n", genuine.size(), crooked.size());
}

// The genuine rows that contain h or have at least s sites.
List allowed(int s, int h) {
  List result((genuine.size() + 63) / 64);
  for (size_t i = 0; i < genuine.size(); i++)
    if (h < 0 || genuine[i] >> h & 1 || size(genuine[i]) >= s) result[i / 64] |= Set(1) << i % 64;
  return result;
}

void colours(int least, int s, int h, int p, int g) {
  const List rows = allowed(s, h);
  vector<Row> list;
  for (const Row& x : crooked) {
    const int t = size(x.sites);
    if (t < least || (h >= 0 && t < s && !(x.sites >> h & 1))) continue;
    const Count count = measure(x.compatible, &rows);
    if (count.ordinary < p || count.larger < g) continue;
    Row y = x;
    for (size_t i = 0; i < rows.size(); i++) y.compatible[i] &= rows[i];
    y.total = count.ordinary + count.larger;
    list.push_back(y);
  }
  sort(list.begin(), list.end(), [](const Row& a, const Row& b) {
    return a.total != b.total ? a.total > b.total : a.sites < b.sites;
  });
  auto joined = [&](const Row& a, const Row& b) {
    if (!ap(a.sites & b.sites)) return false;
    const Count count = measure(a.compatible, &b.compatible);
    return count.ordinary >= p && count.larger >= g;
  };
  vector<vector<int>> classes;
  for (int i = 0; i < (int)list.size(); i++) {
    size_t colour = 0;
    while (colour < classes.size() && any_of(classes[colour].begin(), classes[colour].end(),
                                             [&](int j) { return joined(list[i], list[j]); }))
      colour++;
    if (colour == classes.size()) classes.push_back({});
    classes[colour].push_back(i);
  }
  printf("%zu", classes.size());
  for (const auto& x : classes) printf(" %d", list[x[0]].total);
  puts("");
}

void quartets(int s, int h, int p, int g) {
  const List rows = allowed(s, h);
  // Pairs that are not in AP with 0; APs with 0 have two different colours.
  auto colour = [](int x) { return ((x > 0) + __builtin_ctz(abs(x))) & 1; };
  auto with_zero = [](int x, int y) { return x + y == 0 || x == 2 * y || y == 2 * x; };
  set<pair<int, int>> equal, opposite, equal_of_two;
  for (const Row& x : crooked) {
    if (size(x.sites) != 4 || !(x.sites >> h & 1)) continue;
    int site[3], count = 0, aps = 0;
    for (int i = 0; i < n; i++)
      if (i != h && x.sites >> i & 1) site[count++] = i - h;
    vector<pair<int, int>> same, different;
    for (int i = 0; i < 3; i++)
      for (int j = i + 1; j < 3; j++) {
        const bool is_ap = with_zero(site[i], site[j]), is_same = colour(site[i]) == colour(site[j]);
        if (is_ap && is_same) abort();
        aps += is_ap;
        if (is_same) same.push_back({site[i], site[j]});
        else if (!is_ap) different.push_back({site[i], site[j]});
      }
    if (!aps) continue;
    if (same.size() != 1) abort();
    const Count found = measure(x.compatible, &rows);
    if (found.ordinary < p || found.larger < g) continue;
    equal.insert(same[0]);
    if (aps == 1) opposite.insert(different.at(0));
    else equal_of_two.insert(same[0]);
  }
  printf("%zu %d %d %d %d\n", min(equal.size(), opposite.size() + equal_of_two.size()), n, k, c, z);
}

int main() {
  char order[16];
  int least, s, h, p, g;
  while (scanf("%15s", order) == 1) {
    bool good = false;
    if (!strcmp(order, "position")) {
      good = scanf("%d %d %d %d", &n, &k, &c, &z) == 4 && n <= 64;
      if (good) set_position();
    } else if (!strcmp(order, "colours")) {
      good = scanf("%d %d %d %d %d", &least, &s, &h, &p, &g) == 5;
      if (good) colours(least, s, h, p, g);
    } else if (!strcmp(order, "quartets")) {
      good = scanf("%d %d %d %d", &s, &h, &p, &g) == 4;
      if (good) quartets(s, h, p, g);
    }
    if (!good) return 2;
    fflush(stdout);
  }
}
