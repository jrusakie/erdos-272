// The colouring test of the paper, Appendix A, for one pair {x, x+g} contained in every triple.
// Written from the text: sites are decided from right to left, and "is an AP" is tested by
// differences without a table, so the program shares no code with short/mixed.cpp.
//
// Input lines: n x g w p g' t (as printed by positions). For each line it prints the number of
// candidate rows and the number of colours. A legal family has at most one row of each colour, so
// fewer than B = C(n,2) + ceil(n/4) colours exclude the position (the pair itself is one more row).
// If that fails, the test is repeated for each residue pattern modulo 2 and 3.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Row = uint32_t;
using Set = bitset<1024>;  // a set of APs

int n, X, Y, pivot, least_p, least_g, least_t;
int pattern;  // residue modulo 6 of the pattern, or -1

struct Progression {
  Row row;
  int step, residue;
};
vector<Progression> aps;
vector<Set> classes;  // the APs of one step in one residue class
vector<int> class_step;
struct Candidate {
  Row row;
  Set meets;  // APs of the list that meet it in a nonempty AP
};
vector<Candidate> candidates;

int low(Row x) { return __builtin_ctz(x); }

bool is_ap(Row x) {
  int previous = -1, step = 0;
  for (int i = 0; i < 28; i++) {
    if (!(x >> i & 1)) continue;
    if (previous >= 0) {
      if (!step) step = i - previous;
      else if (i - previous != step) return false;
    }
    previous = i;
  }
  return x != 0;
}

// Does the set contain enough APs, one residue class for each step?
bool sufficient(const Set& s) {
  int most[28] = {}, others = 0;
  for (size_t c = 0; c < classes.size(); c++)
    most[class_step[c]] = max(most[class_step[c]], (int)(s & classes[c]).count());
  for (int d = 2; d < 28; d++) others += most[d];
  return most[1] >= least_p && others >= least_g && most[1] + others >= least_t;
}

bool legal(Row x) {
  int size = __builtin_popcount(x);
  bool has_x = x >> X & 1, has_y = x >> Y & 1;
  if (size < 3 || (!has_x && !has_y) || (size == 3 && !(has_x && has_y))) return false;
  return low(x) <= pivot && 31 - __builtin_clz(x) >= pivot;
}

bool fits(int step, int residue) {
  if (pattern < 0) return true;
  return !(step % 2 == 0 && (residue - pattern) % 2) && !(step % 3 == 0 && (residue - pattern) % 3);
}

// All sites above j are decided; x holds the chosen ones, s the APs it can still meet well.
void extend(int j, Row x, const Set& s) {
  if (!sufficient(s) || (j < pivot && !x)) return;
  if (j < 0) {
    if (legal(x) && (!is_ap(x) || fits(low(x & (x - 1)) - low(x), low(x)))) candidates.push_back({x, s});
    return;
  }
  Set without = s, with = s;
  for (size_t i = 0; i < aps.size(); i++) {
    if (!s[i] || !(aps[i].row >> j & 1)) continue;
    Row trace = x & aps[i].row;
    if (!trace && !(aps[i].row & ((1u << j) - 1))) without[i] = 0;
    if (trace && !is_ap(trace | 1u << j)) with[i] = 0;
  }
  extend(j - 1, x, without);
  extend(j - 1, x | 1u << j, with);
}

int colours() {
  sort(candidates.begin(), candidates.end(), [](const Candidate& a, const Candidate& b) {
    size_t p = a.meets.count(), q = b.meets.count();
    return p != q ? p > q : a.row > b.row;
  });
  vector<vector<int>> colour;
  for (size_t i = 0; i < candidates.size(); i++) {
    const Candidate& a = candidates[i];
    auto together = [&](int j) {  // can candidate j and this one be rows of the same family?
      const Candidate& b = candidates[j];
      return is_ap(a.row & b.row) && sufficient(a.meets & b.meets);
    };
    size_t k = 0;
    while (k < colour.size() && any_of(colour[k].begin(), colour[k].end(), together)) k++;
    if (k == colour.size()) colour.emplace_back();
    colour[k].push_back(i);
  }
  return colour.size();
}

int solve() {
  aps.clear(), classes.clear(), class_step.clear(), candidates.clear();
  Set all;
  for (int d = 1; 2 * d < n; d++)
    for (int r = 0; r < d; r++) {
      if (!fits(d, r)) continue;
      Set members;
      for (int s = r; s < n; s += d) {
        Row m = 1u << s;
        for (int e = s + d; e < n; e += d) {
          m |= 1u << e;
          if (!legal(m)) continue;
          if (aps.size() == all.size()) return 1 << 30;  // too many: not an answer
          members[aps.size()] = all[aps.size()] = 1;
          aps.push_back({m, d, r});
        }
      }
      if (members.any()) classes.push_back(members), class_step.push_back(d);
    }
  extend(n - 1, 0, all);
  return colours();
}

int main() {
  int x, g, w;
  while (scanf("%d%d%d%d%d%d%d", &n, &x, &g, &w, &least_p, &least_g, &least_t) == 7) {
    X = x, Y = x + g, pivot = x + w, pattern = -1;
    const int B = 1 + n * (n - 1) / 2 + (n - 1) / 4;
    int count = solve();
    bool good = count < B;
    printf("%d %d %d %d %d %d %d candidates %zu colours %d of %d", n, x, g, w, least_p, least_g, least_t,
           candidates.size(), count, B);
    if (!good) {
      good = true;
      for (pattern = 0; pattern < 6; pattern++) {
        count = solve();
        printf(" pattern %d: %d", pattern, count);
        good &= count < B;
      }
    }
    puts(good ? " excluded" : " OPEN");
    fflush(stdout);
  }
}
