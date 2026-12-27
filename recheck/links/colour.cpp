// The colouring test of the paper, section "Colouring" and Appendix B, for one common site h.
// Written from the text: rows are enumerated from the pivot outwards, and the colouring is greedy with
// repeated reordering of the classes. The program shares no code with short/mixed.cpp.
//
// Input lines: id n pivot k s mask guard p g' t target, as in short/evidence/geometry/L<n>.log.
// mask is the site h, guard must be 0. Rows have at least k sites, and contain h if they have fewer
// than s sites. For each question it prints: id, genuine rows, candidate rows, colours, target, answer.
// Fewer colours than the target exclude the position. If that fails, the test is repeated for each
// residue pattern modulo 2 and 3, and all six must succeed.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Row = uint32_t;
const int WORDS = 16;
const size_t MOST_ROWS = 2000000;  // with more candidates a test gives no answer
struct Set {                      // a set of genuine rows
  uint64_t word[WORDS] = {};
  bool has(int i) const { return word[i >> 6] >> (i & 63) & 1; }
  void add(int i) { word[i >> 6] |= 1ull << (i & 63); }
  void remove(int i) { word[i >> 6] &= ~(1ull << (i & 63)); }
};

struct Question {
  string id;
  int n, pivot, k, s;
  Row h, guard;
  int least_p, least_g, least_t, target;
};
struct Candidate {
  Row row;
  int rank;
  Set meets;
};
struct Block {  // the genuine rows of one step in one residue class: indices first..last-1
  int step, first, last;
};

Question q;
int period, residue;
vector<Row> genuine;
vector<Block> blocks;
vector<vector<int>> containing;  // for each site the genuine rows that contain it
vector<int> order;               // the sites, from the pivot outwards
vector<Row> decided;             // the first i sites of the order
vector<Candidate> candidates;
mt19937 generator(1);

bool is_ap(Row x) {
  int previous = -1, step = 0;
  for (Row y = x; y; y &= y - 1) {
    int i = __builtin_ctz(y);
    if (previous >= 0) {
      if (step && i - previous != step) return false;
      step = i - previous;
    }
    previous = i;
  }
  return x != 0;
}

int count(const Set& s, const Block& b) {
  int total = 0;
  for (int i = b.first; i < b.last;) {
    int end = min(b.last, (i / 64 + 1) * 64);
    uint64_t bits = s.word[i / 64] >> (i & 63);
    if (end - i < 64) bits &= (1ull << (end - i)) - 1;
    total += __builtin_popcountll(bits);
    i = end;
  }
  return total;
}

// The most genuine rows in the set, one residue class for each step; -1 if not sufficient.
int rank_of(const Set& s) {
  int ordinary = 0, others = 0, best = 0, step = 0;
  for (const Block& b : blocks) {
    int c = count(s, b);
    if (b.step == 1) {
      ordinary = c;
      if (ordinary < q.least_p) return -1;
      continue;
    }
    if (b.step != step) others += best, best = 0, step = b.step;
    best = max(best, c);
  }
  others += best;
  bool enough = ordinary >= q.least_p && others >= q.least_g && ordinary + others >= q.least_t;
  return enough ? ordinary + others : -1;
}

bool fits(int first, int step) { return (first - residue) % gcd(period, step) == 0; }

void build() {
  genuine.clear(), blocks.clear(), order.clear();
  for (int d = 1; (q.k - 1) * d < q.n; d++)
    for (int r = 0; r < d; r++) {
      if (!fits(r, d)) continue;
      int start = genuine.size();
      for (int lo = r; lo <= q.pivot; lo += d) {
        Row x = 0;
        int size = 0;
        for (int hi = lo; hi < q.n; hi += d) {
          x |= 1u << hi;
          size++;
          if (hi >= q.pivot && size >= q.k && (size >= q.s || (x & q.h))) genuine.push_back(x);
        }
      }
      if ((int)genuine.size() > start) blocks.push_back({d, start, (int)genuine.size()});
    }
  if (genuine.size() > WORDS * 64) puts("too many genuine rows"), exit(2);
  order.push_back(q.pivot);
  for (int i = 1; i < q.n; i++) {
    if (q.pivot - i >= 0) order.push_back(q.pivot - i);
    if (q.pivot + i < q.n) order.push_back(q.pivot + i);
  }
  containing.assign(q.n, {});
  for (size_t i = 0; i < genuine.size(); i++)
    for (int j = 0; j < q.n; j++)
      if (genuine[i] >> j & 1) containing[j].push_back(i);
  decided.assign(q.n + 1, 0);
  for (int i = 0; i < q.n; i++) decided[i + 1] = decided[i] | 1u << order[i];
}

// The first i sites are decided and x holds the chosen ones; returns false if there are too many.
bool extend(int i, Row x, const Set& s) {
  const int size = __builtin_popcount(x);
  if (size + q.n - i < q.k) return true;
  const int rank = rank_of(s);
  if (rank < 0) return true;
  if (i == q.n) {
    if (size < q.s && !(x & q.h)) return true;
    const int lo = __builtin_ctz(x), hi = 31 - __builtin_clz(x);
    if (lo > q.pivot || hi < q.pivot) return true;
    if (is_ap(x) && !fits(lo, (hi - lo) / (size - 1))) return true;
    candidates.push_back({x, rank, s});
    return candidates.size() <= MOST_ROWS;
  }
  const int j = order[i];
  Set with = s, without = s;
  for (int e : containing[j]) {
    if (!s.has(e)) continue;
    Row trace = genuine[e] & x;
    if (!trace && !(genuine[e] & ~decided[i + 1])) without.remove(e);
    if (trace && !is_ap(trace | 1u << j)) with.remove(e);
  }
  return extend(i + 1, x | 1u << j, with) && extend(i + 1, x, without);
}

// Two candidates that cannot be rows of the same family.
bool conflict(const Candidate& a, const Candidate& b) {
  if (!is_ap(a.row & b.row)) return true;
  Set both;
  for (int i = 0; i < WORDS; i++) both.word[i] = a.meets.word[i] & b.meets.word[i];
  return rank_of(both) < 0;
}

using Classes = vector<vector<int>>;
Classes greedy(const vector<int>& sequence, size_t limit) {  // gives up above the limit
  Classes classes;
  for (int i : sequence) {
    size_t c = 0;
    while (c < classes.size() && !all_of(classes[c].begin(), classes[c].end(), [&](int j) {
             return conflict(candidates[i], candidates[j]);
           }))
      c++;
    if (c == classes.size()) classes.emplace_back();
    classes[c].push_back(i);
    if (classes.size() > limit) break;
  }
  return classes;
}

int colours() {  // -1 if there are too many candidates
  candidates.clear();
  build();
  Set all;
  for (size_t i = 0; i < genuine.size(); i++) all.add(i);
  if (!extend(0, 0, all)) return -1;
  vector<int> sequence(candidates.size());
  iota(sequence.begin(), sequence.end(), 0);
  sort(sequence.begin(), sequence.end(), [](int i, int j) {
    const Candidate &a = candidates[i], &b = candidates[j];
    if (a.rank != b.rank) return a.rank > b.rank;
    int p = __builtin_popcount(a.row), r = __builtin_popcount(b.row);
    return p != r ? p < r : a.row > b.row;
  });
  const size_t limit = q.target + 60;
  Classes classes = greedy(sequence, limit);
  // Colouring again class by class, in any order of the classes, never needs more colours.
  for (int round = 0; round < 30 && (int)classes.size() >= q.target && (int)classes.size() < q.target + 15; round++) {
    vector<int> turn(classes.size());
    iota(turn.begin(), turn.end(), 0);
    if (round % 3 == 0) reverse(turn.begin(), turn.end());
    else if (round % 3 == 1)
      stable_sort(turn.begin(), turn.end(), [&](int a, int b) { return classes[a].size() > classes[b].size(); });
    else
      for (size_t i = turn.size(); i > 1; i--) swap(turn[i - 1], turn[generator() % i]);
    sequence.clear();
    for (int c : turn) sequence.insert(sequence.end(), classes[c].begin(), classes[c].end());
    Classes again = greedy(sequence, limit);
    if (again.size() <= classes.size()) classes = again;
  }
  return classes.size();
}

int main() {
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    in >> q.id >> q.n >> q.pivot >> q.k >> q.s >> q.h >> q.guard >> q.least_p >> q.least_g >> q.least_t >> q.target;
    if (!in) return 2;
    if (q.guard || q.k < 3) return 2;
    period = 1, residue = 0;
    int c = colours();
    printf("%s genuine %zu candidates %zu colours %d target %d", q.id.c_str(), genuine.size(), candidates.size(), c, q.target);
    bool good = c >= 0 && c < q.target;
    if (!good) {
      period = 6;
      good = true;
      for (residue = 0; residue < 6 && good; residue++) {
        c = colours();
        printf(" pattern %d: %d", residue, c);
        good = c >= 0 && c < q.target;
      }
    }
    puts(good ? " excluded" : " OPEN");
    fflush(stdout);
  }
}
