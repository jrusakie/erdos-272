// Section 19.3 of the article (three/empty.tex) for 28 <= n <= 73: no site is common to all rows of
// size at most three, and there is no pair. Then |F| <= B(n).
//
// usage: empty FIRST LAST [log] [control LESS]
//
// Written from the text before the author's empty.rs was opened. Taken from the article: the list of
// the three configurations of triples and the cost of a class of crooked rows. Every placement up to
// reflection is treated. It is excluded by the bounds for one, two or three witnesses, or at each
// pivot by a search over the ordinary intervals of greatest extent.
//
// "log" was added after empty.rs had been read. It uses only pivots in all the spans, leaves the
// discount D_7 out of the tests with two or three witnesses and tests three of the four witnesses in
// the third configuration, so that the numbers of pivots can be compared with logs/replay.log.
// "control LESS" replaces B by B - LESS; then survivors are expected.
//
// Columns, for the configurations abx acy bcz, abx aby xyz, and abc abd acd bcd: placements left by the
// tests with one witness; placements left before the pivots; pivots with a search; survivors.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <vector>
using namespace std;
using Set = unsigned __int128;  // a set of sites

int n, B;
bool as_log = false;

int size(Set x) { return __builtin_popcountll(uint64_t(x)) + __builtin_popcountll(uint64_t(x >> 64)); }
Set site(int i) { return Set(1) << i; }
Set interval(int first, int last) { return (site(last + 1) - 1) & ~(site(first) - 1); }

// D_7(f) = max(0, ceil(sqrt(4f - 24)) - 2), and S(length, least)
int discount(int64_t f) {
  const int64_t square = 4 * f - 24;
  int64_t root = 0;
  while (root * root < square) root++;
  return max<int64_t>(0, root - 2);
}
int stock(int length, int least) {
  int sum = 0;
  for (int j = least; j <= length; j++) sum += min(j, length + 1 - j);
  return sum;
}

int width[80];  // most divisors of d of which none divides another
int divisor_width(int d) {
  vector<int> v;
  for (int i = 1; i <= d; i++)
    if (d % i == 0) v.push_back(i);
  int best = 0;
  for (int s = 0; s < 1 << v.size(); s++) {
    bool good = true;
    for (size_t i = 0; i < v.size(); i++)
      for (size_t j = i + 1; j < v.size(); j++)
        if ((s >> i & 1) && (s >> j & 1) && v[j] % v[i] == 0) good = false;
    if (good) best = max(best, __builtin_popcount(s));
  }
  return best;
}

// ---- Progressions and witnesses ----------------------------------------------------------------------

struct Segment {
  int first, last;
  Set sites;
};
struct Line {
  int step, residue, phases;  // phases: the residues modulo 12 that agree with the line
};
vector<Segment> ordinary;           // intervals with at least three sites
vector<Line> lines;                 // the residue classes of the steps d >= 2, by d
vector<int> step_begin;             // the lines of one step
vector<vector<Segment>> on_line;    // segments of each line with at least three terms
struct Triple {
  int a, b, c;
  bool genuine;
  Set sites() const { return site(a) | site(b) | site(c); }
};
vector<Triple> triples;
vector<int> triple_number;
vector<uint16_t> line_peak;  // [triple][line]: most eligible segments of the line at one pivot
vector<int> ordinary_peak;   // [triple]
vector<char> alone;          // [triple]: not excluded by the test with one witness
vector<Segment> segments;    // all segments, intervals first
vector<int> segment_line;    // -1 for an interval
vector<uint64_t> eligible;   // [triple]: bit set of the segments that can stand beside it
int blocks;
int all_ordinary;  // S(n,3)

int number(int a, int b, int c) {
  if (a > b) swap(a, b);
  if (b > c) swap(b, c);
  if (a > b) swap(a, b);
  return triple_number[(a * n + b) * n + c];
}

bool beside(const Segment& s, const Triple& t) {
  const Set common = s.sites & t.sites();
  return common && (t.genuine || common != t.sites());
}

int peak(const vector<Segment>& list, const Triple& t) {
  int change[80] = {}, count = 0, most = 0;
  for (const auto& s : list)
    if (beside(s, t)) change[s.first]++, change[s.last + 1]--;
  for (int p = 0; p < n; p++) most = max(most, count += change[p]);
  return most;
}

struct Bounds {
  int ordinary, nonunit;
  bool open;  // the total is above B
};

// The bounds valid at every pivot for one to four witnesses.
Bounds together(const int* w, int k) {
  int f = 1 << 30;
  for (int i = 0; i < k; i++) f = min(f, ordinary_peak[w[i]]);
  int blocked = 0;  // intervals that contain a crooked witness, by inclusion and exclusion
  for (int s = 1; s < 1 << k; s++) {
    int first = n, last = -1;
    bool crooked = true;
    for (int i = 0; i < k; i++) {
      if (!(s >> i & 1)) continue;
      const Triple& t = triples[w[i]];
      crooked &= !t.genuine;
      first = min(first, t.a), last = max(last, t.c);
    }
    const int rectangle = (first + 1) * (n - last);
    if (crooked) blocked += __builtin_popcount(s) & 1 ? rectangle : -rectangle;
  }
  f = min(f, all_ordinary - blocked);
  const uint16_t* p[4];
  for (int i = 0; i < 4; i++) p[i] = &line_peak[size_t(w[min(i, k - 1)]) * lines.size()];
  int g = 0;
  for (size_t d = 0; d + 1 < step_begin.size(); d++) {
    uint16_t most = 0;
    for (int l = step_begin[d]; l < step_begin[d + 1]; l++)
      most = max(most, min(min(p[0][l], p[1][l]), min(p[2][l], p[3][l])));
    g += most;
  }
  const int less = as_log && k > 1 ? 0 : discount(f);
  return {f, g, f + g + 7 * n - 25 - less > B};
}

void prepare() {
  ordinary.clear(), lines.clear(), step_begin.clear(), on_line.clear(), triples.clear();
  for (int s = 0; s < n; s++)
    for (int e = s + 2; e < n; e++) ordinary.push_back({s, e, interval(s, e)});
  for (int d = 2; 2 * d < n; d++) {
    step_begin.push_back(lines.size());
    for (int r = 0; r < d; r++) {
      if (r + 2 * d >= n) continue;
      Line line = {d, r, 0};
      for (int z = 0; z < 12; z++)
        if ((r - z) % gcd(d, 12) == 0) line.phases |= 1 << z;
      lines.push_back(line);
      vector<Segment> list;
      for (int s = r; s < n; s += d) {
        Set sites = 0;
        for (int e = s; e < n; e += d) {
          sites |= site(e);
          if (e >= s + 2 * d) list.push_back({s, e, sites});
        }
      }
      on_line.push_back(list);
    }
  }
  step_begin.push_back(lines.size());
  segments = ordinary;
  segment_line.assign(ordinary.size(), -1);
  for (size_t l = 0; l < lines.size(); l++)
    for (const auto& s : on_line[l]) segments.push_back(s), segment_line.push_back(l);
  blocks = segments.size() / 64 + 1;

  triple_number.assign(n * n * n, -1);
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++)
      for (int c = b + 1; c < n; c++) {
        triple_number[(a * n + b) * n + c] = triples.size();
        triples.push_back({a, b, c, b - a == c - b});
      }
  all_ordinary = stock(n, 3);
  line_peak.assign(triples.size() * lines.size(), 0);
  ordinary_peak.assign(triples.size(), 0);
  alone.assign(triples.size(), 0);
  eligible.assign(triples.size() * blocks, 0);
  for (size_t i = 0; i < triples.size(); i++) {
    const Triple& t = triples[i];
    ordinary_peak[i] = peak(ordinary, t);
    for (size_t l = 0; l < lines.size(); l++) {
      const auto on = [&](int s) { return (s - lines[l].residue) % lines[l].step == 0; };
      if (on(t.a) || on(t.b) || on(t.c)) line_peak[i * lines.size() + l] = peak(on_line[l], t);
    }
    const int w = i;
    alone[i] = together(&w, 1).open;
    if (!alone[i]) continue;
    for (size_t s = 0; s < segments.size(); s++)
      if (beside(segments[s], t)) eligible[i * blocks + s / 64] |= 1ull << (s % 64);
  }
}

// ---- The three configurations and the cheapest order of the contact pairs ------------------------------

struct Form {
  int sites, witnesses;
  vector<pair<int, int>> pairs;  // the contact pairs
  int witness[4];                // sets of displayed sites
};
// Displayed sites: a b c x y z = 0..5; a b x y z = 0..4; a b c d = 0..3.
const Form forms[3] = {
    {6, 3, {{0, 1}, {0, 2}, {1, 2}, {0, 5}, {1, 4}, {2, 3}}, {1 | 2 | 8, 1 | 4 | 16, 2 | 4 | 32, 0}},
    {5, 3, {{2, 3}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}}, {1 | 2 | 4, 1 | 2 | 8, 4 | 8 | 16, 0}},
    {4, 4, {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}, {7, 11, 13, 14}}};
const int XYZ = 8 | 16 | 32;  // the only trace, in the first form, that contains no contact pair

struct Class {
  pair<int, int> core;
  int traces;  // union of the displayed traces of its rows
};
struct Pattern {
  int cost;  // crooked witnesses and classes
  vector<Class> classes;
  bool xyz;
};
Pattern patterns[3][16];  // by form and by set of genuine witnesses

void make_patterns() {
  for (int f = 0; f < 3; f++)
    for (int genuine = 0; genuine < 1 << forms[f].witnesses; genuine++) {
      const Form& form = forms[f];
      const int count = form.pairs.size(), all = (1 << count) - 1;
      auto has = [&](int trace, int p) {
        return (trace >> form.pairs[p].first & 1) && (trace >> form.pairs[p].second & 1);
      };
      Pattern& pattern = patterns[f][genuine];
      pattern = {form.witnesses - __builtin_popcount(genuine), {}, false};
      vector<int> traces;
      for (int t = 0; t < 1 << form.sites; t++) {
        bool possible = true, listed = false;
        for (int i = 0; i < form.witnesses; i++) {
          const int common = t & form.witness[i];
          if (!common || (!(genuine >> i & 1) && common == form.witness[i])) possible = false;
        }
        if (!possible) continue;
        for (int p = 0; p < count; p++) listed |= has(t, p);
        if (!listed && !(f == 0 && t == XYZ)) puts("FAIL: a trace without a contact pair"), exit(1);
        pattern.xyz |= !listed;
        traces.push_back(t);
      }
      // least[s]: the least cost of the rest once the pairs in s have been used.
      vector<int> least(all + 1), next(all + 1, -1), owned(all + 1);
      for (int s = all - 1; s >= 0; s--) {
        least[s] = 1 << 30;
        for (int p = 0; p < count; p++) {
          if (s >> p & 1) continue;
          int u = 0;
          for (int t : traces) {
            bool earlier = false;
            for (int q = 0; q < count; q++) earlier |= (s >> q & 1) && has(t, q);
            if (has(t, p) && !earlier) u |= t;
          }
          const int cost = (u ? n - form.sites + __builtin_popcount(u) - 2 : 0) + least[s | 1 << p];
          if (cost < least[s]) least[s] = cost, next[s] = p, owned[s] = u;
        }
      }
      pattern.cost += least[0];
      for (int s = 0; s != all; s |= 1 << next[s])
        if (owned[s]) pattern.classes.push_back({form.pairs[next[s]], owned[s]});
    }
}

// ---- The search at one pivot --------------------------------------------------------------------------

struct Core {
  int first, last, width;
  Set sites;  // U of the article
  bool xyz;   // the exceptional class may keep one row
};
struct State {
  int cost[8], left[8], right[8];  // cost of each class; the union of the chosen intervals through its core
};
int pivot, nonunit, cores, fixed_cost;
Core core[8];
vector<int> ends[80];  // eligible right ends for each start, decreasing

// Left ends i in increasing order; `most` is the greatest right end so far. Is there a choice with a
// total above B?
bool search(int i, int most, int intervals, const State& state) {
  int total = intervals + fixed_cost + nonunit;
  for (int q = 0; q < cores; q++) total += state.cost[q];
  if (total <= B) return false;
  if (i > pivot) return true;
  size_t k = 0;
  for (; k < ends[i].size() && ends[i][k] > most; k++) {
    State next = state;
    for (int q = 0; q < cores; q++) {
      if (i > core[q].first || ends[i][k] < core[q].last) continue;
      next.left[q] = min(next.left[q], i);
      next.right[q] = max(next.right[q], ends[i][k]);
      int cost = core[q].width * size(core[q].sites & ~interval(next.left[q], next.right[q]));
      if (core[q].xyz) cost = max(cost, 1);
      next.cost[q] = min(next.cost[q], cost);
    }
    if (search(i + 1, ends[i][k], intervals - k, next)) return true;
  }
  return search(i + 1, most, intervals - k, state);
}

int64_t placements[3], tested[3], pivots[3], survivors;

void configuration(int f, const int* label, const int* w, const Bounds& early) {
  const Form& form = forms[f];
  const int k = form.witnesses;
  tested[f]++;
  int genuine = 0;
  Set displayed = 0;
  for (int i = 0; i < k; i++) genuine |= triples[w[i]].genuine << i;
  for (int i = 0; i < form.sites; i++) displayed |= site(label[i]);
  const Set rest = (site(n) - 1) & ~displayed;
  const Pattern& pattern = patterns[f][genuine];
  State start;
  int crooked = pattern.cost;
  cores = 0;
  for (const Class& c : pattern.classes) {
    const int x = label[c.core.first], y = label[c.core.second];
    Core& r = core[cores] = {min(x, y), max(x, y), width[abs(x - y)], rest, false};
    for (int i = 0; i < form.sites; i++)
      if (c.traces >> i & 1) r.sites |= site(label[i]);
    start.cost[cores++] = size(r.sites) - 2;
  }
  if (pattern.xyz) {
    int s[3] = {label[3], label[4], label[5]};
    sort(s, s + 3);
    const int d = gcd(s[1] - s[0], s[2] - s[1]);
    Set hull = 0;
    for (int i = s[0]; i <= s[2]; i += d) hull |= site(i);
    const Set sites = (site(n) - 1) & ~(site(label[0]) | site(label[1]) | site(label[2]));
    const int cost = hull & ~sites ? 1 : max(1, size(sites) - size(hull));
    crooked += cost;
    core[cores] = {s[0], s[2], width[d], sites, true};
    start.cost[cores++] = cost;
  }
  if (early.ordinary + early.nonunit + crooked <= B) return;
  fixed_cost = crooked;
  for (int q = 0; q < cores; q++) fixed_cost -= start.cost[q], start.left[q] = n, start.right[q] = -1;

  // Eligible segments through each pivot.
  static vector<Segment> intervals;
  static vector<int> count;  // [line][pivot]
  intervals.clear();
  count.assign(lines.size() * (n + 1), 0);
  int through[80] = {};
  for (int j = 0; j < blocks; j++) {
    uint64_t bits = ~0ull;
    for (int i = 0; i < k; i++) bits &= eligible[size_t(w[i]) * blocks + j];
    for (; bits; bits &= bits - 1) {
      const int t = j * 64 + __builtin_ctzll(bits), l = segment_line[t];
      const Segment& s = segments[t];
      if (l < 0) intervals.push_back(s);
      int* change = l < 0 ? through : &count[size_t(l) * (n + 1)];
      change[s.first]++, change[s.last + 1]--;
    }
  }
  for (int p = 1; p < n; p++) through[p] += through[p - 1];
  for (size_t l = 0; l < lines.size(); l++)
    for (int p = 1; p < n; p++) count[l * (n + 1) + p] += count[l * (n + 1) + p - 1];
  // Steps d >= 2 with one line for each step; phase 12 allows all lines.
  auto best_lines = [&](int p, int phase) {
    int sum = 0;
    for (size_t d = 0; d + 1 < step_begin.size(); d++) {
      int most = 0;
      for (int l = step_begin[d]; l < step_begin[d + 1]; l++)
        if (phase == 12 || (lines[l].phases >> phase & 1)) most = max(most, count[size_t(l) * (n + 1) + p]);
      sum += most;
    }
    return sum;
  };
  int from = 0, to = n - 1;
  if (as_log)
    for (int i = 0; i < k; i++) from = max(from, triples[w[i]].a), to = min(to, triples[w[i]].c);
  for (int p = from; p <= to; p++) {
    if (through[p] + best_lines(p, 12) + crooked <= B) continue;
    nonunit = 0;
    for (int z = 0; z < 12; z++) {
      bool agrees = true;
      for (int i = 0; i < k; i++) {
        const Triple& t = triples[w[i]];
        if (t.genuine && (t.a - z) % gcd(t.b - t.a, 12)) agrees = false;
      }
      if (agrees) nonunit = max(nonunit, best_lines(p, z));
    }
    if (as_log) nonunit = min(nonunit, early.nonunit);
    if (through[p] + nonunit + crooked <= B) continue;
    pivots[f]++;
    pivot = p;
    for (int i = 0; i <= p; i++) ends[i].clear();
    for (const auto& s : intervals)
      if (s.first <= p && s.last >= p) ends[s.first].push_back(s.last);
    for (int i = 0; i <= p; i++) sort(ends[i].rbegin(), ends[i].rend());
    if (!search(0, -1, through[p], start)) continue;
    if (survivors++ < 3) {
      printf("survivor: configuration %d pivot %d sites", f + 1, p);
      for (int i = 0; i < form.sites; i++) printf(" %d", label[i]);
      puts("");
    }
  }
}

void enumerate() {
  for (int a = 0; a < n; a++)  // abx acy bcz
    for (int b = a + 1; b < n; b++)
      for (int c = b + 1; c < n; c++) {
        const int same[3] = {a, b, c}, mirror[3] = {n - 1 - c, n - 1 - b, n - 1 - a};
        if (lexicographical_compare(mirror, mirror + 3, same, same + 3)) continue;
        vector<int> X, Y, Z;
        for (int x = 0; x < n; x++) {
          if (x == a || x == b || x == c) continue;
          if (alone[number(a, b, x)]) X.push_back(x);
          if (alone[number(a, c, x)]) Y.push_back(x);
          if (alone[number(b, c, x)]) Z.push_back(x);
        }
        for (int x : X)
          for (int y : Y) {
            if (x == y) continue;
            const int third = Z.size() - count(Z.begin(), Z.end(), x) - count(Z.begin(), Z.end(), y);
            placements[0] += third;
            int w[3] = {number(a, b, x), number(a, c, y), 0};
            if (!third || !together(w, 2).open) continue;
            for (int z : Z) {
              if (z == x || z == y) continue;
              w[2] = number(b, c, z);
              const Bounds bounds = together(w, 3);
              const int label[6] = {a, b, c, x, y, z};
              if (bounds.open) configuration(0, label, w, bounds);
            }
          }
      }
  for (int a = 0; a < n; a++)  // abx aby xyz
    for (int b = a + 1; b < n && a + b <= n - 1; b++)
      for (int x = 0; x < n; x++) {
        if (x == a || x == b || !alone[number(a, b, x)]) continue;
        for (int y = x + 1; y < n; y++) {
          if (y == a || y == b || !alone[number(a, b, y)]) continue;
          int w[3] = {number(a, b, x), number(a, b, y), 0};
          const bool open = together(w, 2).open;
          for (int z = 0; z < n; z++) {
            if (z == a || z == b || z == x || z == y || !alone[number(x, y, z)]) continue;
            placements[1]++;
            w[2] = number(x, y, z);
            if (!open) continue;
            const Bounds bounds = together(w, 3);
            const int label[5] = {a, b, x, y, z};
            if (bounds.open) configuration(1, label, w, bounds);
          }
        }
      }
  for (int a = 0; a < n; a++)  // abc abd acd bcd
    for (int b = a + 1; b < n; b++)
      for (int c = b + 1; c < n; c++) {
        if (!alone[number(a, b, c)]) continue;
        for (int d = c + 1; d < n; d++) {
          const int w[4] = {number(a, b, c), number(a, b, d), number(a, c, d), number(b, c, d)};
          if (!alone[w[1]] || !alone[w[2]] || !alone[w[3]]) continue;
          placements[2]++;
          const Bounds bounds = together(w, as_log ? 3 : 4);
          const int label[4] = {a, b, c, d};
          if (bounds.open) configuration(2, label, w, bounds);
        }
      }
}

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  int less = 0;
  for (int i = 3; i < argc; i++) {
    if (!strcmp(argv[i], "log")) as_log = true;
    else if (!strcmp(argv[i], "control") && i + 1 < argc) less = atoi(argv[++i]);
    else return 2;
  }
  for (int d = 1; d < 80; d++) width[d] = divisor_width(d);
  int64_t open = 0;
  for (n = atoi(argv[1]); n <= atoi(argv[2]); n++) {
    if (n < 28 || n > 73) return 2;
    B = n * (n - 1) / 2 + (n + 3) / 4 - less;
    prepare();
    make_patterns();
    for (auto* v : {placements, tested, pivots}) fill(v, v + 3, 0);
    survivors = 0;
    enumerate();
    printf("order %d placements", n);
    for (auto v : placements) printf(" %lld", (long long)v);
    printf(" tested");
    for (auto v : tested) printf(" %lld", (long long)v);
    printf(" pivots");
    for (auto v : pivots) printf(" %lld", (long long)v);
    printf(" survivors %lld\n", (long long)survivors);
    fflush(stdout);
    open += survivors;
  }
  return open ? 1 : 0;
}
