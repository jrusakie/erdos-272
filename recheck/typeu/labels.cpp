// The paragraph "Common labels" of twenties/centre.tex: n = 25 (case TF) and n = 27 (case DF).
// At least q quartets F + {x} contain one AP triple F. The program bounds the number of crooked rows
// that are an AP and one more site, and compares the bound with the limit of each cell.
//
// usage: labels [control] < cells        (the output of cells.py)
//
// Written from the text by a reader who also read the author's cover.py; which came first was not
// recorded. The cells and limits are the author's; the candidate rows, the ranks and the colouring
// are generated here. "control" asks for one label instead of q; then cells must remain open.
//
// Columns: position; candidate rows; cells; cells computed (the others follow from a computed cell
// with smaller or equal numbers); cells left open; largest (bound - limit).
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Row = uint32_t;
using Set = vector<uint64_t>;  // a set of genuine rows
using Cell = array<int, 4>;    // t p g limit

struct Genuine {
  Row row;
  int step, residue;
};
struct Candidate {
  Row row;
  int rank;
  Set beside;  // genuine rows that can stand beside it
};

int n, pivot, words;

int size(Row x) { return __builtin_popcount(x); }
bool has(const Set& s, int i) { return s[i / 64] >> (i % 64) & 1; }
void put(Set& s, int i) { s[i / 64] |= 1ull << (i % 64); }

bool is_ap(Row x) {
  if (!x) return false;
  const Row rest = x & (x - 1);
  if (!rest) return true;
  const int step = __builtin_ctz(rest) - __builtin_ctz(x);
  return (x & (x << step)) == rest;
}

bool spans(Row x) { return (x >> pivot) && (x & ((2u << pivot) - 1)); }

vector<vector<Set>> classes;  // [step]: the genuine rows of each residue class

// The most genuine rows of step one, and of larger steps with one residue class for each step.
array<int, 2> rank_of(const Set& s) {
  array<int, 2> r = {0, 0};
  for (int d = 1; d < n; d++) {
    int best = 0;
    for (const Set& c : classes[d]) {
      int count = 0;
      for (int w = 0; w < words; w++) count += __builtin_popcountll(s[w] & c[w]);
      best = max(best, count);
    }
    r[d > 1] += best;
  }
  return r;
}

bool enough(const array<int, 2>& r, const Cell& cell) {
  return r[0] + r[1] >= cell[0] && r[0] >= cell[1] && r[1] >= cell[2];
}

// First fit. Two rows are in one class if they exclude each other.
int colours(const vector<Candidate>& rows, bool with_genuine, const Cell& cell) {
  vector<vector<const Candidate*>> groups;
  Set both(words);
  for (const Candidate& r : rows) {
    if (!with_genuine && is_ap(r.row)) continue;
    auto exclude = [&](const Candidate* s) {
      if (!is_ap(r.row & s->row)) return true;
      for (int w = 0; w < words; w++) both[w] = r.beside[w] & s->beside[w];
      return !enough(rank_of(both), cell);
    };
    auto g = find_if(groups.begin(), groups.end(),
                     [&](const auto& group) { return all_of(group.begin(), group.end(), exclude); });
    if (g == groups.end()) groups.push_back({&r});
    else g->push_back(&r);
  }
  return groups.size();
}

int main(int argc, char** argv) {
  const bool control = argc > 1 && !strcmp(argv[1], "control");
  map<array<int, 4>, vector<Cell>> jobs;  // n c z q -> cells
  int v[8];
  while (scanf("%d %d %d %d %d %d %d %d", v, v + 1, v + 2, v + 3, v + 4, v + 5, v + 6, v + 7) == 8)
    jobs[{v[0], v[1], v[2], control ? 1 : v[3]}].push_back({v[4], v[5], v[6], v[7]});
  if (jobs.empty()) return puts("FAIL: no cells"), 2;
  int all_open = 0;
  for (auto& [key, cells] : jobs) {
    n = key[0], pivot = key[1];
    const int z = key[2], q = key[3];
    vector<Genuine> genuine;
    set<Row> found;
    for (int d = 1; 4 * d < n; d++)
      for (int a = 0; a < n; a++) {
        if ((a - z) % gcd(d, 6)) continue;  // the residue modulo 6 is fixed
        Row s = 0;
        int terms = 0;
        for (int b = a; b < n; b += d) {
          s |= 1u << b;
          if (++terms >= 5 && spans(s)) genuine.push_back({s, d, a % d}), found.insert(s);
        }
      }
    words = (genuine.size() + 63) / 64;
    for (int d = 1; 3 * d < n; d++)
      for (int a = 0; a < n; a++) {
        Row s = 0;
        int terms = 0;
        for (int b = a; b < n; b += d) {
          s |= 1u << b;
          if (++terms < 4) continue;
          for (int x = 0; x < n; x++) {
            const Row r = s | 1u << x;
            if (r != s && !is_ap(r) && spans(r)) found.insert(r);
          }
        }
      }
    const vector<Row> rows(found.begin(), found.end());
    vector<Set> meets(rows.size(), Set(words));
    for (size_t i = 0; i < rows.size(); i++)
      for (size_t k = 0; k < genuine.size(); k++)
        if (is_ap(rows[i] & genuine[k].row)) put(meets[i], k);
    map<pair<int, int>, Set> by_class;
    for (size_t k = 0; k < genuine.size(); k++) {
      Set& s = by_class[{genuine[k].step, genuine[k].residue}];
      s.resize(words);
      put(s, k);
    }
    classes.assign(n, {});
    for (const auto& [c, s] : by_class) classes[c.first].push_back(s);

    // A bound on the crooked rows in one cell: the maximum over the common triple.
    auto bound = [&](const Cell& cell) {
      int most = 0;
      for (int d = 1; 2 * d < n; d++)
        for (int a = 0; a + 2 * d < n; a++) {
          const Row triple = 1u << a | 1u << (a + d) | 1u << (a + 2 * d);
          Row labels = 0;
          for (int x = 0; x < n; x++)
            if (!(triple >> x & 1) && spans(triple | 1u << x)) labels |= 1u << x;
          if (size(labels) < q) continue;
          auto labels_of = [&](Row r) {
            Row kept = 0;
            for (Row x = labels; x; x &= x - 1)
              if (is_ap(r & (triple | (x & -x)))) kept |= x & -x;
            return kept;
          };
          vector<Row> genuine_labels(genuine.size());
          Set possible(words);
          for (size_t k = 0; k < genuine.size(); k++) {
            genuine_labels[k] = labels_of(genuine[k].row);
            if (size(genuine_labels[k]) >= q) put(possible, k);
          }
          if (!enough(rank_of(possible), cell)) continue;
          vector<Candidate> kept;
          for (size_t i = 0; i < rows.size(); i++) {
            const Row own = labels_of(rows[i]);
            if (size(own) < q) continue;
            Candidate c = {rows[i], 0, Set(words)};
            for (size_t k = 0; k < genuine.size(); k++)
              if (has(meets[i], k) && has(possible, k) && size(genuine_labels[k] & own) >= q) put(c.beside, k);
            const auto r = rank_of(c.beside);
            c.rank = r[0] + r[1];
            if (enough(r, cell)) kept.push_back(c);
          }
          stable_sort(kept.begin(), kept.end(), [](const Candidate& x, const Candidate& y) {
            return x.rank != y.rank ? x.rank > y.rank : size(x.row) < size(y.row);
          });
          // Genuine rows take part in the first colouring and at least t of them occur.
          most = max(most, min(max(0, colours(kept, true, cell) - cell[0]), colours(kept, false, cell)));
        }
      return most;
    };

    sort(cells.begin(), cells.end());
    cells.erase(unique(cells.begin(), cells.end()), cells.end());
    vector<Cell> known;  // with the computed bound in place of the limit
    int computed = 0, open = 0, worst = INT_MIN;
    for (const Cell& cell : cells) {
      if (any_of(known.begin(), known.end(), [&](const Cell& k) {
            return k[0] <= cell[0] && k[1] <= cell[1] && k[2] <= cell[2] && k[3] <= cell[3];
          }))
        continue;
      computed++;
      const int most = bound(cell);
      if (most <= cell[3]) known.push_back({cell[0], cell[1], cell[2], most});
      else open++;
      worst = max(worst, most - cell[3]);
    }
    printf("order %d pivot %d residue %d labels %d rows %zu cells %zu computed %d open %d largest %d\n", n,
           pivot, z, q, rows.size(), cells.size(), computed, open, worst);
    fflush(stdout);
    all_open += open;
  }
  return all_open ? 1 : 0;
}
