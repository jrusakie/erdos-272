// Section 14.4 of the article (pairs.tex, "Empty intersection of the short rows") for 28 <= n <= 57:
// no site is common to all rows of size at most three. Then |F| <= B(n).
//
// usage: empty FIRST LAST [control]
//
// Written from the text by a reader who also read the author's empty.rs and direct.rs; which came
// first was not recorded. Taken from the article: the bounds eq:pcontacts and lem:support, whose sum
// is evaluated here. Progressions are explicit sets of sites and every number of slots is a direct
// count. For each placement x < Y and each common pivot p with x <= p <= Y the program evaluates the
// bound for several pairs and the bound for one pair. Where the second is above B, it tries every
// choice of two witnesses {x,z,i} and {Y,z,j} and repeats the bound with the slots that meet them.
//
// Columns: placements; largest (bound - B) with several pairs and with one pair; placements where
// witnesses are needed; choices of witnesses; choices that need the last refinement (marks on the
// common slots); largest (bound - B) in the end. "control" leaves out that last refinement.
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using Counts = vector<int64_t>;  // indexed by the step d

struct Progression {
  int first, last, step;
  uint64_t sites;
  bool has(int site) const { return sites >> site & 1; }
};

// c_r(t) of the article: max(0, ceil(sqrt(4 (t-r+1)_+)) - 2)
int64_t saving(int64_t r, int64_t t) {
  const int64_t square = max<int64_t>(0, 4 * (t - r + 1));
  int64_t root = 0;
  while (root * root < square) root++;
  return max<int64_t>(0, root - 2);
}

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  const bool control = argc > 3 && !strcmp(argv[3], "control");
  int64_t total[4] = {};
  bool passed = true;
  for (int n = atoi(argv[1]); n <= atoi(argv[2]); n++) {
    const int64_t B = 1 + int64_t(n) * (n - 1) / 2 + (n - 1) / 4;
    const int64_t V2 = n - 3, V3 = 2 * (n - 3) - 1;
    const int steps = (n - 1) / 3;  // largest step of a progression with four terms
    vector<Progression> all;
    for (int d = 1; d <= steps; d++)
      for (int first = 0; first < n; first++) {
        uint64_t sites = 0;
        int terms = 0;
        for (int last = first; last < n; last += d) {
          sites |= 1ull << last;
          if (++terms >= 4) all.push_back({first, last, d, sites});
        }
      }
    int64_t several = INT_MIN, one = INT_MIN, worst = INT_MIN;
    int64_t placements = 0, critical = 0, choices = 0, refined = 0;
    for (int x = 0; x < n; x++)
      for (int Y = x + 1; Y < n; Y++)
        for (int p = x; p <= Y; p++) {
          placements++;
          vector<Progression> only[2], both;  // through x only, through Y only, through both
          for (const auto& q : all) {
            if (q.first > p || q.last < p) continue;
            if (q.has(x) && q.has(Y)) both.push_back(q);
            else if (q.has(x)) only[0].push_back(q);
            else if (q.has(Y)) only[1].push_back(q);
          }
          Counts of_x(steps + 1), of_Y(steps + 1), common(steps + 1);
          for (const auto& q : only[0]) of_x[q.step]++;
          for (const auto& q : only[1]) of_Y[q.step]++;
          for (const auto& q : both) common[q.step]++;
          // Steps d >= 2. If d does not divide Y-x, the rows of the two residue classes exclude each other.
          auto nonunit = [&](const int64_t* a, const int64_t* b) {
            int64_t sum = 0;
            for (int d = 2; d <= steps; d++)
              sum += common[d] + ((Y - x) % d == 0 ? a[d] + b[d] : max(a[d], b[d]));
            return sum;
          };
          auto d0 = [](int64_t t) { return t - saving(1, t); };
          auto d1 = [](int64_t t) { return t - saving(2, t); };
          const int64_t J = common[1];
          const int64_t D = d0(J) + d1(of_x[1]) + d1(of_Y[1]) + nonunit(of_x.data(), of_Y.data());
          several = max(several, 3 + (n - 2) + V2 + V3 + 12 + D - B);
          if (x > n - 1 - Y) continue;  // reflection
          const int64_t fixed = 1 + (n - 2) + 2 * V3 + 15;
          one = max(one, fixed + D - B);
          if (fixed + D <= B) continue;
          critical++;
          // touching[s][(z n + j)(steps+1) + d]: slots of type s and step d that contain z or j
          Counts touching[2];
          for (int s = 0; s < 2; s++) {
            touching[s].assign(size_t(n) * n * (steps + 1), 0);
            for (const auto& q : only[s])
              for (int z = 0; z < n; z++)
                for (int j = 0; j < n; j++)
                  if (q.has(z) || q.has(j)) touching[s][(size_t(z) * n + j) * (steps + 1) + q.step]++;
          }
          Counts through(n);  // common intervals through each site
          for (const auto& q : both)
            if (q.step == 1)
              for (int z = 0; z < n; z++) through[z] += q.has(z);
          auto free_site = [&](int s) { return s != x && s != Y; };
          for (int z = 0; z < n; z++)
            for (int i = 0; i < n; i++)
              for (int j = 0; j < n; j++) {
                if (!free_site(z) || !free_site(i) || !free_site(j) || i == z || j == z) continue;
                choices++;
                const int64_t* a = &touching[0][(size_t(z) * n + j) * (steps + 1)];
                const int64_t* b = &touching[1][(size_t(z) * n + i) * (steps + 1)];
                const int64_t P = a[1], Q = b[1], rest = nonunit(a, b);
                const int64_t excess = fixed + d0(J) + d1(P) + d1(Q) + rest - B;
                if (excess <= 0) {
                  worst = max(worst, excess);
                  continue;
                }
                refined++;
                if (control) {
                  worst = max(worst, excess);
                  continue;
                }
                int64_t least = 0;  // strictness needs at least this many common intervals
                while (d0(least) < d0(J) - excess + 1) least++;
                auto b_of = [&](int v) { return saving(1, max<int64_t>(0, through[v] - (J - least))); };
                auto joint = [&](int second) {
                  return max<int64_t>(0, b_of(z) - 1) + max<int64_t>(0, b_of(second) - 2);
                };
                const int64_t at_x = max(saving(2, P), joint(j)), at_Y = max(saving(2, Q), joint(i));
                worst = max(worst, fixed + d0(J) + (P - at_x) + (Q - at_Y) + rest - B);
              }
        }
    printf("order %d placements %lld several %lld one %lld critical %lld choices %lld refined %lld", n,
           (long long)placements, (long long)several, (long long)one, (long long)critical,
           (long long)choices, (long long)refined);
    if (critical) printf(" worst %lld\n", (long long)worst);
    else puts(" worst -");
    fflush(stdout);
    if (several > 0 || worst > 0) passed = false;
    const int64_t row[4] = {placements, critical, choices, refined};
    for (int i = 0; i < 4; i++) total[i] += row[i];
  }
  printf("total placements %lld critical %lld choices %lld refined %lld\n", (long long)total[0],
         (long long)total[1], (long long)total[2], (long long)total[3]);
  return passed ? 0 : 1;
}
