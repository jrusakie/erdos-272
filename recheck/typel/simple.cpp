// The finite data in the proof of lemma five:105 (five/quintuples.tex): the board has 36 sites, and x is
// a site of the left half. Only these data are checked, not the rest of the lemma.
//
// usage: simple [control]        control: the thresholds are lowered by one; the partners must change
//
// Written from the text; whether before or after reading the author's program was not recorded.
//
// Join u and v if x, u, v form an AP in some order. A and B are quintuples that miss x, j is the size of
// their intersection and t the number of edges between their differences. X is A without one site y. For
// each X, the program lists the neighbours in X of the other sites. For each part S of X with 5-j sites
// it gives the greatest t, the greatest t if only 4-j sites have an edge, and the number of partners: the
// pairs of S = A - B and B - A with t at least the threshold, for all S together.
#include <algorithm>
#include <cstdio>
#include <functional>
#include <set>
#include <utility>
#include <vector>
using namespace std;
const int N = 36;

bool ap(int a, int b, int c) {
  return a != b && b != c && a != c && (2 * a == b + c || 2 * b == a + c || 2 * c == a + b);
}
int size(int set) { return __builtin_popcount(set); }

int main(int argc, char**) {
  const bool control = argc > 1;
  const int expected[4][4] = {{}, {10, 8, 9, 3}, {7, 5, 7, 2}, {4, 2, 4, 3}};
  int most[4] = {}, one_fewer[4] = {}, partners[4] = {};
  set<vector<int>> multisets;
  long edge_pairs = 0, both_completions = 0;
  for (int x = 0; x < N / 2; x++) {
    bool edge[N][N];
    vector<pair<int, int>> edges;
    for (int a = 0; a < N; a++)
      for (int b = 0; b < N; b++) {
        edge[a][b] = ap(x, a, b);
        if (a < b && edge[a][b]) edges.push_back({a, b});
      }
    // Disjoint edges aa', bb': completions of ab and a'b' by one site, and of ab' and a'b by one site.
    for (size_t i = 0; i < edges.size(); i++)
      for (size_t j = i + 1; j < edges.size(); j++) {
        const auto [a, a1] = edges[i];
        const auto [b, b1] = edges[j];
        if (a == b || a == b1 || a1 == b || a1 == b1) continue;
        edge_pairs++;
        bool first = false, second = false;
        for (int u = 0; u < N; u++) {
          first |= ap(a, b, u) && ap(a1, b1, u);
          second |= ap(a, b1, u) && ap(a1, b, u);
        }
        both_completions += first && second;
      }
    int X[4];
    for (X[0] = 0; X[0] < N; X[0]++)
      for (X[1] = X[0] + 1; X[1] < N; X[1]++)
        for (X[2] = X[1] + 1; X[2] < N; X[2]++)
          for (X[3] = X[2] + 1; X[3] < N; X[3]++) {
            if (find(X, X + 4, x) != X + 4) continue;
            vector<pair<int, int>> neighbours;  // (set of neighbours in X, site)
            vector<int> sets;
            for (int u = 0; u < N; u++) {
              if (u == x || find(X, X + 4, u) != X + 4) continue;
              int set = 0;
              for (int i = 0; i < 4; i++) set |= edge[u][X[i]] << i;
              if (set) neighbours.push_back({set, u}), sets.push_back(set);
            }
            sort(sets.begin(), sets.end());
            multisets.insert(sets);
            for (int j = 1; j <= 3; j++) {
              const int wanted = 5 - j, threshold = expected[j][2] - control;
              int count = 0;
              for (int S = 0; S < 16; S++) {
                if (size(S) != wanted) continue;
                vector<pair<int, int>> degree;
                for (const auto& [set, u] : neighbours)
                  if (set & S) degree.push_back({size(set & S), u});
                sort(degree.rbegin(), degree.rend());
                int t = 0;
                for (int i = 0; i < wanted - 1 && i < (int)degree.size(); i++) t += degree[i].first;
                one_fewer[j] = max(one_fewer[j], t);
                if ((int)degree.size() < wanted) continue;
                t += degree[wanted - 1].first;
                most[j] = max(most[j], t);
                function<void(int, int, int)> choose = [&](int from, int taken, int sum) {
                  if (taken == wanted) {
                    count += sum >= threshold;
                    return;
                  }
                  for (int i = from; i < (int)degree.size(); i++) {
                    if (sum + degree[i].first * (wanted - taken) < threshold) break;
                    choose(i + 1, taken + 1, sum + degree[i].first);
                  }
                };
                if (t >= threshold) choose(0, 0, 0);
              }
              partners[j] = max(partners[j], count);
            }
          }
  }
  bool same = multisets.size() == 1653 && edge_pairs == 5379 && both_completions == 0;
  for (int j = 1; j <= 3; j++) {
    printf("j %d largest t %d, with one site fewer %d, threshold %d, partners %d\n", j, most[j], one_fewer[j],
           expected[j][2] - control, partners[j]);
    same &= most[j] == expected[j][0] && one_fewer[j] == expected[j][1] && partners[j] == expected[j][3];
  }
  printf("multisets %zu, disjoint edges %ld, with both completions %ld: %s\n", multisets.size(), edge_pairs,
         both_completions, same ? "as in the article" : "NOT as in the article");
  puts(same ? "PASS" : "FAIL");
  return same ? 0 : 1;
}
