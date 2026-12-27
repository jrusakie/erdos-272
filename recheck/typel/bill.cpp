// The debit E(n,k,p,q) of section 20.1 (six.tex): classes of rows, any two of which are incompatible.
//
// usage: bill N <LIST        input lines: gain, high and low halves of the bit mask of a set with least site 0
//
// All translates on N sites are taken in order of decreasing gain and then increasing mask. Each goes
// to the first class in which it is incompatible with every row, that is, the intersections are empty or
// not APs. A legal family has at most one row of each class, so the sum of the first gains is a bound.
// Output: the sum, the number of classes, the number of translates.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
using namespace std;
using Set = unsigned __int128;

bool ap(Set m) {
  int last = -1, step = 0;
  for (; m; m &= m - 1) {
    const uint64_t half = uint64_t(m);
    const int x = half ? __builtin_ctzll(half) : 64 + __builtin_ctzll(uint64_t(m >> 64));
    if (last >= 0 && step && x - last != step) return false;
    if (last >= 0) step = x - last;
    last = x;
  }
  return last >= 0;
}

int main(int argc, char** argv) {
  if (argc != 2) return 2;
  const int n = atoi(argv[1]);
  vector<pair<long long, Set>> rows;
  long long gain;
  unsigned long long high, low;
  while (scanf("%lld %llu %llu", &gain, &high, &low) == 3) {
    const Set shape = (Set)high << 64 | low;
    int length = 128;
    while (!(shape >> (length - 1) & 1)) length--;
    for (int j = 0; j + length <= n; j++) rows.push_back({gain, shape << j});
  }
  sort(rows.begin(), rows.end(), [](const auto& x, const auto& y) {
    return x.first != y.first ? x.first > y.first : x.second < y.second;
  });
  vector<vector<Set>> classes;
  long long sum = 0;
  for (const auto& [value, row] : rows) {
    auto compatible = [row = row](Set x) { return ap(x & row); };
    size_t i = 0;
    while (i < classes.size() && any_of(classes[i].rbegin(), classes[i].rend(), compatible)) i++;
    if (i == classes.size()) classes.push_back({}), sum += value;
    classes[i].push_back(row);
  }
  printf("%lld %zu %zu\n", sum, classes.size(), rows.size());
}
