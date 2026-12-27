// The catalogue of crooked rows with few intrinsic triples, computed by prefixes.
//
// usage: prefixes n k p [all]
//
// Lists every set R that contains 0, lies in 0..n-1, has at least k sites, is not an AP, and has
// fewer than p intrinsic triples. An intrinsic triple is one whose hull is not contained in R.
// Each output line has the bit mask of R, its number f of intrinsic triples, and |R| minus the
// length of a longest AP in R: the format of checker/check/common.
//
// The method differs from the one in the article, which extends a longest AP. The sites are added
// in increasing order. The hull of x < y < z lies in [x, z], so f is exact for every prefix and
// never decreases. The only pruning adds a lower bound for the triples still to come: deficit[j] is
// the least number of deficient pairs at an end of a crooked row with j other sites, computed here.
// With "all" there is no such bound.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Mask = unsigned __int128;
struct Row {
  Mask mask;
  int f, size;
};

int n, k, p;
int coprime_pairs[130];  // the number of pairs 1 <= i < j <= m with gcd(i, j) = 1
int deficit[40], rest[40];  // rest[s]: sum of deficit[j] for s <= j < k
int site[40];
vector<Row> smallest;  // the rows with exactly k sites

bool has(Mask b, int i) { return i >= 0 && (b >> i & 1); }

// The pairs x < y in the first s sites for which the hull of {x, y, z} is contained in the row.
int good_pairs(const int* x, int s, Mask b, int z) {
  int good = 0;
  for (int i = 0; i < s; i++) {
    const int d = z - x[i];
    int length = 1;
    for (int y = x[i] - d; has(b, y); y -= d) length++;
    good += coprime_pairs[length];
  }
  return good;
}

bool is_ap(const int* x, int s) {
  for (int i = 2; i < s; i++)
    if (x[i] - x[i - 1] != x[1] - x[0]) return false;
  return true;
}

// The least number of deficient pairs at the end 0 of a crooked row {0} + Y with |Y| = size.
struct Deficit {
  int size, cap, best, y[40];
  void search(int s, Mask b, int bad) {
    if (s == size) {
      bool ap = true;
      for (int i = 0; i < s; i++) ap = ap && y[i] == (i + 1) * y[0];
      if (!ap) best = min(best, bad);
      return;
    }
    for (int z = s ? y[s - 1] + 1 : 1; z <= n - (size - s); z++) {
      int now = bad;
      for (int i = 0; i < s; i++) {
        const int step = gcd(y[i], z);
        bool full = true;
        for (int w = step; w < z && full; w += step) full = has(b, w);
        now += !full;
      }
      if (now >= best || now > cap) continue;
      y[s] = z;
      search(s + 1, b | (Mask)1 << z, now);
    }
  }
  int least(int j) {
    size = j, best = 1000;
    for (cap = 0; best > cap; cap++) search(0, 0, 0);
    return best;
  }
};

void extend(int s, Mask b, int f) {
  if (s == k) {
    if (!is_ap(site, s)) smallest.push_back({b, f, s});
    return;
  }
  const int pairs = s * (s - 1) / 2, last = site[s - 1], top = n - (k - s);
  const int limit = p - rest[s + 1];  // a prefix that is not an AP needs f < limit
  auto add = [&](int z) {
    const int next = f + pairs - good_pairs(site, s, b, z);
    if (next > 0 && next >= limit) return;
    site[s] = z;
    extend(s + 1, b | (Mask)1 << z, next);
  };
  if (f + pairs < limit || f + pairs == 0) {
    for (int z = last + 1; z <= top; z++) add(z);
    return;
  }
  // At least one pair must be good, so z continues the step between two sites.
  Mask next = 0;
  for (int i = 0; i < s; i++)
    for (int j = i + 1; j < s; j++) {
      const int z = 2 * site[j] - site[i];
      if (z > last && z <= top) next |= (Mask)1 << z;
    }
  for (int z = last + 1; z <= top; z++)
    if (has(next, z)) add(z);
}

vector<int> sites(Mask b) {
  vector<int> v;
  for (int i = 0; i < 128; i++)
    if (has(b, i)) v.push_back(i);
  return v;
}

// f and the length of a longest AP, straight from the definitions.
pair<int, int> by_definition(Mask b) {
  const vector<int> v = sites(b);
  const int t = v.size();
  int f = 0, longest = 2;
  for (int i = 0; i < t; i++)
    for (int j = i + 1; j < t; j++)
      for (int l = j + 1; l < t; l++) {
        const int step = gcd(v[j] - v[i], v[l] - v[i]);
        bool full = true;
        for (int w = v[i]; w <= v[l] && full; w += step) full = has(b, w);
        if (full) longest = max(longest, (v[l] - v[i]) / step + 1);
        else f++;
      }
  return {f, longest};
}

string decimal(Mask v) {
  string s;
  do s += char('0' + (int)(v % 10)); while (v /= 10);
  return {s.rbegin(), s.rend()};
}

int main(int argc, char** argv) {
  if (argc < 4) return fprintf(stderr, "usage: prefixes n k p [all]\n"), 2;
  n = atoi(argv[1]), k = atoi(argv[2]), p = atoi(argv[3]);
  if (n > 120 || k < 4 || k > 12) return 2;
  for (int j = 2; j < 130; j++) {
    coprime_pairs[j] = coprime_pairs[j - 1];
    for (int i = 1; i < j; i++) coprime_pairs[j] += gcd(i, j) == 1;
  }
  if (argc == 4) {
    Deficit d;
    for (int j = k - 1; j >= 2; j--) rest[j] = rest[j + 1] + (deficit[j] = d.least(j));
  }
  extend(1, 1, 0);
  // Without its last site a larger row is a row of the list or an AP.
  vector<Row> all = smallest, current = smallest;
  for (int t = k; t < n; t++) {
    vector<Row> next;
    auto grow = [&](Mask b, int f) {
      const vector<int> v = sites(b);
      for (int z = v.back() + 1; z < n; z++) {
        const int now = f + t * (t - 1) / 2 - good_pairs(v.data(), t, b, z);
        if (now > 0 && now < p) next.push_back({b | (Mask)1 << z, now, t + 1});
      }
    };
    for (const Row& r : current) grow(r.mask, r.f);
    for (int d = 1; (t - 1) * d < n; d++) {
      Mask b = 0;
      for (int i = 0; i < t; i++) b |= (Mask)1 << i * d;
      grow(b, 0);
    }
    all.insert(all.end(), next.begin(), next.end());
    current = next;
  }
  sort(all.begin(), all.end(), [](const Row& a, const Row& b) { return a.mask < b.mask; });
  for (size_t i = 0; i < all.size(); i++) {
    const auto [f, longest] = by_definition(all[i].mask);
    const bool repeated = i && all[i].mask == all[i - 1].mask;
    if (repeated || f != all[i].f || f <= 0 || f >= p) return fprintf(stderr, "wrong row\n"), 1;
    printf("%s %d %d\n", decimal(all[i].mask).c_str(), f, all[i].size - longest);
  }
}
