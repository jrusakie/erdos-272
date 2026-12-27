// Bounds from the first contact with witnesses: large.tex, paragraphs "Charges from the witnesses"
// and "Small classes with few intersection sizes".
#pragma once
#include "base.h"

// z single sites met in order: the first with a list of `first` sites, the others with `others`.
inline vector<Block> chain(int first, int others, int z, int m) {
  vector<Block> v;
  for (int i = 0; i < z; i++) v.push_back({i, 1, i ? others : first, m});
  return v;
}
// Two witnesses of sizes t and k that meet in z sites. The smallest row that misses a pair has size
// r, the smallest that misses a point size s.
inline ll overlap(int n, int m, int r, int s, ll p, int q, int t, int k, int z) {
  const int a = t - z, b = k - z;
  auto with = [&](vector<Block> v, int e, int A, int B) {
    if (A > 0 && B > 0) v.push_back({e, A, B, m});
    return block_sum(n, q, v, p, m);
  };
  const ll direct = with(chain(s, s, z, m), z, a, b), ordered = with(chain(s, r - 1, z, m), z, a, b);
  const vector<Block> longer = chain(s, r - 1, z + 1, m);
  const ll missed = min({with({Block{0, z, r, m}}, z, a, b), with(longer, z + 1, a - 1, b), with(longer, z + 1, a, b - 1)});
  return min(direct, max(ordered, missed));
}
// Two witnesses of size t that meet in z sites, one of which is distinguished.
inline ll distinguished(int n, int k, int b, int s, ll p, int q, int t, int z) {
  ll best = 0;
  for (int i = 1; i < z; i++) {
    vector<Block> v;
    for (int j = 0; j < z; j++) v.push_back({j, 1, j >= i ? b - i : i == 1 ? s : b, k});
    v.push_back({z, t - z, t - z, k});
    best = max(best, block_sum(n, q, v, p, k));
  }
  return best;
}
// All rows of size at least k, with witnesses of size at most M and b and omitters of size at most s.
inline ll total(int n, int k, int M, int b, int s, ll p, int q) {
  ll two = 0;
  for (int z = 1; z < min(M, b - 1); z++) two = max(two, overlap(n, k, b, s, p, q, M, b, z));
  return min(block_sum(n, q, chain(s, b - 1, M, k), p, k), two);
}
// The same when every row shorter than L contains a common site, for b < L.
inline ll common(int n, int k, int M, int b, int L, int s, ll p, int q) {
  assert(b < L);
  const int longer = max(k, L);
  auto blocks = [&](int z) {
    vector<Block> v{{0, 1, s, k}};
    for (int i = 1; i < z; i++) v.push_back({i, 1, b - 1, longer});
    return v;
  };
  const ll one = block_sum(n, q, blocks(M), p, k);
  ll two = -INF;
  for (int z = 1; z <= min(M - 1, b - 2); z++) {
    vector<Block> v = blocks(z);
    v.push_back({z, M - z, b - z, longer});
    two = max(two, block_sum(n, q, v, p, k));
  }
  return two == -INF ? one : min(one, two);
}
// First contacts with the rough correction.
inline ll rough_contacts(int n, int M, int b, int s, int q) {
  const auto& sums = rough_sums(q);
  auto at = [&](int i, int t) {
    const int v = min(t, n - i - 1);
    return (ll)v * (n - i - 2) - choose2(v) + sums[v];
  };
  ll total = at(0, s);
  for (int i = 1; i < M; i++) total += at(i, b - 1);
  return total;
}
