// Sets R with least site 0 and at least k of n sites, such that f(R) < p.
//
// usage: rows N K P        output lines: high and low halves of the bit mask, f(R)
//
// f(R) counts the triples in R that are not APs and whose hull, the smallest AP that contains them, is
// not in R (section 17.1 of the article). Sites are added in increasing order. A new largest site cannot
// fill a hole of an earlier hull, so f of the initial part is a lower bound.
#include <cstdio>
#include <cstdlib>
#include <numeric>

int n, k, p, size = 1, site[128];
bool in[256];

int new_triples(int z) {
  int count = 0;
  for (int i = 0; i < size; i++)
    for (int j = 0; j < i; j++) {
      const int x = site[j], y = site[i], g = std::gcd(y - x, z - y);
      bool full = true;
      for (int u = x + g; u < z && full; u += g) full = in[u];
      if (!full && ++count >= p) return count;
    }
  return count;
}

void extend(int f) {
  if (size >= k) {
    unsigned long long half[2] = {};
    for (int i = 0; i < size; i++) half[site[i] / 64] |= 1ull << site[i] % 64;
    printf("%llu %llu %d\n", half[1], half[0], f);
  }
  for (int z = site[size - 1] + 1; z < n; z++) {
    const int more = new_triples(z);
    if (f + more >= p) continue;
    site[size++] = z, in[z] = true;
    extend(f + more);
    in[z] = false, size--;
  }
}

int main(int argc, char** argv) {
  if (argc != 4) return 2;
  n = atoi(argv[1]), k = atoi(argv[2]), p = atoi(argv[3]);
  if (n < 1 || n > 128) return 2;
  in[0] = true;
  extend(0);
}
