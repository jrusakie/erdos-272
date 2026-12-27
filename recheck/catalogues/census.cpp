// The tables of rows with few intrinsic triples used for the orders 20 to 27, from the definition.
//
// usage: census all n limit       every row with at least 3 sites and fewer than limit triples
//        census anchor n limit    for each h <= (n-1)/2, the rows with at least 4 sites that contain
//                                 h and have fewer than limit intrinsic triples through h
//
// The first table is computed by removing the largest site of a row, the second by a direct count.
// checker/check/twenties/census.rs uses signed subset sums instead. The output has the same binary
// format: 32-bit little-endian words mask + (count << n), with a zero word after each table.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Row = uint32_t;

int n, limit;
Row hull[27][27][27];  // for i < j < k

void put(Row v) {
  for (int shift = 0; shift < 32; shift += 8) putchar(v >> shift & 255);
}

Row hull_of(int a, int b, int c) {
  if (a > b) swap(a, b);
  if (b > c) swap(b, c);
  if (a > b) swap(a, b);
  return hull[a][b][c];
}

// Intrinsic triples of r through z, with the other two sites in others; stops at the limit.
int triples(Row r, int z, Row others, int count) {
  for (Row y = others; y && count < limit; y &= y - 1)
    for (Row x = y & (y - 1); x && count < limit; x &= x - 1)
      count += (hull_of(__builtin_ctz(y), __builtin_ctz(x), z) & ~r) != 0;
  return count;
}

int main(int argc, char** argv) {
  if (argc != 4) return fprintf(stderr, "usage: census all|anchor n limit\n"), 2;
  n = atoi(argv[2]), limit = atoi(argv[3]);
  if (n < 3 || n > 27 || limit < 1 || limit > 30) return 2;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      for (int k = j + 1; k < n; k++)
        for (int z = i, step = gcd(j - i, k - j); z <= k; z += step) hull[i][j][k] |= 1u << z;
  if (argv[1] == string("all")) {
    vector<uint8_t> count((size_t)1 << n, 0);
    for (Row r = 1; r < 1u << n; r++) {
      const int top = 31 - __builtin_clz(r);
      const Row q = r ^ 1u << top;
      count[r] = triples(r, top, q, count[q]);
      if (count[r] < limit && __builtin_popcount(r) >= 3) put(r | (Row)count[r] << n);
    }
    put(0);
  } else {
    for (int h = 0; h <= (n - 1) / 2; h++) {
      for (Row r = 0; r < 1u << n; r++) {
        if (!(r >> h & 1) || __builtin_popcount(r) < 4) continue;
        const int c = triples(r, h, r ^ 1u << h, 0);
        if (c < limit) put(r | (Row)c << n);
      }
      put(0);
    }
  }
  return fflush(stdout) || ferror(stdout);
}
