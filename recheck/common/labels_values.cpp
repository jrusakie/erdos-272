// Reads "n m p s K g" per line; prints per pitch A0 A1 cap low U C r q, then E(0) E(6) E(10).
#include "labels_text.hpp"
int main() {
  long long n, m, p, s, K, g; using namespace sec8;
  while (scanf("%lld %lld %lld %lld %lld %lld", &n, &m, &p, &s, &K, &g) == 6) {
    long long D = (n - 1) / (K - 1);
    for (long long d = 1; d <= D; d++) { Prof z = prof(n, m, p, s, K, d); long long a1 = A1(n, m, p, K, d, g), a0 = d % 2 ? a1 : std::min(a1, mid(n, m, p, K, d));
      printf("%lld %lld %lld %lld %lld %lld %lld %lld ", a0, a1, z.cap, z.low, z.U, z.C, z.r, z.q); }
    printf("%lld %lld %lld\n", Ex(n, m, p, s, K, 0), Ex(n, m, p, s, K, 6), Ex(n, m, p, s, K, 10)); fflush(stdout);
  }
}
