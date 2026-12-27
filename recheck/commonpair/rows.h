// Explicit rows as bit sets, and a closed count of the progressions compatible with a row.
#pragma once
#include "base.h"
typedef unsigned __int128 u128;
static inline int lowb(u128 x) {
  uint64_t l = (uint64_t)x;
  return l ? __builtin_ctzll(l) : 64 + __builtin_ctzll((uint64_t)(x >> 64));
}
static inline int highb(u128 x) {
  uint64_t h = x >> 64;
  return h ? 127 - __builtin_clzll(h) : 63 - __builtin_clzll((uint64_t)x);
}
static inline int popc(u128 x) {
  return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}
static inline u128 bit(int i) { return (u128)1 << i; }
static inline bool isAP(u128 x) { // nonempty set; true for one or two sites
  u128 y = x & (x - 1);
  if (!y) return true;
  int a = lowb(x), b = lowb(y);
  int d = b - a;
  return ((x << d) & x) == y;
}
static inline bool meets(u128 a, u128 b) {
  u128 t = a & b;
  return t && isAP(t);
}
struct Row {
  u128 s;
  int size;
  int po, ge;
};
struct Board {
  int n, h, c, s, k; // rows shorter than s contain h; all rows span c; genuine rows have size>=k
  // number of progressions of pitch d in class e, spanning c, compatible with the sorted set R restricted to the
  // class positions are given in line units
  ll classCount(const int *x, int m, int d, int e) const { // x: sites of R in the class (sorted), m>=1
    int len = (n - 1 - e) / d + 1;
    int cl = (c - e) >= 0 ? (c - e) / d : -1; // last start index <=c
    if (cl < 0) return 0;
    int cr = (c - e + d - 1) / d;
    if (cr >= len) return 0;
    if (c < e) return 0;
    int hi = ((h - e) % d == 0 && h >= e) ? (h - e) / d : -1;
    int y[128];
    for (int i = 0; i < m; i++) y[i] = (x[i] - e) / d;
    ll tot = 0;
    for (int i = 0; i < m; i++) {
      int lo = i ? y[i - 1] + 1 : 0;
      int a0 = lo, a1 = min(y[i], cl);
      if (a0 > a1) continue;
      int step = 0;
      for (int j = i; j < m; j++) {
        if (j == i + 1)
          step = y[j] - y[i];
        else if (j > i + 1 && y[j] - y[j - 1] != step)
          break;
        int b1 = j + 1 < m ? y[j + 1] - 1 : len - 1, b0 = max(y[j], cr);
        if (b0 > b1) continue;
        // starts in [a0,a1], ends in [b0,b1]
        auto cnt = [&](int A0, int A1, int B0, int B1, int mn) -> ll {
          if (A0 > A1 || B0 > B1) return 0;
          return Rc(A1 - A0 + 1, B1 - B0 + 1, mn - (B0 - A1));
        };
        if (hi < 0)
          tot += cnt(a0, a1, b0, b1, max(k, s));
        else { // containing hi: start<=hi<=end
          ll in1 = cnt(a0, min(a1, hi), max(b0, hi), b1, k);
          ll in2 = cnt(a0, min(a1, hi), max(b0, hi), b1, max(k, s));
          ll all = cnt(a0, a1, b0, b1, max(k, s));
          tot += all - in2 + in1;
        }
      }
    }
    return tot;
  }
};
