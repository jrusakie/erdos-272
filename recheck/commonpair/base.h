// Basic tables for a board {0,...,n-1}.  Written from the text of sections 2, 4-7, 16, 19.
#pragma once
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <array>
#include <string>
#include <map>
#include <set>
using namespace std;
typedef long long ll;
static inline ll tau(ll z) { return z > 0 ? z * (z + 1) / 2 : 0; }
// pairs 0<=i<A, 0<=j<D with 1+i+j>=k
static inline ll Rc(ll A, ll D, ll k) {
  if (A <= 0 || D <= 0) return 0;
  return A * D - tau(k - 1) + tau(k - 1 - A) + tau(k - 1 - D) - tau(k - 1 - A - D);
}
static inline ll Sst(ll L, ll k) {
  ll s = 0;
  for (ll j = max(1LL, k); j <= L; j++) s += min(j, L + 1 - j);
  return s;
}
static inline ll fdiv(ll a, ll b) {
  ll q = a / b;
  if ((a % b) && ((a < 0) != (b < 0))) q--;
  return q;
}
static inline ll choose2(ll x) { return x < 2 ? 0 : x * (x - 1) / 2; }
static inline ll Bn(ll n) { return 1 + n * (n - 1) / 2 + (n - 1) / 4; }
static inline int cutoff(int n) { // s < cutoff
  if (n <= 30) return 10;
  if (n <= 54) return 14;
  if (n <= 64) return 15;
  if (n <= 74) return 16;
  if (n <= 79) return 17;
  if (n <= 151) return 18;
  if (n <= 249) return 28;
  return 30;
}

// ---- weights of exterior pairs relative to a root ----
struct Prem {
  int u, v, j;
};
// cls: 0 -> rows >=4 ; 5..9 -> rows >= that size.
static vector<Prem> premiums(int cls) {
  vector<Prem> T5 = {{-2, 3, 1}, {-1, 4, 1}, {1, 4, 1}, {1, 6, 2}, {3, 4, 1}};
  vector<Prem> T7 = {{-2, 3, 1}, {-1, 4, 3}, {-1, 9, 1}, {1, 6, 4}, {3, 8, 1}, {3, 10, 2}, {4, 9, 1}, {7, 12, 1}};
  if (cls == 0) {
    auto t = T5;
    t.push_back({-1, 2, 1});
    return t;
  }
  if (cls == 1) return {{1, 4, 1}, {1, 6, 1}, {-1, 2, 1}}; // lem:double, two per row
  if (cls == 5) return T5;
  if (cls == 6) {
    auto t = T7;
    t.push_back({-2, 3, 1});
    t.push_back({2, 9, 1});
    return t;
  }
  if (cls == 7) {
    auto t = T7;
    t.push_back({-2, 5, 1});
    t.push_back({5, 8, 1});
    t.push_back({7, 12, 1});
    return t;
  }
  if (cls == 8)
    return {{-2, 3, 1}, {-2, 5, 1}, {-1, 4, 2}, {-1, 6, 1}, {1, 6, 2}, {1, 14, 1},
            {2, 9, 1},  {3, 8, 2},  {3, 10, 2}, {4, 15, 1}, {5, 8, 1}, {5, 12, 2}};
  if (cls == 9)
    return {{-3, 4, 2}, {-2, 5, 3}, {-1, 4, 1}, {-1, 6, 2}, {1, 6, 2},  {1, 8, 3}, {1, 9, 1},
            {1, 12, 2}, {3, 10, 4}, {4, 9, 1},  {5, 12, 2}, {7, 18, 1}, {9, 14, 1}};
  abort();
}
// least weight of a crooked row at distance one / at least two
static void rates(int cls, int &d1, int &d2) {
  switch (cls) {
  case 0:
    d1 = 2;
    d2 = 3;
    break;
  case 1:
    d1 = 2;
    d2 = 2;
    break;
  case 5:
    d1 = 3;
    d2 = 4;
    break;
  case 6:
    d1 = 4;
    d2 = 6;
    break;
  case 7:
    d1 = 5;
    d2 = 8;
    break;
  case 8:
    d1 = 5;
    d2 = 10;
    break;
  case 9:
    d1 = 6;
    d2 = 12;
    break;
  default:
    abort();
  }
}
static int pairWeight(const vector<Prem> &T, int x, int y) { // x!=y nonzero; 0 if {0,x,y} is a progression
  if (x + y == 0 || x == 2 * y || y == 2 * x) return 0;
  int g = std::gcd(abs(x), abs(y));
  int a = x / g, b = y / g;
  int w = 1;
  for (auto &t : T)
    if ((a == t.u && b == t.v) || (b == t.u && a == t.v) || (a == -t.u && b == -t.v) || (b == -t.u && a == -t.v))
      w += t.j;
  return w;
}
struct RootTab {
  int N;
  vector<ll> S; // S[a][b]: weight inside the window [-a,b]
  ll at(int a, int b) const { return S[a * (N + 1) + b]; }
  void build(int N_, int cls) {
    N = N_;
    S.assign((N + 1) * (N + 1), 0);
    auto T = premiums(cls);
    // add shells
    for (int a = 0; a <= N; a++)
      for (int b = 0; a + b <= N; b++) { // only windows on the board
        if (a == 0 && b == 0) continue;
        ll v;
        if (b > 0) {
          v = at(a, b - 1);
          for (int x = -a; x < b; x++)
            if (x) v += pairWeight(T, x, b);
        } else {
          v = at(a - 1, 0);
          for (int x = -a + 1; x < 0; x++) v += pairWeight(T, -a, x);
        }
        S[a * (N + 1) + b] = v;
      }
  }
};
