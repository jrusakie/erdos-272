// An independent reader of the certificates checker/check/five/rows<n>.xz, n = 20..27: the numbers
// Phi used by five:quartet and five:pair (five/moments.tex).
//
// usage: occupancy N < decompressed stream
//
// Written from five/occupancy.tex. All triples have weight one. The candidate rows, their gains and
// the costs of the hulls are generated here; every inequality is checked before it is used. The
// bound for a record is the right side of five:residue, rounded down.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using Row = uint32_t;
using ll = int64_t;
using Wide = __int128;
#define REQUIRE(condition)                                                            \
  do {                                                                                \
    if (!(condition)) printf("REFUSED at line %d: %s\n", __LINE__, #condition), exit(1); \
  } while (0)

int n;
Row triple_hull[27][27][27];

int size(Row x) { return __builtin_popcount(x); }
int low(Row x) { return __builtin_ctz(x); }
int step(Row x) { return low(x & (x - 1)) - low(x); }

Row progression(int first, int last, int d) {
  Row out = 0;
  for (int i = first; i <= last; i += d) out |= 1u << i;
  return out;
}

bool is_ap(Row x) {
  if (!x) return false;
  if (!(x & (x - 1))) return true;
  int last = 31 - __builtin_clz(x), d = step(x);
  return (last - low(x)) % d == 0 && progression(low(x), last, d) == x;
}

// Rows of size at least `least` with f < cap, where f counts the triples whose hull is missing.
vector<pair<Row, int>> rows;
void enumerate(Row x, int last, int f, int cap, int least) {
  if (size(x) >= least) rows.push_back({x, f});
  for (int z = last + 1; z < n; z++) {
    Row y = x | 1u << z;
    int g = f;
    for (Row p = x; p && g < cap; p &= p - 1)
      for (Row q = p & (p - 1); q; q &= q - 1) g += (triple_hull[low(p)][low(q)][z] & ~y) != 0;
    if (g < cap) enumerate(y, z, g, cap, least);
  }
}

// The gains, in units of 1/grid. Quartets and crooked quintuples have reduced prices.
struct Prices {
  int grid = 1;
  vector<pair<Row, ll>> gain;
};

Prices prices(int least) {
  rows.clear();
  for (int i = 0; i < n; i++) enumerate(1u << i, i, 0, n <= 23 ? 9 : 15, least);
  Prices out;
  int near = 0, far = 0;  // additions, in sixteenths, for crooked quintuples
  if (n > 23 && least == 4) near = n < 26 ? 17 : 21, far = n < 26 ? 5 : 6, out.grid = 16;
  if (n > 23 && least == 5) near = n == 27 ? 8 : 0, out.grid = 2;
  for (auto [x, f] : rows) {
    ll price;  // in sixteenths
    if (n <= 23) price = size(x) == 4 ? 48 : 144;
    else if (size(x) == 4) price = 48;
    else if (size(x) > 5 || is_ap(x)) price = 240;
    else {
      bool has_core = false;  // four sites in progression
      for (Row z = x; z; z &= z - 1) has_core |= is_ap(x ^ (z & -z));
      price = has_core ? 192 + near : 144 + far * max(0, 9 - f);
    }
    REQUIRE(price * out.grid % 16 == 0);
    ll value = price * out.grid / 16 - out.grid * f;
    if (value > 0) out.gain.push_back({x, value});
  }
  return out;
}

// The stream: integers in base 128, least digit first.
vector<unsigned char> bytes;
size_t at = 0;
ll number() {
  ll value = 0;
  for (int shift = 0;; shift += 7) {
    REQUIRE(at < bytes.size() && shift < 63);
    int b = bytes[at++];
    value |= (ll)(b & 127) << shift;
    if (b < 128) return value;
  }
}
vector<ll> increasing() {
  vector<ll> out;
  ll value = 0;
  for (ll k = number(); k; k--) out.push_back(value += number());
  return out;
}

// Can the variables a and b not both be one? Rows are positive, hulls negative.
bool conflict(ll a, ll b) {
  if (a < 0 && b < 0) return false;
  Row common = (Row)llabs(a) & (Row)llabs(b);
  if (a < 0 || b < 0) return common && !is_ap(common);
  return a != b && !is_ap(common);
}

int main(int argc, char** argv) {
  if (argc < 2) return 2;
  n = atoi(argv[1]);
  for (int c; (c = getchar()) != EOF;) bytes.push_back(c);
  map<Row, ll> hull_cost;
  ll D = 0;
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++)
      for (int c = b + 1; c < n; c++) {
        triple_hull[a][b][c] = progression(a, c, gcd(b - a, c - b));
        if (b - a != c - b) hull_cost[triple_hull[a][b][c]]++, D++;
      }

  const ll residues = 1ll << n;  // names from here on are residues
  map<int, map<int, ll>> bound;  // by least size and pivot
  map<int, Prices> by_size;
  map<int, ll> checked;
  while (at < bytes.size()) {
    const int least = number();
    number();
    const ll lo = number(), hi = number();
    for (int i = 0; i < 3; i++) number();  // not needed here
    const ll scale = number(), count = number();
    REQUIRE(lo <= hi && hi < n && scale > 0 && (least == 4 || least == 5));
    if (!by_size.count(least)) by_size[least] = prices(least);
    const Prices& p = by_size[least];
    REQUIRE(scale % p.grid == 0);

    // Variables: hulls in decreasing order, rows in increasing order, residues.
    vector<ll> name;
    vector<Wide> left;  // what is left of the objective, times the scale
    for (auto it = hull_cost.rbegin(); it != hull_cost.rend(); ++it) {
      name.push_back(-(ll)it->first);
      left.push_back(-(Wide)scale * it->second);
    }
    vector<pair<Row, ll>> active;
    ll period = 1;
    for (auto& [x, value] : p.gain)
      if ((x >> lo) && (x & ((2u << hi) - 1))) {
        active.push_back({x, value});
        if (is_ap(x)) period = lcm(period, (ll)step(x));
      }
    sort(active.begin(), active.end());
    for (auto& [x, value] : active) name.push_back(x), left.push_back((Wide)value * (scale / p.grid));
    const size_t first_residue = name.size();
    for (ll r = 0; r < period; r++) name.push_back(residues + r), left.push_back(0);

    Wide total = 0;
    for (ll i = 0; i < count; i++) {
      const ll m = number(), kind = number();
      vector<ll> P, Q;  // sum over P - sum over Q <= 0 or 1
      REQUIRE(m > 0 && kind <= 4);
      if (kind <= 2) P = increasing(), Q = increasing();
      if (kind == 4) P = {number()};
      for (ll v : P) REQUIRE(v < (ll)name.size());
      for (ll v : Q) REQUIRE(v < (ll)name.size());
      REQUIRE(kind != 2);  // not used at these orders
      if (kind <= 1) {     // a clique, at most one hull (0) or at most one (1)
        REQUIRE(!P.empty());
        for (size_t a = 0; a < P.size(); a++) {
          REQUIRE(name[P[a]] < residues);
          for (size_t b = 0; b < a; b++) REQUIRE(conflict(name[P[a]], name[P[b]]));
        }
        if (kind == 0) {
          REQUIRE(Q.size() == 1 && name[Q[0]] < 0);
          for (ll v : P) REQUIRE(!((Row)-name[Q[0]] & ~(Row)llabs(name[v])));
        } else {
          REQUIRE(Q.empty());
          total += m;
        }
      } else if (kind == 3) {  // at most one residue
        for (size_t v = first_residue; v < name.size(); v++) P.push_back(v);
        total += m;
      } else {  // a genuine row needs a residue of its class
        const ll x = name[P[0]];
        REQUIRE(x > 0 && x < residues && is_ap((Row)x));
        const int d = step((Row)x);
        REQUIRE(period % d == 0);
        for (ll r = low((Row)x) % d; r < period; r += d) Q.push_back(first_residue + r);
      }
      for (ll v : P) left[v] -= m;
      for (ll v : Q) left[v] += m;
    }
    for (Wide value : left) total += max(value, (Wide)0);
    checked[least] += count;
    for (ll pivot = lo; pivot <= hi; pivot++) {
      auto [it, fresh] = bound[least].emplace(pivot, (ll)(total / scale));
      if (!fresh) it->second = min(it->second, (ll)(total / scale));
    }
  }
  REQUIRE(!bound.empty());
  for (auto& [least, by_pivot] : bound) {
    ll most = 0;
    for (int pivot = 0; pivot < (n + 1) / 2; pivot++) {  // the others follow by reflection
      REQUIRE(by_pivot.count(pivot));
      most = max(most, by_pivot[pivot]);
    }
    printf("n=%d least size %d: D=%lld, %zu candidate rows, floor of Phi at most %lld, %lld inequalities checked\n",
           n, least, (long long)D, by_size[least].gain.size(), (long long)most, (long long)checked[least]);
  }
}
