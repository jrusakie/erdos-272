// An independent reader of the certificates checker/check/twenties/data/{price,supports}<n>-0.xz.
//
// usage: certificates N price|supports < decompressed stream
//
// price, n = 20..22: the numbers D_n of twenties:light (twenties/links.tex).
// supports, n = 21..27: the bounds b of twenties:b and L_n of twenties:root (twenties/supports.tex).
// Written from five/occupancy.tex, charts.tex and the files above. The rows, their gains and the
// costs of the hulls are generated here, and each inequality of a certificate is checked before it
// is used. The bound is then the right side of five:residue.
//
// Levels: 0 price, one site of weight five; 1 the same for supports; 2 a pair of weight two;
// 3 an AP triple of weight two; 5 no support (n = 23, twenties/quartets.tex).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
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

Row reflect(Row x) {
  Row y = 0;
  for (int i = 0; i < n; i++)
    if (x >> i & 1) y |= 1u << (n - 1 - i);
  return y;
}

// Every row of size at least `least` with fewer than `cap` triples whose hull is missing. A new
// largest site cannot fill an earlier gap, so the number only grows.
struct Candidate {
  Row row;
  vector<Row> open;  // the triples of the row whose hull is missing
};
vector<Candidate> candidates;
vector<Row> open_triples;

void enumerate(Row x, int last, size_t cap, int least) {
  if (size(x) >= least) candidates.push_back({x, open_triples});
  for (int z = last + 1; z < n; z++) {
    Row y = x | 1u << z;
    size_t before = open_triples.size();
    for (Row p = x; p && open_triples.size() < cap; p &= p - 1)
      for (Row q = p & (p - 1); q; q &= q - 1)
        if (triple_hull[low(p)][low(q)][z] & ~y)
          open_triples.push_back(1u << low(p) | 1u << low(q) | 1u << z);
    if (open_triples.size() < cap) enumerate(y, z, cap, least);
    open_triples.resize(before);
  }
}

bool read(void* to, size_t bytes) { return fread(to, 1, bytes, stdin) == bytes; }
template <class T>
vector<T> read_list(ll count) {
  vector<T> out(count);
  REQUIRE(read(out.data(), count * sizeof(T)));
  return out;
}

// The header of a record is a line of JSON. NEEDED marks a field without a default.
const ll NEEDED = -99;
ll field(const string& header, const string& name, ll standard) {
  size_t at = header.find('"' + name + '"');
  if (at == string::npos) {
    REQUIRE(standard != NEEDED);
    return standard;
  }
  return atoll(header.c_str() + header.find(':', at) + 1);
}

struct Record {
  int level, lo, hi, fill;  // pivots lo..hi; fill = 2: each clique is first extended greedily
  Row support;
  ll scale, period;
  vector<ll> name;  // variables: a row x > 0, a hull -h < 0, a residue 2^n + r
  vector<ll> multiplier;
  vector<int32_t> right;
  vector<uint32_t> plus, minus;  // sizes of the two sides of each inequality
  vector<uint32_t> index;        // the variables of all inequalities
};

bool read_record(bool price, Record& r) {
  uint32_t length;
  if (!read(&length, 4)) return false;
  string header(length, 0);
  REQUIRE(read(&header[0], length));
  r.level = price ? 0 : field(header, "level", NEEDED);
  r.support = price ? 1u << field(header, "c", NEEDED) : (Row)field(header, "support", NEEDED);
  r.lo = field(header, "lo", NEEDED), r.hi = field(header, "hi", NEEDED);
  r.scale = field(header, "den", NEEDED);
  r.fill = field(header, "fill", 0);
  r.period = price ? field(header, "period", NEEDED) : 0;
  REQUIRE(0 <= r.lo && r.lo <= r.hi && r.hi < n && r.scale > 0 && (r.fill == 0 || r.fill == 2));
  int sites = size(r.support);
  if (r.level <= 1) REQUIRE(sites == 1);
  else if (r.level == 2) REQUIRE(sites == 2);
  else if (r.level == 3) REQUIRE(sites == 3 && is_ap(r.support));
  else REQUIRE(r.level == 5 && sites == 0 && n == 23);

  size_t at = header.find("\"_\"");
  REQUIRE(at != string::npos);
  at = header.find('[', at);
  ll rules = atoll(header.c_str() + at + 1);
  ll names = atoll(header.c_str() + header.find(',', at) + 1);
  r.name = read_list<ll>(names);
  r.multiplier = read_list<ll>(rules);
  r.right = read_list<int32_t>(rules);
  r.plus = read_list<uint32_t>(rules);
  r.minus = read_list<uint32_t>(rules);
  ll total = 0;
  for (ll i = 0; i < rules; i++) total += (ll)r.plus[i] + r.minus[i];
  if (names <= 65536) {
    vector<uint16_t> narrow = read_list<uint16_t>(total);
    r.index.assign(narrow.begin(), narrow.end());
  } else {
    r.index = read_list<uint32_t>(total);
  }
  return true;
}

// The price of a row, or 0 if its gain is set aside.
int price_of(Row x, int level, Row support) {
  const int s = size(x);
  const bool apart = s <= 5 && !(x & support);  // a small row that misses the support
  if (level == 5) return s == 4 ? 4 : 10;
  if (level == 1 && n <= 26) return apart ? (s == 4 ? 3 : 6) : 14;
  if (apart) return 0;
  if (level == 0) return s == 3 ? 5 : 15;
  if (level == 1) return 14;
  return s == 4 ? 5 : 14;
}

struct Certificate {
  const Record& r;
  const ll residues = 1ll << n;                  // names from here on are residues
  unordered_map<Row, Wide> gain, hull;           // what is left of the objective, times the scale
  vector<Wide> residue;
  vector<Row> retained;                          // rows named in the record, for fill = 2
  ll period = 1;

  int weight(Row triple) const {
    if (r.level == 5 || !(triple & r.support)) return 1;
    return r.level <= 1 ? 5 : 2;
  }

  explicit Certificate(const Record& record) : r(record) {}

  // Two rows cannot be retained together.
  bool conflict(Row a, Row b) const {
    if (a == b) return false;
    Row common = a & b;
    if (!is_ap(common)) return true;
    // At level 3, orders 21 and 22, no other repeated triple meets the support in just one site.
    return r.level == 3 && n != 23 && size(a) == 4 && size(b) == 4 && size(common) == 3 &&
           size(common & r.support) == 1;
  }
  static bool blocks(Row a, const vector<Row>& hulls) {
    return all_of(hulls.begin(), hulls.end(), [&](Row h) { return (a & h) && !is_ap(a & h); });
  }

  // Check one inequality: sum over P - sum over Q <= right. P may be extended if fill = 2.
  void check(vector<ll>& P, const vector<ll>& Q, int right) {
    vector<Row> rows, hulls;
    bool with_residues = false;
    for (ll v : P) {
      if (v >= residues) {
        REQUIRE(v < residues + period);
        with_residues = true;
      } else if (v > 0) {
        REQUIRE(gain.count((Row)v));
        rows.push_back(v);
      } else {
        REQUIRE(v < 0 && -v < residues && is_ap((Row)-v));
        hulls.push_back(-v);
      }
    }
    const set<ll> distinct(P.begin(), P.end());
    if (right == 1) {
      REQUIRE(Q.empty());
      if (with_residues) {  // at most one residue is selected
        REQUIRE(rows.empty() && hulls.empty() && distinct.size() == P.size());
        return;
      }
      REQUIRE(hulls.size() <= 1);  // a clique of conflicting rows, with at most one hull
      for (size_t a = 0; a < rows.size(); a++) {
        REQUIRE(blocks(rows[a], hulls));
        for (size_t b = 0; b < a; b++) REQUIRE(conflict(rows[a], rows[b]));
      }
      if (r.fill != 2) return;
      for (Row x : retained) {
        if (!blocks(x, hulls)) continue;
        if (any_of(rows.begin(), rows.end(), [&](Row y) { return x == y || is_ap(x & y); })) continue;
        rows.push_back(x);
        P.push_back(x);
      }
    } else if (right > 1) {  // the cap on the number of quartets
      int cap = r.level == 2 ? 75 : r.level == 3 && n < 23 ? 44 : 1 << 30;
      REQUIRE(Q.empty() && hulls.empty() && !with_residues && right >= cap && distinct.size() == P.size());
      for (Row x : rows) REQUIRE(size(x) == 4);
    } else {
      REQUIRE(right == 0);
      if (Q.empty()) {  // rows that meet the support, which is a member of V, in a crooked set
        REQUIRE(r.level == 3 && n != 23 && hulls.empty() && !with_residues);
        for (Row x : rows) REQUIRE((x & r.support) && !is_ap(x & r.support));
      } else if (Q[0] < 0) {  // a row needs the hulls that it contains
        REQUIRE(Q.size() == 1 && P.size() == 1 && !with_residues);
        Row h = -Q[0], x = llabs(P[0]);
        REQUIRE(is_ap(h) && !(h & ~x));
      } else {  // a genuine row needs a residue of its class
        REQUIRE(rows.size() == 1 && hulls.empty() && !with_residues && is_ap(rows[0]));
        const int d = step(rows[0]);
        REQUIRE(period % d == 0);
        set<ll> given;
        for (ll v : Q) {
          REQUIRE(v >= residues && v < residues + period);
          given.insert(v - residues);
        }
        for (ll c = low(rows[0]) % d; c < period; c += d) REQUIRE(given.count(c));
      }
    }
  }

  // The bound of the certificate for D + Phi.
  ll bound() {
    ll D = 0;
    for (int a = 0; a < n; a++)
      for (int b = a + 1; b < n; b++)
        for (int c = b + 1; c < n; c++)
          if (b - a != c - b) {
            int w = weight(1u << a | 1u << b | 1u << c);
            hull[triple_hull[a][b][c]] -= (Wide)w * r.scale;
            D += w;
          }
    for (const Candidate& c : candidates) {
      if (!(c.row & ((2u << r.hi) - 1)) || !(c.row >> r.lo)) continue;  // no pivot in lo..hi
      int price = price_of(c.row, r.level, r.support);
      if (!price) continue;
      ll value = price;
      for (Row t : c.open) value -= weight(t);
      if (value > 0 || (r.level == 0 && size(c.row) == 3)) gain[c.row] = (Wide)value * r.scale;
    }
    if (r.period) period = r.period;
    else
      for (auto& [x, value] : gain)
        if (is_ap(x)) period = lcm(period, (ll)step(x));
    REQUIRE(period >= 1 && period < residues);
    residue.assign(period, 0);
    if (r.fill == 2) {
      for (ll v : r.name)
        if (v > 0 && v < residues && gain.count((Row)v)) retained.push_back(v);
      sort(retained.begin(), retained.end());
      retained.erase(unique(retained.begin(), retained.end()), retained.end());
    }

    Wide total = (Wide)D * r.scale;
    size_t at = 0;
    auto take = [&](uint32_t count) {
      vector<ll> out;
      while (count--) {
        REQUIRE(r.index[at] < r.name.size());
        out.push_back(r.name[r.index[at++]]);
      }
      return out;
    };
    for (size_t i = 0; i < r.multiplier.size(); i++) {
      vector<ll> P = take(r.plus[i]), Q = take(r.minus[i]);
      const Wide m = r.multiplier[i];
      REQUIRE(m > 0);
      check(P, Q, r.right[i]);
      total += m * r.right[i];
      auto add = [&](ll v, Wide amount) {
        (v >= residues ? residue[v - residues] : v > 0 ? gain[(Row)v] : hull[(Row)-v]) += amount;
      };
      for (ll v : P) add(v, -m);
      for (ll v : Q) add(v, m);
    }
    REQUIRE(at == r.index.size());
    for (auto& [x, value] : gain) total += max(value, (Wide)0);
    for (auto& [x, value] : hull) total += max(value, (Wide)0);
    for (Wide value : residue) total += max(value, (Wide)0);
    return (ll)(total / r.scale);
  }
};

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  n = atoi(argv[1]);
  const bool price = !strcmp(argv[2], "price");
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++)
      for (int c = b + 1; c < n; c++) triple_hull[a][b][c] = progression(a, c, gcd(b - a, c - b));
  for (int i = 0; i < n; i++) enumerate(1u << i, i, price ? 15 : 14, price ? 3 : 4);
  const int M = n * (n - 1) / 2 + (n + 3) / 4 + 1;

  map<pair<int, Row>, map<int, ll>> best;  // by level, support and pivot
  int records = 0;
  ll rules = 0;
  for (Record r; read_record(price, r); records++) {
    ll bound = Certificate(r).bound(), value;
    if (r.level == 0) {
      value = -bound;
    } else {
      const int reserve = n <= 22 || (n == 23 && r.level == 2) ? 4 : 0;
      value = (ll)(r.level == 5 ? 10 : 14) * (M - reserve) - bound;
    }
    for (int p = r.lo; p <= r.hi; p++) {
      auto [it, fresh] = best[{r.level, r.support}].emplace(p, value);
      if (!fresh) it->second = max(it->second, value);
    }
    rules += r.multiplier.size();
  }

  // Every support and every pivot must be covered, directly or by its reflection.
  auto covered = [&](int level, Row F, int pivot) {
    ll value = -(1ll << 60);
    for (int side = 0; side < 2; side++, F = reflect(F), pivot = n - 1 - pivot) {
      auto it = best.find({level, F});
      if (it != best.end() && it->second.count(pivot)) value = max(value, it->second[pivot]);
    }
    return value;
  };
  auto require = [&](int level, const vector<Row>& supports, ll claimed) {
    ll least = 1ll << 60;
    for (Row F : supports)
      for (int p = 0; p < n; p++) least = min(least, covered(level, F, p));
    printf("n=%d level=%d supports=%zu least=%lld claimed=%lld\n", n, level, supports.size(),
           (long long)least, (long long)claimed);
    REQUIRE(least >= claimed);
  };
  vector<Row> sites, pairs, triples;
  for (int a = 0; a < n; a++) {
    sites.push_back(1u << a);
    for (int b = a + 1; b < n; b++) {
      pairs.push_back(1u << a | 1u << b);
      if (2 * b - a < n) triples.push_back(progression(a, 2 * b - a, b - a));
    }
  }
  if (price) {
    require(0, sites, n == 20 ? -2447 : n == 21 ? -2774 : -3149);
  } else {
    if (n >= 23) {
      const int L[] = {240, 166, 12, 17, 30};
      require(1, sites, L[n - 23]);
    }
    if (n <= 23) {
      const int pair[] = {519, 528, 537}, triple[] = {370, 455, 562};
      require(2, pairs, pair[n - 21]);
      require(3, triples, triple[n - 21]);
    }
    if (n == 23) require(5, {0}, 181);
  }
  printf("n=%d %s: %zu candidate rows, %d records, %lld inequalities checked\n", n, argv[2],
         candidates.size(), records, (long long)rules);
}
