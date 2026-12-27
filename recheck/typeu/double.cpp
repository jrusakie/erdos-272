// An independent reader of the certificates checker/check/twenties/data/double<n>-0.xz, n = 21, 22, 23:
// if two AP triples T, U that meet in one site c each lie in two quartets, then |F| <= B(n) - 4.
//
// usage: double N [control] < decompressed stream
//
// Written from repeat.tex (Section 16.2 and "Two refinements"), charts.tex, twenties/quartets.tex and
// the description of the format, by a reader who also read the author's double.py and contacts.py;
// which came first was not recorded. The gains are computed here, by sums over all subsets, and not
// taken from the author's catalogue. Each inequality of a certificate is checked against one of the
// rules of the text before it is used. Taken from the article: those rules, and the guaranteed number
// of small rows that miss a site (29, 25 at n = 21, 22 and the 23rd size-five cost at n = 23).
//
// The program checks that every pair T, U (up to reflection) is treated at every pivot and in both
// branches, and that pairs excluded "earlier" are used without a circle. "control" adds one to the
// constant of the objective; then some records no longer reach B(n) - 4.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Row = uint32_t;
using ll = int64_t;
using Wide = __int128;

int record_number = 0, rule_number = 0;
#define REQUIRE(condition)                                                                        \
  do {                                                                                            \
    if (!(condition)) {                                                                           \
      printf("REFUSED at record %d, rule %d, line %d: %s\n", record_number, rule_number, __LINE__, \
             #condition);                                                                         \
      exit(1);                                                                                    \
    }                                                                                             \
  } while (0)

int n;
Row board;
vector<uint8_t> ap;  // [row]: is it a nonempty AP?
Row triple_hull[27][27][27];

int size(Row x) { return __builtin_popcount(x); }
int low(Row x) { return __builtin_ctz(x); }
int high(Row x) { return 31 - __builtin_clz(x); }
bool inside(Row x, Row y) { return (x & ~y) == 0; }
Row hull(Row t) {
  const Row rest = t & (t - 1);
  return triple_hull[low(t)][low(rest)][high(t)];
}
Row reflect(Row x) {
  Row y = 0;
  for (int i = 0; i < n; i++)
    if (x >> i & 1) y |= 1u << (n - 1 - i);
  return y;
}

template <class Visit>
void triples(Row row, Visit visit) {  // visit(triple, hull)
  int s[27], k = 0;
  for (Row r = row; r; r &= r - 1) s[k++] = low(r);
  for (int a = 0; a < k; a++)
    for (int b = a + 1; b < k; b++)
      for (int c = b + 1; c < k; c++)
        visit(1u << s[a] | 1u << s[b] | 1u << s[c], triple_hull[s[a]][s[b]][s[c]]);
}

// The pairs e such that e + c is a triple of the row whose hull is missing.
vector<Row> private_edges(Row row, int c) {
  vector<Row> edges;
  triples(row, [&](Row t, Row h) {
    if ((t >> c & 1) && !inside(h, row)) edges.push_back(t ^ 1u << c);
  });
  return edges;
}

// The least edge cut into two nonempty parts of the graph on row - c.
int least_cut(Row row, int c, const vector<Row>& edges) {
  const Row sites = row & ~(1u << c);
  if ((int)edges.size() < size(sites) - 1) return 0;
  int least = 1 << 30;
  for (Row part = (sites - 1) & sites; part; part = (part - 1) & sites) {
    int cut = 0;
    for (Row e : edges) cut += size(part & e) == 1;
    least = min(least, cut);
  }
  return least;
}

// ---- Tables of rows, from sums over all subsets -------------------------------------------------

struct Marked {
  Row row;
  int missing, cut;  // private triples through c; least cut of their graph
};
vector<Marked> through_site[27];     // rows through c with at most four private triples through c
vector<Row> through_pair[27][27];    // rows through a, b with at most one private triple through both

vector<uint8_t> subset_sums(vector<uint8_t> g, int bits) {
  for (int k = 0; k < bits; k++)
    for (size_t s = 0; s < g.size(); s++)
      if (s >> k & 1) g[s] += g[s ^ (size_t(1) << k)];
  return g;
}

void make_tables() {
  for (int c = 0; c < n; c++) {
    const Row below = (1u << c) - 1;
    auto pack = [&](Row r) { return (r & below) | (r >> (c + 1) << c); };
    auto unpack = [&](Row s) { return (s & below) | (s & ~below) << 1 | 1u << c; };
    vector<uint8_t> present(size_t(1) << (n - 1));
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++)
        if (i != c && j != c) present[pack(hull(1u << i | 1u << j | 1u << c) & ~(1u << c))]++;
    present = subset_sums(std::move(present), n - 1);
    for (Row s = 0; s < present.size(); s++) {
      const int k = size(s), missing = k * (k - 1) / 2 - present[s];
      if (k < 3 || missing > 4) continue;
      const Row row = unpack(s);
      const auto edges = private_edges(row, c);
      REQUIRE((int)edges.size() == missing);
      through_site[c].push_back({row, missing, least_cut(row, c, edges)});
    }
  }
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++) {
      const Row pair = 1u << a | 1u << b;
      vector<int> other;
      for (int i = 0; i < n; i++)
        if (i != a && i != b) other.push_back(i);
      vector<uint8_t> present(size_t(1) << (n - 2));
      for (int z : other) {
        const Row h = hull(pair | 1u << z);
        Row s = 0;
        for (int i = 0; i < n - 2; i++)
          if (h >> other[i] & 1) s |= 1u << i;
        present[s]++;
      }
      present = subset_sums(std::move(present), n - 2);
      for (Row s = 0; s < present.size(); s++) {
        if (size(s) < 2 || size(s) - present[s] > 1) continue;
        Row row = pair;
        for (int i = 0; i < n - 2; i++)
          if (s >> i & 1) row |= 1u << other[i];
        through_pair[a][b].push_back(row);
      }
    }
}

// beta I of repeat:cut for p = 8, 10: the cost of the least favourable small row that misses c.
int crossing_charge(int c, int p, int branch) {
  if (p < 8) return 0;
  static map<pair<int, int>, array<vector<int>, 2>> costs;  // for rows of size four and five
  auto& cost = costs[{c, p}];
  if (cost[0].empty()) {
    for (Row O = 0; O <= board; O++) {
      if ((size(O) != 4 && size(O) != 5) || (O >> c & 1)) continue;
      int value = 0;
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
          if ((O >> i & 1) && !(O >> j & 1) && j != c) value += !ap[1u << i | 1u << j | 1u << c];
      for (Row J = O; J; J = (J - 1) & O) {
        if (size(J) < 3 || !ap[J]) continue;
        const Row row = J | 1u << c;
        const auto edges = private_edges(row, c);
        const int missing = edges.size();
        if (2 * missing >= p) continue;
        const int cut = least_cut(row, c, edges);
        value += p == 10 ? min(cut, 5 - missing) : cut;
      }
      cost[size(O) - 4].push_back(value);
    }
    for (auto& v : cost) sort(v.rbegin(), v.rend());
  }
  int charge;
  if (n <= 22) {
    vector<int> all = cost[0];
    all.insert(all.end(), cost[1].begin(), cost[1].end());
    sort(all.rbegin(), all.rend());
    charge = all[(n == 21 ? 29 : 25) - 1];
  } else {
    // Branch 1: a quartet misses c. Branch 2: none does, and 23 quintuples miss it.
    const int four = cost[0][0], five = cost[1][22];
    charge = branch == 1 ? four : branch == 2 ? five : max(four, five);
  }
  return (p == 8 ? 1 : 2) * charge;
}

// ---- Rows missing a prescribed triple A, with a pair P of its labels --------------------------------

// Classes of rows that exclude each other, by first fit.
vector<vector<Row>> classes_of(const vector<Row>& rows) {
  vector<vector<Row>> classes;
  for (Row x : rows) {
    auto c = find_if(classes.begin(), classes.end(), [&](const vector<Row>& members) {
      return none_of(members.begin(), members.end(), [&](Row y) { return ap[x & y]; });
    });
    if (c == classes.end()) classes.push_back({x});
    else c->push_back(x);
  }
  return classes;
}

struct Choice {
  int k = 0;        // number of classes of crooked unions (k_P)
  int slack = 0;    // a bound s_A >= slack when P is chosen
  Row covered = 0;  // C_P
  vector<Row> unions, crooked;
  unordered_map<Row, int> with_row;  // bounds s_A >= value when a row occurs as well
};

Choice& choice(Row P, Row A) {
  static map<pair<Row, Row>, Choice> known;
  static map<Row, vector<Row>> unions_through;  // unions of APs through P, by size
  auto [it, fresh] = known.try_emplace({P, A});
  Choice& z = it->second;
  if (!fresh) return z;
  if (!unions_through.count(P)) {
    set<Row> all = {P};
    for (int i = 0; i < n; i++) {
      if (P >> i & 1) continue;
      vector<Row> larger;
      for (Row x : all) larger.push_back(x | hull(P | 1u << i));
      all.insert(larger.begin(), larger.end());
    }
    vector<Row> sorted(all.begin(), all.end());
    stable_sort(sorted.begin(), sorted.end(), [](Row a, Row b) { return size(a) < size(b); });
    unions_through[P] = sorted;
  }
  z.covered = P;
  for (Row w : unions_through[P]) {
    if (w & A) continue;
    z.unions.push_back(w);
    z.covered |= w;
    if (!ap[w]) z.crooked.push_back(w);
  }
  const auto classes = classes_of(z.crooked);
  z.k = classes.size();
  int most = 0;  // refinement (i): the largest possible m_A
  for (Row w : z.unions) {
    int represented = 0;
    for (const auto& c : classes)
      represented += any_of(c.begin(), c.end(), [&](Row y) { return inside(y, w); });
    const int private_sites = n - 3 - size(w);
    most = max(most, represented + (w == P ? private_sites / 2 : private_sites));
  }
  z.slack = min(n - 3, n - 5 + z.k - most);
  return z;
}

// A lower bound on s_A if P is chosen and the row R occurs.
int slack_with(Row P, Row A, Row R) {
  Choice& z = choice(P, A);
  auto known = z.with_row.find(R);
  if (known != z.with_row.end()) return known->second;
  const int off = size(R & ~A);
  int value = z.slack;
  if (!(R & z.covered)) value = max(value, n - 5 + z.k - off);                         // (ii)
  if (inside(P, R) && (ap[R] || (R & A))) value = max(value, off - 2 + (z.k > 0));  // refinement (ii)
  if (ap[R] && size(R) >= 6 && high(R) - low(R) == size(R) - 1) {                      // (iv)
    vector<Row> meeting;
    for (Row w : z.crooked)
      if (ap[w & R]) meeting.push_back(w);
    const int k = min(z.k, (int)classes_of(meeting).size());
    int sole = 0;  // sites that can be the only private site of a row
    for (int i = 0; i < n; i++) {
      if ((P | A) >> i & 1) continue;
      sole += any_of(z.unions.begin(), z.unions.end(), [&](Row w) {
        const Row x = w | 1u << i;
        return size(w) >= 3 && !(w >> i & 1) && !inside(hull(P | 1u << i), x) && ap[x & R];
      });
    }
    const int used = inside(P, R) ? off - 2 : 0;
    value = max(value, n - 5 + z.k - k - (n - 5 - used + sole) / 2);
  }
  value = min(value, n - 3);
  z.with_row[R] = value;
  return value;
}

// ---- One record -----------------------------------------------------------------------------------

enum Kind { ROW, HULL, RESIDUE, MARK, SLACK, CHOICE };
struct Variable {
  Kind kind;
  int side;  // 0 for T, 1 for U
  Row x;     // row, hull, residue, marked site or pair of labels
};
using Case = pair<Row, Row>;

Case canonical(Row a, Row b) {
  if (a > b) swap(a, b);
  Row c = reflect(a), d = reflect(b);
  if (c > d) swap(c, d);
  return min(Case(a, b), Case(c, d));
}

template <class T>
vector<T> read(size_t count) {
  vector<T> v(count);
  REQUIRE(fread(v.data(), sizeof(T), count, stdin) == count);
  return v;
}

int target;
bool control;
vector<Row> long_aps;  // APs with at least four terms
set<Case> cases;
map<Case, set<pair<int, int>>> covered;   // case -> (pivot, branch)
map<Case, vector<set<Case>>> dependence;  // case -> cases of which one must be excluded earlier
map<int, int> prices;
long long rules = 0;
int largest = -1, above_target = 0;

bool record() {
  uint32_t length;
  const size_t got = fread(&length, 1, 4, stdin);
  if (!got) return false;  // the end of the stream
  REQUIRE(got == 4);
  record_number++;
  rule_number = 0;
  const auto text = read<char>(length);
  const string header(text.begin(), text.end());
  auto field = [&](const char* name, ll missing) {
    const string key = string("\"") + name + "\":";
    const auto at = header.find(key);
    return at == string::npos ? missing : atoll(header.c_str() + at + key.size());
  };
  const Row T = field("T", 0), U = field("U", 0), side[2] = {T, U};
  const int p = field("p", 0), late = field("late", 0), branch = field("branch", 0);
  const int lo = field("lo", 0), hi = field("hi", n - 1), fill = field("fill", 0);
  const ll den = field("den", 0);
  uint32_t rule_count = 0, variable_count = 0;
  const auto shape = header.find("\"_\":[");
  REQUIRE(shape != string::npos &&
          sscanf(header.c_str() + shape + 5, "%u,%u", &rule_count, &variable_count) == 2);
  REQUIRE(cases.count({T, U}) && den > 0 && 0 <= lo && lo <= hi && hi < n && branch >= 0 && branch <= 2);
  REQUIRE((p == 2 || p == 6 || p == 8 || p == 10) && (fill == 0 || fill == 2));
  const auto code = read<ll>(variable_count), weight = read<ll>(rule_count);
  auto right = read<int>(rule_count);
  const auto plus = read<uint32_t>(rule_count), minus = read<uint32_t>(rule_count);
  size_t entries = 0;
  for (uint32_t i = 0; i < rule_count; i++) entries += plus[i] + minus[i];
  vector<uint32_t> index;
  if (variable_count <= 65536) {
    const auto small = read<uint16_t>(entries);
    index.assign(small.begin(), small.end());
  } else {
    index = read<uint32_t>(entries);
  }

  // The objective: coefficients by code of the variable, and a constant.
  const ll N = 1ll << n;
  const Row common = T & U;
  const int c = low(common), alpha = p == 2 ? 1 : 2, beta = p == 8 ? 1 : p == 10 ? 2 : 0;
  auto spans = [&](Row r) { return high(r) >= lo && low(r) <= hi; };
  unordered_map<ll, ll> objective;
  ll constant = 2 * p * (n - 5) + crossing_charge(c, p, branch) + control;
  triples(board, [&](Row t, Row h) {
    if (t == h) return;
    const int charge = t & common ? alpha : (t & T) && (t & U) ? p / 2 : 0;
    if (charge) objective[-(ll)h] -= charge;
    constant += charge;
  });
  auto is_owner = [&](Row r) { return size(r) == 4 && (inside(T, r) || inside(U, r)); };
  auto off_common = [&](Row r) {  // private triples off c that meet T and U
    int count = 0;
    triples(r, [&](Row t, Row h) { count += !(t & common) && (t & T) && (t & U) && !inside(h, r); });
    return count;
  };
  for (const Marked& z : through_site[c]) {
    if (!spans(z.row) || (alpha * z.missing >= p && !is_owner(z.row))) continue;
    const int cut = p == 10 ? min(z.cut, 5 - z.missing) : z.cut;
    ll gain = p - alpha * z.missing - (alpha * z.missing < p ? beta * cut : 0);
    if ((z.row & (T ^ common)) && (z.row & (U ^ common))) gain -= p / 2 * off_common(z.row);
    if (gain > 0 || is_owner(z.row)) objective[z.row] = gain;
  }
  for (int a = 0; a < n; a++)
    for (int b = 0; b < n; b++) {
      if (!((T ^ common) >> a & 1) || !((U ^ common) >> b & 1)) continue;
      for (Row r : through_pair[min(a, b)][max(a, b)]) {
        if ((r & common) || !spans(r) || objective.count(r)) continue;
        const int gain = p - off_common(r) * (p / 2);
        if (gain > 0) objective[r] = gain;
      }
    }
  ll period = 1;
  for (Row r : long_aps)
    if (spans(r)) {
      objective[r] = p;
      period = lcm(period, (ll)(low(r & (r - 1)) - low(r)));
    }
  REQUIRE(period < N);
  vector<Row> owners[2], label_pairs[2];
  for (int i = 0; i < 2; i++) {
    for (int v = 0; v < n; v++)
      if (!(side[i] >> v & 1) && spans(side[i] | 1u << v)) owners[i].push_back(side[i] | 1u << v);
    REQUIRE(owners[i].size() >= 2);
    for (size_t a = 0; a < owners[i].size(); a++)
      for (size_t b = a + 1; b < owners[i].size(); b++) {
        const Row P = owners[i][a] ^ owners[i][b];
        label_pairs[i].push_back(P);
        objective[-((2 + i) * N + P)] = (ll)p * choice(P, side[i]).k;
      }
    objective[(4 + i) * N] = -p;
  }

  // The variables of the certificate.
  vector<Variable> variable(variable_count);
  vector<Wide> left(variable_count);
  for (uint32_t k = 0; k < variable_count; k++) {
    const ll v = code[k];
    Variable& z = variable[k];
    if (v > 0 && v < N) {
      z = {ROW, 0, (Row)v};
      REQUIRE(size(z.x) >= 4 && spans(z.x));
    } else if (v < 0 && v > -N) {
      z = {HULL, 0, (Row)-v};
      REQUIRE(objective.count(v));
    } else if (v >= N && v < N + period) {
      z = {RESIDUE, 0, Row(v - N)};
    } else if (v == 4 * N || v == 5 * N) {
      z = {SLACK, int(v / N - 4), 0};
    } else if (v >= 2 * N && v < 4 * N) {
      z = {MARK, int(v / N - 2), Row(v % N)};
      REQUIRE((int)z.x < n && !(side[z.side] >> z.x & 1));
    } else {
      REQUIRE(v <= -2 * N && v > -4 * N);
      z = {CHOICE, int(-v / N - 2), Row(-v % N)};
      const auto& all = label_pairs[z.side];
      REQUIRE(find(all.begin(), all.end(), z.x) != all.end());
    }
    auto it = objective.find(v);
    left[k] = it == objective.end() ? 0 : (Wide)it->second * den;
  }
  const unordered_set<ll> listed(code.begin(), code.end());
  REQUIRE(listed.size() == code.size());
  vector<uint32_t> by_row;  // the row variables, by increasing row
  for (uint32_t k = 0; k < variable_count; k++)
    if (variable[k].kind == ROW) by_row.push_back(k);
  sort(by_row.begin(), by_row.end(), [&](int a, int b) { return variable[a].x < variable[b].x; });

  // The rules: sum of x over A, less sum of x over M, is at most b.
  Wide total = (Wide)constant * den;
  size_t at = 0;
  auto count_kinds = [&](const vector<uint32_t>& list) {
    array<int, 6> count{};
    for (uint32_t x : list) count[variable[x].kind]++;
    return count;
  };
  auto distinct = [](vector<uint32_t> list) {
    sort(list.begin(), list.end());
    return adjacent_find(list.begin(), list.end()) == list.end();
  };
  for (uint32_t r = 0; r < rule_count; r++) {
    rules++;
    rule_number = r;
    vector<uint32_t> A(index.begin() + at, index.begin() + at + plus[r]);
    at += plus[r];
    const vector<uint32_t> M(index.begin() + at, index.begin() + at + minus[r]);
    at += minus[r];
    for (uint32_t x : A) REQUIRE(x < variable_count);
    for (uint32_t x : M) REQUIRE(x < variable_count);
    REQUIRE(weight[r] > 0);
    const int b = right[r];
    auto a_count = count_kinds(A);
    if (fill == 2 && b == 1 && M.empty() && a_count[ROW] + a_count[HULL] == (int)A.size()) {
      // The stored clique is completed by all rows that exclude every member.
      Row h = 0;
      vector<Row> members;
      for (uint32_t x : A) {
        if (variable[x].kind == HULL) h = variable[x].x;
        else members.push_back(variable[x].x);
      }
      for (uint32_t k : by_row) {
        const Row row = variable[k].x;
        if (h && (!(row & h) || ap[row & h])) continue;
        if (any_of(members.begin(), members.end(), [&](Row y) { return y == row || ap[y & row]; })) continue;
        members.push_back(row);
        A.push_back(k);
      }
      a_count = count_kinds(A);
    }
    const auto m_count = count_kinds(M);
    const int a_size = A.size(), m_size = M.size();
    auto rows_of = [&](const vector<uint32_t>& list) {
      set<Row> s;
      for (uint32_t x : list) s.insert(variable[x].x);
      return s;
    };
    if (b >= 1 && M.empty()) {
      REQUIRE(b == 1 && distinct(A));
      if (a_count[RESIDUE] == a_size) {
        // one residue occurs
      } else if (a_count[CHOICE] && a_count[CHOICE] + a_count[ROW] == a_size && a_count[ROW] <= 1) {
        // One pair is chosen; a row excludes the pairs with an owner that it cannot meet.
        Row row = 0;
        int i = -1;
        for (uint32_t x : A)
          if (variable[x].kind == ROW) row = variable[x].x;
        for (uint32_t x : A) {
          if (variable[x].kind != CHOICE) continue;
          REQUIRE(i < 0 || variable[x].side == i);
          i = variable[x].side;
          bool excluded = !row;
          for (Row z = variable[x].x; z; z &= z - 1) {
            const Row owner = side[i] | (z & -z);
            excluded |= row != owner && !ap[row & owner];
          }
          REQUIRE(excluded);
        }
      } else {
        // A clique: rows that exclude each other, and at most one hull that no row can contain.
        REQUIRE(a_count[ROW] + a_count[HULL] == a_size && a_count[HULL] <= 1);
        Row h = 0;
        vector<Row> members;
        for (uint32_t x : A) {
          if (variable[x].kind == HULL) h = variable[x].x;
          else members.push_back(variable[x].x);
        }
        for (size_t i = 0; i < members.size(); i++) {
          REQUIRE(!h || ((members[i] & h) && !ap[members[i] & h]));
          for (size_t j = i + 1; j < members.size(); j++) {
            const Row trace = members[i] & members[j];
            if (!ap[trace]) continue;
            // Two quartets with a common triple that makes a case excluded earlier.
            REQUIRE(late && size(members[i]) == 4 && size(members[j]) == 4 && size(trace) == 3);
            set<Case> earlier;
            for (Row s : side)
              if (size(trace & s) == 1) earlier.insert(canonical(trace, s));
            REQUIRE(!earlier.empty());
            dependence[{T, U}].push_back(earlier);
          }
        }
      }
    } else if (m_size == 1 && variable[M[0]].kind == SLACK) {
      const int i = variable[M[0]].side;
      const auto& own = owners[i];
      if (a_size && a_count[MARK] == a_size) {
        REQUIRE(distinct(A) && b >= 2);  // (i): marks - 2
        for (uint32_t x : A) REQUIRE(variable[x].side == i);
      } else if (a_size && distinct(A) && b >= 3 && a_count[ROW] == a_size &&
                 all_of(A.begin(), A.end(), [&](uint32_t x) {
                   return find(own.begin(), own.end(), variable[x].x) != own.end();
                 })) {
        // (iii): owners - 3
      } else {
        // Coefficients e_P on the choices and l on one row: checked for every P.
        REQUIRE(b >= 0);
        map<Row, int> on_choice;
        Row row = 0;
        int on_row = 0;
        for (uint32_t x : A) {
          if (variable[x].kind == CHOICE) {
            REQUIRE(variable[x].side == i);
            on_choice[variable[x].x]++;
          } else {
            REQUIRE(variable[x].kind == ROW && (!row || row == variable[x].x));
            row = variable[x].x;
            on_row++;
          }
        }
        for (Row P : label_pairs[i]) {
          const int e = on_choice.count(P) ? on_choice[P] : 0;
          REQUIRE(e - b <= 0 || e - b <= choice(P, side[i]).slack);
          REQUIRE(!row || e + on_row - b <= 0 || e + on_row - b <= slack_with(P, side[i], row));
        }
      }
    } else if (b < 0) {
      // Two owners, or one choice, for T or for U.
      REQUIRE(A.empty());
      const auto s = rows_of(M);
      REQUIRE(s.size() == M.size());
      bool known = false;
      for (int i = 0; i < 2; i++) {
        if (b == -2 && m_count[ROW] == m_size)
          known |= s == set<Row>(owners[i].begin(), owners[i].end());
        if (b == -1 && m_count[CHOICE] == m_size &&
            all_of(M.begin(), M.end(), [&](uint32_t x) { return variable[x].side == i; }))
          known |= s == set<Row>(label_pairs[i].begin(), label_pairs[i].end());
      }
      REQUIRE(known);
    } else {
      REQUIRE(b == 0);
      if (M.empty()) {
        // Rows that cannot occur: a quartet missing c in branch 2, or no pair of labels.
        for (uint32_t x : A) {
          REQUIRE(variable[x].kind == ROW);
          const Row row = variable[x].x;
          bool absent = branch == 2 && size(row) == 4 && !(row & common);
          for (int i = 0; i < 2; i++)
            absent |= !(row & side[i]) && none_of(label_pairs[i].begin(), label_pairs[i].end(),
                                                  [&](Row P) { return inside(P, row); });
          REQUIRE(absent);
        }
      } else if (m_size == 1 && m_count[ROW] == 1) {
        // The chosen pairs with a label need the owner with that label.
        const Row owner = variable[M[0]].x;
        REQUIRE(a_size && distinct(A) && a_count[CHOICE] == a_size && size(owner) == 4);
        const int i = variable[A[0]].side;
        for (uint32_t x : A)
          REQUIRE(variable[x].side == i && inside(side[i], owner) && ((owner ^ side[i]) & variable[x].x));
      } else {
        REQUIRE(a_size == 1);
        const Variable& z = variable[A[0]];
        const Row row = z.x;
        if (m_size == 1 && m_count[HULL] == 1) {  // a row or hull contains the hull
          REQUIRE((z.kind == ROW || z.kind == HULL) && inside(variable[M[0]].x, row));
        } else if (m_size == 1 && m_count[MARK] == 1) {  // (i): all sites of an AP missing A
          const Variable& mark = variable[M[0]];
          REQUIRE(z.kind == ROW && ap[row] && !(row & side[mark.side]) && (row >> mark.x & 1));
        } else if (m_count[RESIDUE] == m_size) {  // an AP fixes its residue
          REQUIRE(z.kind == ROW && ap[row]);
          const int d = low(row & (row - 1)) - low(row);
          set<Row> own;
          for (ll j = low(row) % d; j < period; j += d) own.insert(j);
          REQUIRE(rows_of(M).size() == M.size() && rows_of(M) == own);
        } else {  // a row missing A contains the chosen pair
          REQUIRE(m_count[CHOICE] == m_size && z.kind == ROW);
          const int i = variable[M[0]].side;
          REQUIRE(!(row & side[i]));
          set<Row> named;
          for (uint32_t x : M)
            if (variable[x].side == i) named.insert(variable[x].x);
          for (Row P : label_pairs[i]) REQUIRE(!inside(P, row) || named.count(P));
        }
      }
    }
    total += (Wide)weight[r] * b;
    for (uint32_t x : A) left[x] -= weight[r];
    for (uint32_t x : M) left[x] += weight[r];
  }
  REQUIRE(at == entries);
  for (uint32_t k = 0; k < variable_count; k++)
    if (left[k] > 0) total += left[k] * (variable[k].kind == SLACK ? n - 3 : 1);
  for (const auto& [v, gain] : objective)  // variables that the certificate does not name
    if (gain > 0 && !listed.count(v)) total += (Wide)gain * den;
  REQUIRE(total >= 0);
  const int bound = int(total / ((Wide)p * den));
  if (bound > target) {
    if (!control && above_target < 5) printf("record %d T %u U %u: bound %d\n", record_number, T, U, bound);
    above_target++;
  }
  largest = max(largest, bound);
  prices[p]++;
  for (int v = lo; v <= hi; v++)
    for (int e : {1, 2})
      if (branch == 0 || branch == e) covered[{T, U}].insert({v, e});
  return true;
}

int main(int argc, char** argv) {
  if (argc < 2 || (n = atoi(argv[1])) < 21 || n > 23) return 2;
  control = argc > 2 && !strcmp(argv[2], "control");
  target = 1 + n * (n - 1) / 2 + (n - 1) / 4 - 4;
  board = (1u << n) - 1;
  ap.assign(size_t(1) << n, 0);
  for (int a = 0; a < n; a++)
    for (int d = 1; d < n; d++) {
      Row s = 0;
      for (int j = a; j < n; j += d) ap[s |= 1u << j] = 1;
    }
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      for (int k = j + 1; k < n; k++)
        for (int x = i; x <= k; x += gcd(j - i, k - j)) triple_hull[i][j][k] |= 1u << x;
  make_tables();
  for (Row r = 1; r <= board; r++)
    if (ap[r] && size(r) >= 4) long_aps.push_back(r);
  vector<Row> ap_triples;
  for (int i = 0; i < n; i++)
    for (int d = 1; i + 2 * d < n; d++) ap_triples.push_back(1u << i | 1u << (i + d) | 1u << (i + 2 * d));
  for (Row a : ap_triples)
    for (Row b : ap_triples)
      if (a < b && size(a & b) == 1) cases.insert(canonical(a, b));

  while (record()) {}
  const int records = record_number;
  // A pivot needs a record if two owners of T and two of U span it.
  int uncovered = 0;
  for (const auto& k : cases)
    for (int v = 0; v < n; v++) {
      bool needed = true;
      for (Row A : {k.first, k.second}) {
        int owners = 0;
        for (int i = 0; i < n; i++) {
          const Row r = A | 1u << i;
          owners += r != A && high(r) >= v && low(r) <= v;
        }
        needed &= owners >= 2;
      }
      for (int e : {1, 2}) uncovered += needed && !covered[k].count({v, e});
    }
  set<Case> done;
  for (bool more = true; more;) {
    more = false;
    for (const auto& k : cases) {
      if (done.count(k)) continue;
      const auto& needs = dependence[k];
      if (all_of(needs.begin(), needs.end(), [&](const set<Case>& s) {
            return any_of(s.begin(), s.end(), [&](const Case& z) { return done.count(z) > 0; });
          }))
        done.insert(k), more = true;
    }
  }
  printf("order %d pairs %zu records %d prices", n, cases.size(), records);
  for (const auto& [p, count] : prices) printf(" %d:%d", p, count);
  printf(" rules %lld largest %d target %d above %d uncovered %d circular %zu\n", rules, largest, target,
         above_target, uncovered, cases.size() - done.size());
  return records > 0 && !above_target && !uncovered && done.size() == cases.size() ? 0 : 1;
}
