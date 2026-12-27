// H(g): largest excess, over V-2, of the clip-two charge through a pair of gap g on V sites, with or without
// ordinary support.  Orders up to 105 use the finite divisor correction b_0; larger orders the rough correction.
// Corrections of the grid bound at clip two for a pair of gap g (no further marks).
struct Grid {
  int n, g; bool keep = false; // keep: also compute the values with one row set aside
  vector<ll> b0max, R2;        // largest b_0 over admissible divisor sets (-1000 if none); R_2(g)
  vector<vector<pair<ll, ll>>> both; // pairs (b_0, b_*) by gap
  vector<int> dv; vector<char> in;
  static bool prime(int p) { if (p < 2) return false; for (int i = 2; i * i <= p; i++) if (p % i == 0) return false; return true; }
  static int phi(int m) { int r = 0; for (int i = 1; i <= m; i++) r += std::gcd(i, m) == 1; return r; }
  static int cover(const vector<uint32_t> &adj, uint32_t alive) { // minimum vertex cover of the graph on alive
    int best = -1, bd = 0;
    for (size_t i = 0; i < adj.size(); i++) if (alive >> i & 1) { int d = __builtin_popcount(adj[i] & alive); if (d > bd) bd = d, best = i; }
    if (best < 0) return 0;
    uint32_t rest = alive & ~(1u << best);
    return min(1 + cover(adj, rest), bd + cover(adj, rest & ~adj[best]));
  }
  ll room(int u) const { return min<ll>(4, ((ll)(n - 1 - g) * u) / g); } // w_u
  // sum over u of w_u times a vertex cover containing every r with gcd(r,x)=u; x=0: nothing forced
  ll coverPrice(const vector<int> &D, int x) const {
    ll s = 0;
    for (int u : D) {
      ll w = room(u); if (!w) continue;
      vector<int> V; for (int r : D) if (r != u && r % u == 0) V.push_back(r);
      vector<uint32_t> adj(V.size(), 0); uint32_t forced = 0, all = V.empty() ? 0 : (1u << V.size()) - 1;
      for (size_t i = 0; i < V.size(); i++) { if (x && std::gcd(V[i], x) == u) forced |= 1u << i; for (size_t j = 0; j < V.size(); j++) if (i != j && std::gcd(V[i], V[j]) == u) adj[i] |= 1u << j; }
      s += w * (__builtin_popcount(forced) + cover(adj, all & ~forced));
    }
    return s;
  }
  ll primePrice(const vector<int> &D, int pi) const { // L_pi
    ll s = 0; for (int u : D) for (int x : D) if (x % u == 0 && prime(x / u) && x / u != pi) s += room(u); return s;
  }
  ll price(const vector<int> &D) const { ll L = coverPrice(D, 0); for (int p : D) if (prime(p)) L = min(L, primePrice(D, p)); return L; }
  void evaluate() {
    vector<int> D, bd; int np = 0, h = 1;
    for (size_t j = 0; j < dv.size(); j++) if (in[j]) { D.push_back(dv[j]); np += prime(dv[j]); h = h / std::gcd(h, dv[j]) * dv[j]; }
    if (np < 2) return;
    for (size_t j = 0; j < dv.size(); j++) if (!in[j] && h % dv[j] == 0) { bool ok = true; for (size_t t = 0; t < j; t++) if (dv[j] % dv[t] == 0 && !in[t]) ok = false; if (ok) bd.push_back(dv[j]); }
    ll b0 = 2 * (ll)bd.size() + price(D); for (int d : D) if (d > 1) b0 -= phi(d);
    b0max[g] = max(b0max[g], b0); if (!keep) return;
    ll star = 1000000;
    for (int v : D) {
      bool maximal = true; for (int r : D) if (r != v && r % v == 0) maximal = false;
      if (!maximal) continue;
      vector<pair<int, ll>> X;
      for (int x : dv) if (h % x == 0 && x % v == 0) {
        int l = 1; for (int d : D) if (x % d == 0) l = l / std::gcd(l, d) * d;
        if (l != x) continue;
        ll b = coverPrice(D, x); for (int d : bd) if (x % d) b += 2; for (int d : D) if (x % d) b -= phi(d);
        X.push_back({x, b});
      }
      ll m = -1000000; for (auto &a : X) for (auto &b : X) if (std::gcd(a.first, b.first) == v) m = max(m, min(a.second, b.second));
      star = min(star, m);
    }
    both[g].push_back({b0, star});
  }
  void sets(size_t i) { // all divisor-closed sets containing 1
    if (i == dv.size()) { evaluate(); return; }
    bool ok = true; for (size_t t = 0; t < i; t++) if (dv[i] % dv[t] == 0 && !in[t]) ok = false;
    in[i] = 0; if (dv[i] != 1) sets(i + 1);
    if (ok) { in[i] = 1; sets(i + 1); in[i] = 0; }
  }
  void build(int n_) {
    n = n_; b0max.assign(n, -1000); R2.assign(n, 0); both.assign(n, {});
    for (g = 1; g < n; g++) { dv.clear(); for (int d = 1; d <= g; d++) if (g % d == 0) dv.push_back(d); in.assign(dv.size(), 0); sets(0); if (g > 1) R2[g] = price(dv); }
  }
};
static vector<ll> Esum; // Esum[j]: sum of the j largest corrections over {1..N} and {1..floor(N/2)}
static ll extra(int j) { return Esum[min<size_t>(j, Esum.size() - 1)]; }
static ll rough(int g) {
  if (g == 1) return 0;
  vector<int> pr; for (int p = 2, x = g; x > 1; p++) if (x % p == 0) { pr.push_back(p); while (x % p == 0) x /= p; }
  ll tot = 0;
  for (int b = 2; b <= g; b++) if (g % b == 0) {
    int least = 0, eta = 0, rho = 0, phi = 0;
    for (int p : pr) if (b % p == 0) { if (!least) least = p; if (p != pr[0]) eta++; }
    for (int p : pr) if (p < least) rho++;
    for (int i = 1; i <= b; i++) phi += std::gcd(i, b) == 1;
    tot += pos(2 * (rho + 2 * eta) - phi);
  }
  return tot;
}
// Blocks with a single site on one side: twice clipped charge of rows of size >= m avoiding e sites, containing one
// site and meeting b others.  reserveSum[S][b]: sum of the b largest corrections with reserve S.
static vector<vector<ll>> reserveSum; static ll maxR2;
static bool haveBlocks = false;
static ll block(int e, int b, int m, ll *width) {
  if (b == 0) return 0;
  if (!haveBlocks || m < 5 || e + 1 + b + m > n) return -1;
  ll best = -1;
  for (int L = 3; L <= 5; L++) {
    if (L > 3 && m < 8) break;
    int S = max(0, m - 4), T = max(0, m - 2 - max(2, L - 1));
    ll B = n - e - 2 - S + (ll)(L - 1) * (n - e - 1 - b - T), F = reserveSum[S][b] + (L - 1) * reserveSum[T][b];
    ll A = fl(b * B + F, L), w = n - e - fl(B, L);
    if (best < 0 || A < best) best = A, *width = w; else if (A == best) *width = min(*width, w);
  }
  return best;
}
// least common saving when at least p ordinary rows of length >= m meet the blocks
static ll lengthSave(ll p, int m, ll width) {
  ll H = max<ll>(m - 1, width + maxR2), base = 0; for (ll j = m; j <= H; j++) base += j;
  for (ll v = 0;; v++) { ll s = base; for (ll j = H + 1; j <= H + v; j++) s += min(j, H + v - j + 1); if (p <= s) return v; }
}
static void prepareContacts() {
  vector<ll> v;
  Grid G; haveBlocks = n <= 66; G.keep = haveBlocks; if (n <= 105) G.build(n);
  if (haveBlocks) {
    maxR2 = 0; for (int g = 1; g <= N; g++) maxR2 = max(maxR2, G.R2[g]);
    reserveSum.assign(32, {});
    for (int S = 0; S < 32; S++) {
      vector<ll> c;
      for (int g = 1; g <= N; g++) { ll H = 0; for (auto &x : G.both[g]) H = max(H, min(x.first + S, x.second)); c.push_back(H); if (g <= N / 2) c.push_back(H); }
      sort(c.rbegin(), c.rend()); reserveSum[S].assign(1, 0); for (ll x : c) reserveSum[S].push_back(reserveSum[S].back() + x);
    }
  }
  for (int g = 1; g <= N; g++) {
    ll H = n <= 105 ? max({0LL, G.b0max[g], G.R2[g] - g + 1}) : rough(g);
    v.push_back(H); if (g <= N / 2) v.push_back(H);
  }
  sort(v.rbegin(), v.rend());
  Esum.assign(1, 0); for (ll x : v) Esum.push_back(Esum.back() + x);
}
