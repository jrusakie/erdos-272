// All genuine rows and one-deletion rows spanning a fixed pivot, with their compatibility matrices.
#pragma once
#include "rows.h"
struct Cand {
  u128 s;
  int size, po, ge, id;
};
struct Full {
  vector<Cand> v;
  vector<uint64_t> bits;
  bool done = true;
  long long nodes = 0;
};
struct Pivot {
  u128 T =
      0; // if set: a triple of the family; every row meets it in a progression and rows shorter than s contain it
  bool okT(u128 r, int size, int s) const { return !T || (meets(r, T) && (size >= s || (r & T) == T)); }
  int n = 0, c = -1, nO = 0, tot = 0, W = 0;
  vector<u128> gs;
  vector<int> gz; // ordinary first, then nonunit by pitch and class
  struct Cl {
    int d, e, a, b;
  };
  vector<Cl> cl;
  vector<int> dl; // classes; dl[i]: first class of the i-th pitch
  vector<int> ph;
  vector<uint64_t> gg, rg;
  vector<Row> rows;
  static bool in(u128 s, int i) { return s >> i & 1; }
  int range(const uint64_t *x, int a, int b) const {
    if (a >= b) return 0;
    int i = a >> 6, j = (b - 1) >> 6;
    uint64_t lo = ~0ull << (a & 63), hi = ~0ull >> (63 - ((b - 1) & 63));
    if (i == j) return __builtin_popcountll(x[i] & lo & hi);
    int t = __builtin_popcountll(x[i] & lo) + __builtin_popcountll(x[j] & hi);
    for (int k = i + 1; k < j; k++) t += __builtin_popcountll(x[k]);
    return t;
  }
  int ord(const uint64_t *x) const { return range(x, 0, nO); }
  // largest number of nonunit rows with one class per pitch and a common phase modulo 12; stops early below g
  mutable vector<int> suf; // suf[i]: bound for the pitches from the i-th on, for subsets of the current list
  void setSuf(const vector<uint64_t> &a) const {
    suf.assign(dl.size() + 1, 0);
    for (int i = (int)dl.size() - 2; i >= 0; i--) {
      int m = 0;
      for (int j = dl[i]; j < dl[i + 1]; j++) m = max(m, range(a.data(), cl[j].a, cl[j].b));
      suf[i] = suf[i + 1] + m;
    }
  }
  int non(const uint64_t *x, int g) const {
    static int q[8192];
    int sum = 0;
    for (size_t i = 0; i + 1 < dl.size(); i++) {
      if (sum + suf[i] < g) return sum + suf[i];
      int m = 0;
      for (int j = dl[i]; j < dl[i + 1]; j++) {
        q[j] = range(x, cl[j].a, cl[j].b);
        m = max(m, q[j]);
      }
      sum += m;
    }
    if (sum < g) return sum;
    int t[12] = {0};
    for (size_t i = 0; i + 1 < dl.size(); i++) {
      int u = ph[i];
      if (u == 1) {
        int m = 0;
        for (int j = dl[i]; j < dl[i + 1]; j++) m = max(m, q[j]);
        for (int z = 0; z < 12; z++) t[z] += m;
        continue;
      }
      int m[12] = {0};
      int e = 0;
      for (int j = dl[i]; j < dl[i + 1]; j++) {
        m[e] = max(m[e], q[j]);
        if (++e == u) e = 0;
      }
      for (int z = 0; z < 12; z++) t[z] += m[z % u];
    }
    return *max_element(t, t + 12);
  }
  int pmin = 0;
  void build(int n_, int c_, int p0) {
    n = n_;
    c = c_;
    pmin = p0;
    gs.clear();
    gz.clear();
    cl.clear();
    dl.clear();
    ph.clear();
    rows.clear();
    for (int d = 1; 3 * d <= n - 1; d++) {
      if (d > 1) {
        dl.push_back(cl.size());
        ph.push_back(std::gcd(d, 12));
      }
      for (int e = 0; e < d; e++) {
        int a0 = gs.size();
        for (int a = e; a <= c; a += d) {
          u128 s = 0;
          int L = 0;
          for (int z = a; z < n; z += d) {
            s |= bit(z);
            L++;
            if (L >= 4 && z >= c) {
              gs.push_back(s);
              gz.push_back(L);
            }
          }
        }
        if (d == 1)
          nO = gs.size();
        else
          cl.push_back({d, e, a0, (int)gs.size()});
      }
    }
    dl.push_back(cl.size());
    tot = gs.size();
    W = (tot + 63) / 64;
    gg.assign((size_t)tot * W, 0);
    for (int i = 0; i < tot; i++)
      for (int j = i; j < tot; j++)
        if (meets(gs[i], gs[j])) {
          gg[(size_t)i * W + (j >> 6)] |= 1ull << (j & 63);
          gg[(size_t)j * W + (i >> 6)] |= 1ull << (i & 63);
        }
    // rows at distance one, size >= 4
    vector<u128> v;
    for (int d = 1; 2 * d <= n - 1; d++)
      for (int a = 0; a + 2 * d < n; a++) {
        u128 core = 0;
        int L = 0;
        for (int e = a; e < n; e += d) {
          core |= bit(e);
          L++;
          if (L < 3) continue;
          for (int z = 0; z < n; z++) {
            if (core >> z & 1) continue;
            if (min(a, z) > c || max(e, z) < c) continue;
            u128 R = core | bit(z);
            if (!isAP(R)) v.push_back(R);
          }
        }
      }
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
    rg.clear();
    vector<uint64_t> t(W);
    Board B{n, c, c, 4, 4};
    int xs[128];
    for (u128 r : v) {
      int m = 0;
      for (u128 y = r; y; y &= y - 1) xs[m++] = lowb(y);
      if (B.classCount(xs, m, 1, 0) < p0) continue;
      fill(t.begin(), t.end(), 0);
      for (int j = 0; j < nO; j++)
        if (meets(r, gs[j])) t[j >> 6] |= 1ull << (j & 63);
      if (ord(t.data()) < p0) continue;
      for (int j = nO; j < tot; j++)
        if (meets(r, gs[j])) t[j >> 6] |= 1ull << (j & 63);
      rows.push_back({r, popc(r), 0, 0});
      rg.insert(rg.end(), t.begin(), t.end());
    }
  } // (the closed count comes first, for speed) rows meeting fewer than p0 intervals are dropped
  // rows shorter than s contain h, sizes at least k
  vector<uint64_t> alive(int h, int s, int k) const {
    vector<uint64_t> a(W, 0);
    for (int j = 0; j < tot; j++)
      if (gz[j] >= k && (gz[j] >= s || in(gs[j], h)) && okT(gs[j], gz[j], s)) a[j >> 6] |= 1ull << (j & 63);
    return a;
  }
  // remove genuine rows that cannot meet p ordinary and g nonunit rows; returns upper bounds
  void refine(vector<uint64_t> &a, int p, int g, int &pub, int &gub) const {
    vector<uint64_t> t(W);
    setSuf(a);
    for (;;) {
      bool ch = false;
      pub = ord(a.data());
      gub = non(a.data(), g);
      if (pub < p || gub < g) return;
      for (int j = 0; j < tot; j++)
        if (a[j >> 6] >> (j & 63) & 1) {
          const uint64_t *x = &gg[(size_t)j * W];
          for (int i = 0; i < W; i++) t[i] = a[i] & x[i];
          if (ord(t.data()) < p || non(t.data(), g) < g) {
            a[j >> 6] &= ~(1ull << (j & 63));
            ch = true;
          }
        }
      if (!ch) return;
    }
  }
  vector<Cand> cands(const vector<uint64_t> &a, int h, int s, int k, int p, int g) const {
    vector<Cand> o;
    vector<uint64_t> t(W);
    setSuf(a);
    int wo = (nO + 63) / 64;
    for (size_t r = 0; r < rows.size(); r++) {
      const Row &R = rows[r];
      if (R.size < k || (R.size < s && !in(R.s, h)) || !okT(R.s, R.size, s)) continue;
      const uint64_t *x = &rg[r * W];
      for (int i = 0; i < wo; i++) t[i] = a[i] & x[i];
      int po = ord(t.data());
      if (po < p) continue;
      for (int i = wo; i < W; i++) t[i] = a[i] & x[i];
      int ge = non(t.data(), g);
      if (ge < g) continue;
      o.push_back({R.s, R.size, po, ge, (int)r});
    }
    return o;
  }
  static bool before(const Cand &a, const Cand &b) {
    int x = a.po + a.ge, y = b.po + b.ge;
    if (x != y) return x > y;
    if (a.size != b.size) return a.size < b.size;
    return a.s < b.s;
  }
  // Joint greedy colouring of the genuine rows in a and the crooked rows v (sorted): the number of colours bounds the
  // number of members on both lists.  Residue classes of one pitch share colours.  Two crooked rows are joined only
  // if they meet in a progression and at least p ordinary and g nonunit rows of a are compatible with both.
  int color(const vector<uint64_t> &a, const vector<const Cand *> &v, int stop, int p, int g,
            const vector<uint64_t> *own = nullptr) const {
    setSuf(a);
    vector<int> cls(tot, -1);
    int m = 0;
    for (int j = 0; j < nO; j++)
      if (a[j >> 6] >> (j & 63) & 1) cls[j] = m++;
    for (size_t i = 0; i + 1 < dl.size(); i++) {
      int mx = 0;
      for (int q = dl[i]; q < dl[i + 1]; q++) {
        int t = 0;
        for (int j = cl[q].a; j < cl[q].b; j++)
          if (a[j >> 6] >> (j & 63) & 1) cls[j] = m + t++;
        mx = max(mx, t);
      }
      m += mx;
    }
    if (m > stop) return m;
    vector<vector<int>> mem(m);
    vector<int> bad(m, -1);
    vector<uint64_t> t(W), ax(W);
    int wo = (nO + 63) / 64;
    const uint64_t *base = own ? own->data() : rg.data();
    for (size_t i = 0; i < v.size(); i++) {
      const Cand &r = *v[i];
      const uint64_t *x = base + (size_t)r.id * W;
      bad.resize(mem.size(), -1);
      for (int w = 0; w < W; w++) {
        ax[w] = a[w] & x[w];
        for (uint64_t b = ax[w]; b; b &= b - 1) bad[cls[w * 64 + __builtin_ctzll(b)]] = i;
      }
      size_t q = 0;
      for (; q < mem.size(); q++) {
        if (bad[q] == (int)i) continue;
        bool ok = true;
        for (auto it = mem[q].rbegin(); it != mem[q].rend(); ++it) {
          const Cand &u = *v[*it];
          if (!meets(u.s, r.s)) continue;
          const uint64_t *y = base + (size_t)u.id * W;
          for (int w = 0; w < wo; w++) t[w] = ax[w] & y[w];
          if (ord(t.data()) < p) continue;
          for (int w = wo; w < W; w++) t[w] = ax[w] & y[w];
          if (non(t.data(), g) < g) continue;
          ok = false;
          break;
        }
        if (ok) break;
      }
      if (q == mem.size()) {
        mem.push_back({});
        if ((int)mem.size() > stop) return mem.size();
      }
      mem[q].push_back(i);
    }
    return mem.size();
  }
  // All crooked rows of size >= k spanning c (rows shorter than s contain h) compatible with >= p ordinary and >= g
  // nonunit rows of a. Sites are decided by distance from c, so that a partial trace on a genuine row is a run of its
  // final trace.
  Full full(const vector<uint64_t> &a, int h, int s, int k, int p, int g, size_t maxv, long long maxn) const {
    setSuf(a);
    Full F;
    int wo = (nO + 63) / 64;
    vector<int> ord_;
    for (int d = 0; d < n; d++) {
      if (c - d >= 0) ord_.push_back(c - d);
      if (d && c + d < n) ord_.push_back(c + d);
    }
    vector<int> pos(n);
    for (int i = 0; i < n; i++) pos[ord_[i]] = i;
    vector<vector<int>> has(n), last(n);
    for (int j = 0; j < tot; j++)
      if (a[j >> 6] >> (j & 63) & 1) {
        int m = -1;
        for (u128 t = gs[j]; t; t &= t - 1) {
          int z = lowb(t);
          has[pos[z]].push_back(j);
          m = max(m, pos[z]);
        }
        last[m].push_back(j);
      }
    vector<vector<uint64_t>> st(n + 1, vector<uint64_t>(W));
    st[0] = a;
    auto rec = [&](auto &&self, int i, u128 R, int size, int lo, int hi) -> void {
      if (!F.done) return;
      if (++F.nodes > maxn) {
        F.done = false;
        return;
      }
      if (size + n - i < k) return;
      if (i == n) {
        if (lo > c || hi < c || (size < s && !in(R, h)) || isAP(R) || !okT(R, size, s)) return;
        if (F.v.size() >= maxv) {
          F.done = false;
          return;
        }
        Cand q;
        q.s = R;
        q.size = size;
        q.po = ord(st[i].data());
        q.ge = non(st[i].data(), 0);
        q.id = F.v.size();
        F.v.push_back(q);
        F.bits.insert(F.bits.end(), st[i].begin(), st[i].end());
        return;
      }
      int z = ord_[i];
      for (int take = 1; take >= 0; take--) {
        if (z == h && !take && size + n - i - 1 < s) continue;
        auto &t = st[i + 1];
        t = st[i];
        u128 Q = take ? R | bit(z) : R;
        if (take && R)
          for (int j : has[i])
            if ((t[j >> 6] >> (j & 63) & 1) && !isAP(Q & gs[j])) t[j >> 6] &= ~(1ull << (j & 63));
        for (int j : last[i])
          if (!(Q & gs[j])) t[j >> 6] &= ~(1ull << (j & 63));
        if (ord(t.data()) < p || non(t.data(), g) < g) continue;
        self(self, i + 1, Q, size + take, take ? min(lo, z) : lo, take ? max(hi, z) : hi);
        if (!F.done) return;
      }
    };
    (void)wo;
    rec(rec, 0, 0, 0, n, -1);
    return F;
  }
};
