// Families on n sites with a triple, all of whose triples share at least two sites, when some row of
// size four or less breaks the common pair (first threshold r = 4).  For every second threshold s, both cases
// (one triple / several triples), every root h, every pivot c and every number P of ordinary rows, the
// program shows that the family has at most B(n) = 1 + n(n-1)/2 + floor((n-1)/4) members.
//
// Names: h lies in all rows shorter than s; c lies in every span; P, G and Z count ordinary, nonunit genuine
// and crooked rows.  Each position gets a lower bound on G from an upper bound on Z.  The list of rows that
// meet enough genuine rows is then built explicitly and coloured.  A position is left if P+G+Z can still
// reach the target.
#include "posn.h"
#include "rows.h"
#include "labels.h"
#include "pivot.h"
#include <cstring>
#include <ctime>
static int n, N;
static Grid Gd;
static RootTab RT[10];
static ll T0;
static int clsOf(int k) { return k <= 4 ? 0 : min(k, 9); }
static vector<ll> bestCorr(int q, int S) {
  vector<ll> v;
  for (int g = 1; g <= N; g++) {
    ll c = Gd.corr(q, g, S);
    v.push_back(c);
    if (g <= N / 2) v.push_back(c);
  }
  sort(v.rbegin(), v.rend());
  return v;
}
static ll cap(ll x) { return (x + 2) * (x + 2) / 4; }
static ll disc(ll f, int J, int S) {
  if (f <= 0 || J <= 0) return 0;
  ll x = 0;
  while ((J - 1) * cap(S) + cap(S + x) < f) x++;
  return x;
}
static ll genPair(int lo, int hi) {
  ll best = 0;
  for (int g = 1; g <= N; g++) {
    ll s = 0;
    for (int l = lo; l <= hi; l++)
      for (int b = 1; b < l; b++)
        if (g % b == 0 && (ll)(l - 1) * (g / b) <= N) s += l - b;
    best = max(best, s);
  }
  return best;
}
static ll genTriple(int lo, int hi) {
  ll best = 0;
  for (int g = 1; 2 * g <= N; g++) {
    ll s = 0;
    for (int l = lo; l <= hi; l++)
      for (int b = 1; 2 * b < l; b++)
        if (g % b == 0 && (ll)(l - 1) * (g / b) <= N) s += l - 2 * b;
    best = max(best, s);
  }
  return best;
}
// variant: 0 plain; 1 sole triple, r=4, no five-slot assignment; 2 the same with five slots
struct Cfg {
  int cs, r, s, k, j, a;
  ll shortMax, shortGen;
  bool ii;
  int variant;
  ll U1, U2, target;
  int nl;
  ll Q = 0;
  int ex = 0;
  bool apT = false;
};
struct Caps {
  ll qa = INF, qb = INF, qj = INF;
  ll as = INF, ar = INF, ja = INF, bs = INF, br = INF, jb = INF, js = INF, jr = INF, qar = INF,
     qbr = INF; // jr,qar,qbr: only rows of size >= r; rows paying one short at slots / at the root / at distance one,
                // through and missing h; joint
  void cut(const Caps &o) {
    qa = min(qa, o.qa);
    qb = min(qb, o.qb);
    qj = min(qj, o.qj);
    as = min(as, o.as);
    ar = min(ar, o.ar);
    ja = min(ja, o.ja);
    bs = min(bs, o.bs);
    br = min(br, o.br);
    jb = min(jb, o.jb);
    js = min(js, o.js);
    jr = min(jr, o.jr);
    qar = min(qar, o.qar);
    qbr = min(qbr, o.qbr);
  }
};
struct Item {
  int cfg;
  int P;
  ll da, db, dt;
  ll Wr;
  ll T1, T2, X1, X2, Wh, Y1, Y2, Wa, H;
  int g, gu;
};
struct Bud {
  vector<ll> la, s1, s2;
};
struct Bound {
  map<int, Bud> br;
  map<int, ll> KR;
  int k, s, p, g;
  ll J, A, L;
  vector<ll> la, star1, star2, top, la5, star15, star25, top5;
  bool colored = false;
  ll J5 = INF, A5 = INF;
  int pub = 1 << 30, gub = 1 << 30;
  vector<Cand> v;
  vector<uint64_t> al;
  ll KJ = INF, KA = INF, KL = INF, K5 = INF, KA5 = INF;
  int lev = 0;
}; // la: sorted budgets at h; star: sums over j slots with one centre; top: sorted budgets of single pairs
static ll zcore(const Cfg &F, const Item &x, const Caps &K, int kr, ll Wh) {
  int m = max(F.s, F.k);
  int d1, d2, e1, e2;
  rates(clsOf(kr), d1, d2);
  rates(clsOf(m), e1, e2);
  ll f1, f2, g1, g2;
  tripleRate(kr, f1, f2);
  tripleRate(m, g1, g2);
  ll slot = (F.ii && F.k > 4) ? n - 4 : 0;
  ll A0 = max(0LL, min(x.X1, Wh / d1)), B0 = max(0LL, min(x.Y1, x.Wa / e1 + slot));
  if (K.qa < INF) A0 = min(A0, max(0LL, K.qa - x.da) / 2);
  if (K.qb < INF) B0 = min(B0, max(0LL, K.qb - x.db) / 2);
  ll ar = min(K.ar, A0), br = min(K.br, B0);
  A0 = min(A0, (Wh + (d2 - d1) * ar) / d2);
  B0 = min(B0, (x.Wa + (e2 - e1) * br) / e2 + slot);
  ll T0_ = x.T1;
  if (K.qj < INF) T0_ = min(T0_, max(0LL, K.qj - x.dt) / 2);
  if (K.qa < INF && K.qb < INF) T0_ = min(T0_, max(0LL, K.qa + K.qb - x.dt) / 2);
  ll best = -1;
  ll top = min({K.as, A0, K.js});
  for (ll a1 = K.js >= A0 + B0 ? top : 0; a1 <= top; a1++) {
    ll b1 = min(K.bs, K.js - a1);
    ll A = max(0LL, min(A0, (x.X2 + a1) / 2)), B = max(0LL, min(B0, (x.Y2 + min(b1, B0)) / 2));
    ll tot = min({A + B, T0_, (x.T2 + a1 + min(b1, B0)) / 2});
    if (tot <= best) continue;
    ll aa = min(K.ja, A), bb = min(K.jb, B);
    ll rest = x.H - f1 * aa - g1 * bb;
    if (rest < 0) {
      best = max(best, min(tot, x.H / f1));
      continue;
    }
    ll a2 = min(A - aa, rest / f2);
    rest -= a2 * f2;
    ll b2 = min(B - bb, rest / g2);
    best = max(best, min(tot, aa + a2 + bb + b2));
  }
  return best;
}
// all rows from size four up; or rows from size r up, the shorter crooked rows being at most Q
static ll zmax(const Cfg &F, const Item &x, const Caps &K) {
  ll z = zcore(F, x, K, F.k, x.Wh);
  if (F.variant == 3) {
    Caps L = K;
    L.as = min(L.as, K.jr);
    L.ar = min(L.ar, K.jr);
    L.ja = min(L.ja, K.jr);
    L.bs = min(L.bs, K.jr);
    L.br = min(L.br, K.jr);
    L.jb = min(L.jb, K.jr);
    L.js = min(L.js, K.jr);
    L.qa = min(L.qa, K.qar);
    L.qb = min(L.qb, K.qbr);
    z = min(z, F.Q + zcore(F, x, L, F.r, x.Wr));
  }
  return z;
}
static Pivot Pv;
static int BOX = 16, TB = 16, LEV = 1, BOXP = 16;
struct Stat {
  ll lists = 0;
  ll exam = 0, left = 0, end = 0, colorings = 0;
  ll points = 0, fulls = 0, triples = 0;
} st;
static vector<string> surv;
static vector<Cfg> cf;
static void budgets(Bound &b, const vector<const Cand *> &v,
                    int h) { // called for all rows, and again for rows of size >= 5
  static vector<u128> E1, E2;
  E1.assign(n * n, 0);
  E2.assign(n * n, 0);
  for (auto r : v) {
    bool th = r->s >> h & 1;
    auto &E = th ? E1 : E2;
    for (u128 t = r->s; t; t &= t - 1) {
      int z = lowb(t);
      u128 D = r->s ^ bit(z);
      if (!isAP(D)) continue;
      if (th && z == h) continue;
      int q[128], m = 0;
      for (u128 u = D; u; u &= u - 1) q[m++] = lowb(u);
      for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++) E[q[i] * n + q[j]] |= bit(z);
    }
  }
  auto val = [&](const vector<u128> &E, int x, int y) {
    if (x > y) swap(x, y);
    return (ll)n - 2 + popc(E[x * n + y]) + Gd.Hm[y - x];
  };
  b.la.clear();
  for (int x = 0; x < n; x++)
    if (x != h) b.la.push_back(val(E1, h, x));
  sort(b.la.rbegin(), b.la.rend());
  b.la.resize(min<size_t>(b.la.size(), 32));
  b.star1.assign(32, 0);
  b.star2.assign(32, 0);
  b.top.clear();
  vector<ll> w;
  for (int x = 0; x < n; x++)
    if (x != h) {
      w.clear();
      for (int y = 0; y < n; y++)
        if (y != x && y != h) w.push_back(val(E2, x, y));
      sort(w.rbegin(), w.rend());
      for (int y = x + 1; y < n; y++)
        if (y != h) b.top.push_back(val(E2, x, y));
      ll a1 = 0, a2 = 0;
      for (int j = 0; j < 31 && j < (int)w.size(); j++) {
        a1 += max(0LL, min<ll>(2 * (n - 1 - j - 2), w[j] - 1 - j));
        a2 += max(0LL, min<ll>(2 * (n - 2 - j - 2), w[j] - 2 - j));
        b.star1[j + 1] = max(b.star1[j + 1], a1);
        b.star2[j + 1] = max(b.star2[j + 1], a2);
      }
    }
  sort(b.top.rbegin(), b.top.rend());
  b.top.resize(8);
}
static ll APh(int h) { return h / 2 + (N - h) / 2 + min(h, N - h); }
static map<array<int, 3>, ll> lab; // analytic one-deletion bounds at the current pivot
static ll label(int c, int k, int k0, int p, int s) {
  auto key = array<int, 3>{k * 100 + k0, p, s};
  auto it = lab.find(key);
  if (it != lab.end()) return it->second;
  return lab[key] = oneDeletion(n, c, k, k0, p, s);
}
struct CB {
  int p, g, pub, gub;
  ll KJ, K5;
};
static vector<CB> ctab; // colourings at a pivot, valid for every h and s
static void capFive(const Cfg &F, Caps &K, ll J5, ll A5,
                    int h) { // rows of size >= 5 are bounded; quartets paying one unit are the exceptions
  if (F.k != 4) return;
  if (F.s > 4) {
    K.bs = min(K.bs, J5);
    K.br = min(K.br, J5);
    K.jb = min(K.jb, J5);
  }
  if (F.variant != 1 && F.variant != 3) return;
  if (F.s > 4 || F.variant == 3) {
    ll E = (n - 3) + APh(h), e = min<ll>(E, 3 * F.s + n - 3);
    if (F.variant == 3) E = e = F.ex;
    K.as = min(K.as, A5 + e);
    K.ar = min(K.ar, A5 + E);
    K.js = min(K.js, J5 + e);
  } else {
    K.js = min(K.js, J5 + 30 + n - 2);
    K.as = min(K.as, A5 + 30 + n - 2);
    K.ar = min(K.ar, A5 + n - 2 + APh(h));
  }
}
static Caps baseCaps(const Cfg &F, const Item &x, int h, int c, const vector<Bound> &cache, bool useLab) {
  Caps K;
  int m = max(F.s, F.k);
  ll J5 = INF, Jm = INF, Jc = INF;
  if (useLab) {
    J5 = label(c, F.k, max(F.k, 5), x.P, F.s);
    if (m >= 5) Jm = m == max(F.k, 5) ? J5 : label(c, F.k, m, x.P, F.s);
    if (F.variant == 3) K.jr = label(c, F.k, F.r, x.P, F.s);
  }
  {
    ll t = x.P + x.g;
    for (auto &b : ctab)
      if (b.p <= x.P && b.g <= x.g) {
        if (b.K5 < INF) J5 = min(J5, max(0LL, b.K5 - t));
        if (b.KJ < INF) Jc = min(Jc, max(0LL, b.KJ - t));
      }
  }
  J5 = min(J5, Jc);
  if (m >= 5) Jm = min(Jm, J5);
  if (F.k >= 5) {
    K.as = K.ar = K.ja = K.js = J5;
    K.bs = K.br = K.jb = Jm;
  } else {
    if (m >= 5) K.bs = K.br = K.jb = Jm;
    if (F.variant == 3) {
      K.as = K.ar = K.js = J5 + F.ex;
    }
    if (F.variant == 1) {
      if (F.s > 4) {
        ll E = (n - 3) + APh(h);
        K.as = J5 + min<ll>(E, 3 * F.s + n - 3);
        K.ar = J5 + E;
        K.js = K.as;
      } else {
        K.js = J5 + 30 + n - 2;
        K.ar = J5 + n - 2 + APh(h);
      }
    }
  }
  {
    Caps q;
    q.as = q.ar = q.ja = q.bs = q.br = q.jb = q.js = Jc;
    K.cut(q);
  }
  for (auto &b : cache)
    if (b.k <= F.k && b.s <= F.s && b.p <= x.P && b.g <= x.g) {
      Caps q;
      q.as = q.ar = q.ja = b.A;
      q.bs = q.br = q.jb = b.L;
      ll t = x.P + x.g;
      auto k = [&](ll K) { return K < INF ? max(0LL, K - t) : INF; };
      {
        ll a = k(b.KA), l = k(b.KL);
        q.as = min(q.as, a);
        q.ar = min(q.ar, a);
        q.ja = min(q.ja, a);
        q.bs = min(q.bs, l);
        q.br = min(q.br, l);
        q.jb = min(q.jb, l);
        q.js = min(q.js, k(b.KJ));
      }
      {
        auto i = b.KR.find(F.r);
        if (i != b.KR.end()) q.jr = min(q.jr, k(i->second));
      }
      if (b.K5 < INF || b.KA5 < INF) capFive(F, q, k(b.K5), k(b.KA5), h);
      if (!b.la.empty()) {
        auto sl = [&](ll v, int e) { return max(0LL, min<ll>(2 * (n - e - 2), v - e)); };
        q.qa = 0;
        for (int i = 0; i < F.s; i++) q.qa += sl(b.la[i], i);
        q.qb = 0;
        if (F.variant == 2) {
          const int ex[5] = {1, 2, 2, 3, 3};
          for (int i = 0; i < 5; i++) q.qb += sl(b.top[i], ex[i]);
        } else {
          q.qb = b.star1[F.j] + b.star2[F.a];
          if (F.ii && F.k > 4) q.qb += sl(b.top[0], 2);
        }
        if (F.variant == 3) {
          auto i = b.br.find(F.r);
          if (i != b.br.end()) {
            q.qar = 0;
            for (int t = 0; t < F.s; t++) q.qar += sl(i->second.la[t], t);
            q.qbr = i->second.s1[F.j] + i->second.s2[F.a];
          }
        }
        if (F.variant == 3) {
          ll a = F.ex;
          for (int i = 0; i < F.s; i++) a += sl(b.la5[i], i);
          q.qa = min(q.qa, a);
        }
        if (F.variant == 1) {
          if (F.s == 4) {
            ll ex = 30 + n - 2, a = 0;
            for (int i = 0; i < F.s; i++) a += sl(b.la5[i], i);
            ll bb = b.star15[F.j] + b.star25[F.a];
            q.qj = a + bb + ex;
            q.qa = min(q.qa, a + ex);
            q.qb = min(q.qb, bb + ex);
          } else {
            ll a = sl(b.la[0], 0) + 3 * (F.s - 1);
            for (int i = 1; i < F.s; i++) a += sl(b.la5[i - 1], i);
            q.qa = min(q.qa, a);
          }
        }
      }
      K.cut(q);
    }
  return K;
}
static int DG = 8;
static bool point(int p, int g, int c) {
  p = p / DG * DG;
  g = g / DG * DG;
  if (p < Pv.pmin) abort();
  for (auto &b : ctab)
    if (b.p == p && b.g == g) return false;
  auto al = Pv.alive(0, 4, 4);
  CB b{p, g, 0, 0, INF, INF};
  Pv.refine(al, p, g, b.pub, b.gub);
  if (b.pub >= p && b.gub >= g) {
    int lo = g, hi = b.gub;
    while (lo < hi) {
      int mid = (lo + hi + 1) / 2, pu, gu;
      auto a2 = al;
      Pv.refine(a2, p, mid, pu, gu);
      if (pu >= p && gu >= mid)
        lo = mid;
      else
        hi = mid - 1;
    }
    b.gub = lo;
    auto v = Pv.cands(al, 0, 4, 4, p, g);
    sort(v.begin(), v.end(), Pivot::before);
    vector<const Cand *> w, w5;
    for (auto &r : v) {
      w.push_back(&r);
      if (r.size >= 5) w5.push_back(&r);
    }
    b.KJ = Pv.color(al, w, 1 << 30, p, g);
    b.K5 = Pv.color(al, w5, 1 << 30, p, g);
  }
  ctab.push_back(b);
  st.points++;
  return true;
}
struct FB {
  int h, s, k, p, g;
  ll K;
  size_t mv;
};
static vector<FB> fc, fh;
static size_t MAXV = 15000, VC = 6000;
static ll MAXN = 300000; // colourings of complete lists; fc: no condition at h
static bool fullPoint(int h, int c, int s, int k, int p, int g, ll goal, size_t mv) {
  auto &t = s == k && !Pv.T ? fc : fh;
  for (auto &b : t)
    if (b.k == k && b.s == s) {
      if (b.p == p && b.g == g && (b.K < INF || b.mv >= mv)) return false;
      if (b.K >= INF && b.mv >= mv && p <= b.p && g <= b.g) return false;
    }
  FB b{h, s, k, p, g, INF, mv};
  auto al = Pv.alive(h, s, k);
  int pu, gu;
  Pv.refine(al, p, g, pu, gu);
  if (pu < p || gu < g)
    b.K = 0;
  else {
    auto F = Pv.full(al, s == k && !Pv.T ? 0 : h, s, k, p, g, mv, mv * 20);
    if (F.done) {
      vector<const Cand *> w;
      for (auto &r : F.v) w.push_back(&r);
      sort(w.begin(), w.end(), [](const Cand *a, const Cand *b) { return Pivot::before(*a, *b); });
      ll K = Pv.color(al, w, (int)goal, p, g, &F.bits);
      b.K = K;
    }
  }
  t.push_back(b);
  st.fulls++;
  return true;
}
static void solve(int h, int c, vector<Item> it, vector<Bound> &cache, int depth) {
  int k = cf[it[0].cfg].k, s = cf[it[0].cfg].s;
  int lp = -1, lg = -1, lastp = -1, lastg = 0;
  for (int round = 0;; round++) {
    vector<Item> nx;
    for (auto &x : it) {
      auto &F = cf[x.cfg];
      bool dead = false;
      for (auto *t : {&fc, &fh})
        for (auto &b : *t)
          if (b.p <= x.P && b.g <= x.g && b.k <= k && b.s <= s && b.K < F.target) dead = true;
      if (dead) continue;
      for (int rep = 0; rep < 16; rep++) {
        for (auto &b : ctab)
          if (b.p <= x.P && b.g <= x.g) {
            x.gu = min(x.gu, b.gub);
            if (x.P > b.pub) dead = true;
          }
        for (auto &b : cache)
          if (b.k <= k && b.s <= s && b.p <= x.P && b.g <= x.g) {
            x.gu = min(x.gu, b.gub);
            if (x.P > b.pub) dead = true;
          }
        if (dead || x.g > x.gu) {
          dead = true;
          break;
        }
        ll z = zmax(F, x, baseCaps(F, x, h, c, cache, true));
        ll g = F.target - x.P - z;
        if (g > x.gu) {
          dead = true;
          break;
        }
        if (g <= x.g) break;
        x.g = g;
      }
      if (!dead) nx.push_back(x);
    }
    it.swap(nx);
    if (it.empty()) return;
    int p = 1 << 30, g = 1 << 30, G = 0, hi = 0;
    for (auto &x : it) {
      p = min(p, x.P);
      hi = max(hi, x.P);
      g = min(g, x.g);
      G = max(G, x.gu);
    }
    int span = hi - p;
    if (s == 4 && !Pv.T && span <= BOXP && g >= lastg + (lastp == p ? max(DG, (G - lastg) / 2) : -(1 << 30))) {
      lastp = p;
      lastg = g;
      if (point(p, g, c)) continue;
    }
    Bound *bb = nullptr;
    for (auto &b : cache)
      if (b.k == k && b.s == s && b.p == p && b.g == g) bb = &b;
    if (!bb && (round == 0 || p > lp + span / 8 || g > lg + (span ? max(2, (G - lg) / 10) : 0))) {
      lp = p;
      lg = g;
      Bound nb;
      nb.k = k;
      nb.s = s;
      nb.p = p;
      nb.g = g;
      nb.J = nb.A = nb.L = INF;
      auto al = Pv.alive(h, s, k);
      Pv.refine(al, p, g, nb.pub, nb.gub);
      if (nb.pub >= p && nb.gub > g) {
        int lo = g, hi2 = nb.gub;
        while (lo < hi2) {
          int mid = (lo + hi2 + 1) / 2, pu, gu;
          auto a2 = al;
          Pv.refine(a2, p, mid, pu, gu);
          if (pu >= p && gu >= mid)
            lo = mid;
          else
            hi2 = mid - 1;
        }
        nb.gub = lo;
      }
      if (nb.pub >= p && nb.gub >= g) {
        if (p < Pv.pmin) abort();
        nb.al = al;
        nb.v = Pv.cands(al, h, s, k, p, g);
        sort(nb.v.begin(), nb.v.end(), Pivot::before);
        vector<const Cand *> v0, v5;
        for (auto &r : nb.v) {
          v0.push_back(&r);
          if (r.size >= 5) v5.push_back(&r);
        }
        if (k == 4) {
          budgets(nb, v5, h);
          nb.la5 = nb.la;
          nb.star15 = nb.star1;
          nb.star25 = nb.star2;
          nb.top5 = nb.top;
        }
        set<int> rs;
        for (auto &x : it)
          if (cf[x.cfg].variant == 3) rs.insert(cf[x.cfg].r);
        for (int r : rs) {
          vector<const Cand *> w;
          for (auto &q : nb.v)
            if (q.size >= r) w.push_back(&q);
          budgets(nb, w, h);
          nb.br[r] = {nb.la, nb.star1, nb.star2};
        }
        budgets(nb, v0, h);
      }
      cache.push_back(std::move(nb));
      st.lists++;
      continue;
    }
    if (bb && max(span, G - g) <= BOX) {
      set<int> rs;
      for (auto &x : it)
        if (cf[x.cfg].variant == 3 && !bb->KR.count(cf[x.cfg].r)) rs.insert(cf[x.cfg].r);
      bool did = false;
      for (int r : rs) {
        vector<const Cand *> w;
        for (auto &q : bb->v)
          if (q.size >= r) w.push_back(&q);
        if (w.size() > VC && max(span, G - g) > 3) continue;
        ll stop = -1;
        for (auto &x : it) {
          auto &F = cf[x.cfg];
          if (F.variant != 3 || F.r != r) continue;
          ll need = F.target - x.P - x.g;
          int a = 0, b = (int)max(0LL, x.X1 + x.Y1) + 1;
          while (a < b) {
            int mid = (a + b) / 2;
            Caps q = baseCaps(F, x, h, c, cache, true);
            q.jr = min<ll>(q.jr, mid);
            if (zmax(F, x, q) >= need)
              b = mid;
            else
              a = mid + 1;
          }
          stop = max<ll>(stop, x.P + x.g + a);
        }
        int K = Pv.color(bb->al, w, (int)stop, p, g);
        bb->KR[r] = K <= stop ? K : INF;
        did = true;
        st.colorings++;
      }
      if (did) continue;
    }
    if (bb && max(span, G - g) <= BOX && bb->lev < LEV && (bb->v.size() <= VC || max(span, G - g) <= 3)) {
      bb->lev = LEV;
      auto thr = [&](bool only5) {
        ll stop = -1;
        for (auto &x : it) {
          auto &F = cf[x.cfg];
          if (only5 && F.variant != 1 && F.variant != 3) continue;
          ll need = F.target - x.P - x.g;
          int a = 0, b = (int)max(0LL, x.X1 + x.Y1) + 1;
          while (a < b) {
            int mid = (a + b) / 2;
            Caps q = baseCaps(F, x, h, c, cache, true);
            if (only5)
              capFive(F, q, mid, mid, h);
            else {
              Caps u;
              u.as = u.ar = u.ja = u.bs = u.br = u.jb = u.js = mid;
              q.cut(u);
            }
            if (zmax(F, x, q) >= need)
              b = mid;
            else
              a = mid + 1;
          }
          stop = max<ll>(stop, x.P + x.g + a);
        }
        return stop;
      };
      auto col = [&](bool only5, ll stop, ll &J, ll &A, ll *L) {
        vector<const Cand *> v, a, b;
        for (auto &r : bb->v)
          if (!only5 || r.size >= 5) {
            v.push_back(&r);
            (r.s >> h & 1 ? a : b).push_back(&r);
          }
        auto one = [&](const vector<const Cand *> &w, ll &K) {
          int x = Pv.color(bb->al, w, min<ll>(stop, K < INF ? K : stop), p, g);
          if (x <= stop) K = min<ll>(K, x);
        };
        one(v, J);
        one(a, A);
        if (L) one(b, *L);
      };
      ll s0 = thr(false);
      col(false, s0, bb->KJ, bb->KA, &bb->KL);
      ll s5 = k == 4 ? thr(true) : -1;
      if (s5 > 0) col(true, s5, bb->K5, bb->KA5, nullptr);
      st.colorings++;
      continue;
    }
    {
      ll goal = 0;
      for (auto &x : it) goal = max(goal, cf[x.cfg].target);
      if (bb && max(span, G - g) <= BOX && (bb->v.size() <= VC / 2 || max(span, G - g) <= 2) &&
          fullPoint(h, c, s, k, p, g, goal, span <= 3 ? 4 * MAXV : MAXV))
        continue;
    }
    if (!Pv.T && max(span, G - g) <= TB) {
      vector<Item> u, v;
      for (auto &x : it) (cf[x.cfg].apT ? u : v).push_back(x);
      if (!u.empty()) { // fix the triple
        for (int d = 1; 2 * d < n; d++)
          for (int e = 0; e < 3; e++) {
            int a = h - e * d;
            if (a < 0 || a + 2 * d >= n || a > c || a + 2 * d < c) continue;
            Pv.T = bit(a) | bit(a + d) | bit(a + 2 * d);
            st.triples++;
            vector<Bound> c2;
            auto f2 = fh;
            auto u2 = u;
            fh.clear();
            solve(h, c, u2, c2, depth + 1);
            fh = f2;
            Pv.T = 0;
          }
        if (v.empty()) return;
        it.swap(v);
        round = -1;
        continue;
      }
    }
    if (span == 0 && g == G) {
      st.end += it.size();
      for (auto &x : it) {
        auto &F = cf[x.cfg];
        Caps q = baseCaps(F, x, h, c, cache, true);
        ll z = zmax(F, x, q);
        char buf[400];
        snprintf(buf, 400,
                 "S n %d cs %d.%d r %d s %d k %d ja %d %d h %d c %d P %d g %d..%d over %lld J %lld A %lld L %lld | X "
                 "%lld %lld Wh %lld Y %lld %lld Wa %lld H %lld",
                 n, F.cs, F.variant, F.r, F.s, F.k, F.j, F.a, h, c, x.P, x.g, x.gu, x.P + x.gu + z - F.target, q.js,
                 q.as, q.bs, x.X1, x.X2, x.Wh, x.Y1, x.Y2, x.Wa, x.H);
        surv.push_back(buf);
      }
      return;
    }
    vector<Item> a, b;
    if (G - g > span) {
      int mid = (g + G) / 2;
      for (auto &x : it) {
        if (x.g <= mid) {
          a.push_back(x);
          a.back().gu = min(x.gu, mid);
        }
        if (x.gu > mid) {
          b.push_back(x);
          b.back().g = max(x.g, mid + 1);
        }
      }
    } else {
      int mid = (p + hi) / 2;
      for (auto &x : it) (x.P <= mid ? a : b).push_back(x);
    }
    if (!b.empty()) solve(h, c, b, cache, depth);
    if (!a.empty()) solve(h, c, a, cache, depth);
    return;
  }
}
static int gmaxAt(int h, int c, int k, int m) {
  int w = c - h;
  (void)w;
  int bz = 0;
  for (int z = 0; z < 12; z++) {
    ll t = 0;
    for (int d = 2; d <= N / (k - 1); d++) {
      ll bd = 0;
      for (int e = 0; e < d; e++) {
        if ((e - z) % std::gcd(d, 12)) continue;
        int len = (N - e) / d + 1;
        if (e > c) continue;
        int ls = (c - e) / d, fe = (c - e + d - 1) / d;
        if (fe >= len) continue;
        ll A = ls + 1, B = len - fe, v;
        int w0 = fe - ls;
        if (h % d == e) {
          ll A1 = h / d + 1;
          v = Rc(A1, B, k - (fe - h / d)) + Rc(A - A1, B, m - w0);
        } else
          v = Rc(A, B, m - w0);
        bd = max(bd, v);
      }
      t += bd;
    }
    bz = max<int>(bz, t);
  }
  return bz;
}
static ll shortCrooked(int r) { return r == 5 ? n - 2 : r == 6 ? n + 3 : r == 7 ? n + 12 : 1LL << 40; }
int main(int argc, char **argv) {
  if (argc < 2) {
    puts("usage: paircase ORDER [REDUCTION [FIRST_PIVOT LAST_PIVOT [ROOT ORDINARY_ROWS]]]\nFAIL no order given");
    return 2;
  }
  n = atoi(argv[1]);
  if (n < 28 || n > 79) {
    puts("FAIL the order must be between 28 and 79");
    return 2;
  }
  N = n - 1;
  int rlo = 4, rhi = 4, cs0 = 0, verbose = 10;
  ll dT = argc > 2 ? atoi(argv[2]) : 0;
  int c0 = argc > 4 ? atoi(argv[3]) : 0, c1 = argc > 4 ? atoi(argv[4]) : n - 1;
  int h0 = argc > 6 ? atoi(argv[5]) : -1, p0 = argc > 6 ? atoi(argv[6]) : -1; // -1: all

  auto T = clock();
  Gd.build(n, N);
  if (n <= 79) Gd.b0max[2][6] = min(Gd.b0max[2][6], 1LL);
  Gd.buildDouble();
  for (int c : {0, 5, 6, 7, 8, 9}) RT[c].build(N, c);
  int smax = cutoff(n) - 1;
  T0 = Bn(n) + 1 - dT;
  for (int cs = 1; cs <= 2; cs++)
    if (!cs0 || cs == cs0)
      for (int s = 4; s <= smax; s++)
        for (int r = max(4, rlo); r <= min(s, rhi); r++) {
          int k = r;
          auto add = [&](Cfg F) {
            int m = max(F.s, F.k);
            ll *U[3] = {0, &F.U1, &F.U2};
            for (int q = 1; q <= 2; q++) {
              int S = max(0, m - 2 - q);
              auto bc = bestCorr(q, S);
              ll u = 0;
              if (F.variant == 2) {
                const int ex[5] = {1, 2, 2, 3, 3};
                for (int t = 0; t < 5; t++) u += max(0LL, (ll)n - ex[t] - 2 + bc[t]);
                *U[q] = u;
                continue;
              }
              for (int t = 0; t < F.j; t++) u += max(0LL, (ll)n - 1 - t - 2 + bc[t]);
              for (int t = 0; t < F.a; t++) u += max(0LL, (ll)n - 2 - t - 2 + bc[t]);
              if (F.ii && k > 4) u += max(0LL, (ll)n - 4 + bc[0]);
              *U[q] = u;
            }
            F.nl = F.variant == 2 ? 5 : F.j + F.a + (F.ii ? 1 : 0);
            F.target = T0 - F.shortMax;
            cf.push_back(F);
          };
          if (r == 4) {
            if (cs == 1) {
              add({1, r, s, 4, 3, 3, 1, 0, false, 1, 0, 0, 0, 0});
              add({1, r, s, 4, 3, 3, 1, 0, false, 2, 0, 0, 0, 0});
            } else
              add({2, r, s, 4, 3 + (r == s), 0, n - 2, 0, true, 0, 0, 0, 0, 0});
          } else {
            ll q = min(shortCrooked(r), n - 2 + genPair(4, r - 1));
            k = 4; // quartets stay in the family; they contain the common pair and h
            auto add3 = [&](Cfg F, ll Q, int ex, bool ap) {
              F.Q = Q;
              F.ex = ex;
              F.apT = ap;
              add(F);
            };
            if (cs == 1) {
              add3({1, r, s, 4, r - 1 + (r == s), r - 3, 1, 0, false, 3, 0, 0, 0, 0}, q, n - 2, false);
              add3({1, r, s, 4, r - 1, r - 1, 1, 0, false, 3, 0, 0, 0, 0}, 0, 0, false); // no row of H shorter than r
              add3({1, r, s, 4, r - 1, r - 1, 1, 0, false, 3, 0, 0, 0, 0},
                   min(r == 5   ? (ll)n - 2
                       : r == 6 ? (ll)n - 1
                                : 1LL << 40,
                       n - 2 + genTriple(4, r - 1)),
                   n - 3, true);
            } // shorter rows contain T, a progression
            else
              add3({2, r, s, 4, r - 1 + (r == s), 0, n - 2, 0, true, 3, 0, 0, 0, 0}, q, n - 2, false);
          }
        }
  set<int> ks;
  for (auto &F : cf) ks.insert(F.k);
  for (int c = c0; c <= c1; c++)
    for (int k : ks) {
      lab.clear();
      if (k == *ks.begin()) {
        ctab.clear();
        fc.clear();
      }
      vector<ll> tc;
      tripleCover(n, c, k, tc);
      map<int, vector<vector<ll>>> sec; // by class
      set<int> cb;
      for (auto &F : cf)
        if (F.k == k) cb.insert(clsOf(max(F.s, F.k)));
      for (int b : cb) {
        auto &v = sec[b];
        v.resize(n);
        for (int a = 0; a < n; a++)
          if (a <= c)
            Pos::cover(RT[b], a, N - a, c - a, k, v[a]);
          else
            Pos::cover(RT[b], N - a, a, a - c, k, v[a]);
      }
      vector<ll> missAll(n);
      for (int a = 0; a < n; a++) missAll[a] = a <= c ? Rc(c - a, n - c, k) : Rc(c + 1, a - c, k);
      for (int h = 0; h <= c; h++) {
      if (h0 >= 0 && h != h0) continue;
        int w = c - h;
        vector<ll> ch;
        Pos::cover(RT[clsOf(k)], h, N - h, w, k, ch);
        map<int, vector<ll>> chr_;
        for (int r = 5; r <= 9; r++) Pos::cover(RT[r], h, N - h, w, k, chr_[r]);
        vector<Bound> cache;
        fh.clear();
        ll F1 = Rc(h + 1, n - c, k - w);
        int S1 = max(0, k - 3), S2 = max(0, k - 4);
        map<int, array<vector<ll>, 3>> w2; // by class: second-site room as a function of P
        vector<ll> vq[3];
        for (int q = 1; q <= 2; q++) {
          for (int x = 0; x < n; x++)
            if (x != h) vq[q].push_back(Gd.corr(q, abs(x - h), q == 1 ? S1 : S2));
          sort(vq[q].rbegin(), vq[q].rend());
        }
        for (int s = k; s <= smax; s++) {
          int m = max(s, k);
          vector<int> ids;
          for (size_t i = 0; i < cf.size(); i++)
            if (cf[i].k == k && cf[i].s == s) ids.push_back(i);
          if (ids.empty()) continue;
          ll O1 = Rc(w, n - c, m), Pm = F1 + O1;
          int g = gmaxAt(h, c, k, m);
          int cbk = clsOf(m);
          auto &W2 = w2[cbk];
          if (W2[0].empty())
            for (int t = 0; t < 2; t++) W2[t].assign(F1 + Rc(w, n - c, k) + 1, -1);
          ll V1 = 0, V2 = 0;
          for (int t = 0; t < s; t++) {
            V1 += max(0LL, n - t - 2 + vq[1][t]);
            V2 += max(0LL, n - t - 2 + vq[2][t]);
          }
          vector<Item> items;
          for (ll P = Pm; P >= 0; P--) {
          if (p0 >= 0 && P != p0) continue;
            if (W2[0][P] < 0) {
              ll a1 = 0, a2 = 0;
              for (int a = 0; a < n; a++)
                if (a != h) {
                  auto &cc = sec[cbk][a];
                  ll fa = max(0LL, P - missAll[a]);
                  if (fa >= (ll)cc.size()) continue;
                  ll W = RT[cbk].at(a, N - a) - cc[fa];
                  if (W > a1) {
                    a2 = a1;
                    a1 = W;
                  } else
                    a2 = max(a2, W);
                }
              W2[0][P] = a1;
              W2[1][P] = a1 + a2;
            }
            ll fo = max(0LL, P - O1), oo = max(0LL, P - F1);
            int R1 = max(0, m - 3), R2 = max(0, m - 4);
            bool any = false;
            for (int i : ids) {
              auto &F = cf[i];
              st.exam++;
              Item x;
              x.cfg = i;
              x.P = P;
              x.X1 = V1 - disc(fo, s, S1);
              x.X2 = V2 - disc(fo, s, S2);
              x.da = disc(fo, s, 0);
              x.db = disc(oo, F.nl, 0);
              x.dt = disc(P, s + F.nl, 0);
              x.T1 = V1 + F.U1 - disc(P, s + F.nl, max(S1, R1));
              x.T2 = V2 + F.U2 - disc(P, s + F.nl, max(S2, R2));
              x.Y1 = F.U1 - disc(oo, F.nl, R1);
              x.Y2 = F.U2 - disc(oo, F.nl, R2);
              x.Wh = max(0LL, RT[clsOf(k)].at(h, N - h) - ch[min<ll>(fo, ch.size() - 1)] -
                                  (k > 4 ? F.shortMax - F.shortGen : 0));
              x.Wr = 0;
              if (F.variant == 3) {
                int q = clsOf(F.r);
                auto &v = chr_[q];
                x.Wr = max(0LL, RT[q].at(h, N - h) - v[min<ll>(fo, v.size() - 1)]);
              }
              x.Wa = F.ii ? W2[0][P] : W2[1][P];
              x.H = max(0LL, D3(n) - tc[min<ll>(P, tc.size() - 1)]);
              ll z = zmax(F, x, Caps());
              if (P + g + z >= F.target) {
                x.g = max(0LL, F.target - P - z);
                z = zmax(F, x, baseCaps(F, x, h, c, cache, true));
              }
              if (P + g + z < F.target) continue;
              any = true;
              x.g = max(0LL, F.target - P - z);
              x.gu = g;
              if (x.g <= g) {
                items.push_back(x);
                st.left++;
              }
            }
          }
          if (!items.empty()) {
            int lo = 1 << 30;
            for (auto &x : items) lo = min(lo, x.P);
            lo = max(0, lo - DG);
            if (Pv.c != c || lo < Pv.pmin) {
              Pv.build(n, c, max(0, lo - (int)(Pm - lo) / 3));
            }
            solve(h, c, items, cache, 0);
          }
        }
      }
    }
  double el = double(clock() - T) / CLOCKS_PER_SEC;
  for (size_t i = 0; i < surv.size() && (int)i < verbose; i++) puts(surv[i].c_str());
  printf("n=%d: %lld left by the position bounds, %lld lists, %lld colourings, %.0f s\n", n, st.left,
         st.lists + st.points + st.fulls, st.colorings + st.points + st.fulls, el);
  printf("%s n=%d, first threshold 4, pivots %d..%d%s, target lowered by %lld: %lld positions, %lld left\n",
         st.end ? "FAIL" : "PASS", n, c0, c1, h0 >= 0 ? " (one root and ordinary count)" : "", dT, st.exam, st.end);
  return st.end ? 1 : 0;
}
