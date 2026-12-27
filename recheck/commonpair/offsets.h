// Orders 106 and above: only the offset w = c - h is fixed, not the position.  Orders are not grouped.
static vector<ll> Hcap; // Hcap[p]: most intrinsic triples when at least p ordinary rows (length >= 4) are present
static void tripleBudget() {
  ll top = n * n / 4 + n; Hcap.assign(top + 1, D3all);
  // price rho per ordinary row: rows * rho - covered triples <= Phi(rho); the maximum is at balanced arms
  for (ll rho = 1; rho <= 2 * n; rho++) {
    vector<ll> V(n + 1, 0), CV(n + 1, 0), C(n + 1, 0);
    for (int k = 1; k < n; k++) { ll w = Ftri(k) - Ftri(k - 1); C[k] = C[k - 1] + w; V[k] = k >= 3 ? pos(rho - w) : 0; CV[k] = CV[k - 1] + V[k]; }
    ll cur = 0, phi = 0;
    for (int h = 1; h < n; h++) { int a = (h + 1) / 2; cur += (a >= 3 ? rho : 0) - C[a] + CV[h] - CV[a]; phi = max(phi, cur); }
    for (ll p = 0; p <= top; p++) Hcap[p] = min(Hcap[p], D3all + phi - rho * p);
  }
}
static ll stock(ll L, ll k) { ll s = 0; for (ll j = max(1LL, k); j <= L; j++) s += min(j, L + 1 - j); return s; }

static map<pair<int, ll>, ll> anyMemo;
static ll stepP = 1;
static ll Jany(int k, ll p) { // largest value over all pivots; rounding p down is safe
  ll q = p / stepP * stepP; auto key = make_pair(k, q); auto it = anyMemo.find(key); if (it != anyMemo.end()) return it->second;
  return anyMemo[key] = labelBound(n, -1, 4, k, q, smax);
}
struct OffConf { bool ii; int r, s, j, a; ll V, U, V1, U1, A, Y, Q; };
struct OffP { ll J_r, J_s, H, d, sq; };
struct OffW { ll G, Pmax; int w; };
static ll offsetBound(const OffConf &F, const OffP &x, int w, ll p, ll beta, const ll *Ek, const vector<ll> &radialE, const vector<vector<pair<ll, ll>>> &radialT) {
  int r = F.r, s = F.s, ex = F.ii;
  ll p0 = pos(p - R(w, n - w, s)), p1 = pos(p - stock(n - w, max(1, 4 - w)));
  ll d0 = Dsave(s, p0), d1 = Dsave(F.j + F.a + ex, p1), d0b = max(d0, Dsave(2, p0) - 1);
  ll Q = F.Q, Z = F.V + F.U - x.d;
  Z = min(Z, fl(F.V1 + F.U1 - x.d + x.J_r + Q, 2)); Z = min(Z, fl(F.A + x.J_r + 2 * Q, 2));
  ll U2 = min(F.Y, F.U1 - d1), y = min(F.U - d1, fl(U2 + x.J_s, 2));
  Z = min(Z, fl(F.V1 - d0 + U2 + x.J_r + Q, 2));
  ll C = min(F.V - d0b, fl(F.V1 - d0 + x.J_r + Q, 2));
  auto X = [&](ll m, ll w_) { if (m <= 0) return 0LL; ll t = max({3LL, w_, csqrt(4 * m) + w_ - 2}); return c2(t) - (t + 2 - w_) * (t + 2 - w_) / 4 + m; };
  ll avail = c2(N) - X(p0, w);
  C = min(C, fl(avail + beta, 2)); if (r >= 5) { int k = min(r, 9); C = min(C, Q + fl(avail + Ek[k], max(3, k - 3))); }
  ll E = 0; if (w) { E = radialE[0]; for (auto &t : radialT[w]) if (p <= t.first) E += t.second; }
  C = min(C, fl(F.V + c2(n) - X(p, 0) - pos(x.sq - 2) + E, 2));
  ll T = price(TR2, 322, r), L = price(TR2, 322, s), H = x.H;
  for (int opt = 0; opt < 2; opt++) {
    ll f = price(TR1, 175, r), e = price(TR1, 175, s), br = 0, bs = 0;
    if (opt) { if (r < 6) continue; f = min(T, c2(r - 1) - (r - 1) / 2); e = min(L, c2(s - 1) - (s - 1) / 2); br = refund(r, f); bs = refund(s, e); }
    y = min(y, min(fl(H + bs, e), fl(H + bs + (L - e) * x.J_s, L)));
    Z = min(Z, min(fl(H + br + (f - 2) * Q, f), fl(H + br + (T - 2) * Q + (T - f) * x.J_r, T)));
    if (e >= f) Z = min(Z, fl(H + br + bs + (f - 2) * Q + (e - f) * C, e));
    if (e >= f && L >= T) Z = min(Z, fl(H + br + bs + (T - 2) * Q + (L - T) * C + (T - f) * x.J_r + pos(L - e - T + f) * x.J_s, L));
  }
  return min(Z, C + y);
}
static ll runOffsets(ll &tested, string &worst) {
  static vector<vector<pair<ll, ll>>> radT; radT.assign(n, {}); vector<ll> radE(1, N / 4);
  for (int u = 1; 3 * u <= N; u++) for (int d = 1; d < u; d++) radE[0] += u % d == 0;
  for (int w = 1; w < n; w++) for (int u = 1; 2 * u <= N; u++) if (u < w && w < 2 * u) {
    ll m = 0; for (ll i : {0LL, (ll)N - 2 * u}) m = max(m, (ll)(w - u) * (n - i - w) + (ll)(2 * u - w) * (i + u + 1)); radT[w].push_back({m, u - 1}); }
  ll beta = 3 * N / 4, Ek[10]; for (int k = 5; k <= 9; k++) { Ek[k] = 0; for (auto &t : PR[k]) Ek[k] += t.j * (N / t.v); }
  tripleBudget(); anyMemo.clear(); stepP = max(1, n / 16);
  auto Vi = [&](int i, int t) { return (ll)t * (n - i - 2) - c2(t); };
  auto half = [&](int i, int t, int m0) { return t <= 0 ? 0LL : min(Vi(i, t) + extra(t), fl((ll)N * (n - 2) + extra(N) - (ll)i * (n - 2), m0 - 1)); };
  ll open = 0, best = -INF;
  // genuine rows of one pitch: t sites on the line, e, f = upper / lower part of w / d
  auto mode = [&](int t, int e, int f, int lo, int s) { ll m = stock(t, max(lo, s)); for (int A = 1; A <= t - e; A++) { int B = t + 1 - e - A; m = max(m, R(A, B, lo - e) + R(f, B, s - e + f)); } return m; };
  for (int r = 4; r <= smax; r++) for (int s = r; s <= smax; s++) {
    ll so = shortOrd(r), sp = shortPair(r); vector<OffW> W0;
    for (int w = 0; w < n; w++) {
      ll G4 = 0, Gr = 0; for (int d = 2; 3 * d <= N; d++) { int t = 1 + N / d, e = (w + d - 1) / d, f = w / d; G4 += mode(t, e, f, 4, s); if (t >= r) Gr += mode(t, e, f, r, s); }
      W0.push_back({min(G4, Gr + sp), min(mode(n, w, w, 4, s), mode(n, w, w, r, s) + so), w});
    }
    for (int ii = 0; ii < 2; ii++) {
      OffConf F; F.ii = ii; F.r = r; F.s = s; F.j = ii ? r - 1 + (r == s) : r - 1; F.a = ii ? 0 : r - 1;
      F.V = Vi(0, s); F.U = Vi(1, F.j) + Vi(2, F.a); F.V1 = F.V + extra(s); F.U1 = F.U + extra(F.j) + extra(F.a);
      F.A = half(0, s, r) + half(1, F.j, r) + half(2, F.a, r); F.Y = half(1, F.j, s) + half(2, F.a, s); F.Q = r > 4 ? n - 2 : 0;
      ll target = (ii ? B0(n) + 1 - N : B0(n)) - reduction;
      struct Task { ll p, q; vector<OffW> v; }; vector<Task> S; ll top = 0; for (auto &x : W0) top = max(top, x.Pmax);
      S.push_back({0, top, W0});
      while (!S.empty()) {
        Task K = std::move(S.back()); S.pop_back(); OffP x; ll p = K.p;
        x.H = Hcap[p]; x.d = Dsave(s + F.j + F.a + (ii ? 1 : 0), p); x.sq = csqrt(4 * p);
        vector<OffW> keep; ll wide = 0, wz = 0; int ww = 0;
        for (int round = 0; round < 2; round++) { // first without the bound on one-deletion rows
          x.J_r = round && r >= 5 ? Jany(r, p) : 3LL * n * n; x.J_s = round && s >= 5 ? Jany(s, p) : 3LL * n * n;
          keep.clear(); wide = -INF;
          for (auto &o : K.v) if (o.Pmax >= p) { tested++; ll z = offsetBound(F, x, o.w, p, beta, Ek, radE, radT); ll sl = min(K.q, o.Pmax) + o.G + z - target; if (sl >= 0) { keep.push_back(o); if (sl > wide) wide = sl, wz = z, ww = o.w; } }
          if (keep.empty()) break;
          if (round == 0) K.v = keep;
        }
        if (keep.empty()) continue;
        if (K.p == K.q) { open += keep.size(); if (wide > best) { best = wide; char b[160]; snprintf(b, 160, "worst: %s r %d s %d w %d P %lld G<=%lld Z<=%lld total over the target by %lld", ii ? "several triples" : "one triple", r, s, ww, p, target + wide - p - wz, wz, wide); worst = b; } if (open > 200000) return open; continue; }
        ll m = (K.p + K.q) / 2; S.push_back({K.p, m, keep}); S.push_back({m + 1, K.q, keep});
      }
    }
  }
  return open;
}
