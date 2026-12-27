// Upper bound for the number of crooked rows one deletion from a progression, of size >= k0 >= 5,
// in a family with at least p ordinary rows of length >= m, all containing c (cut, exterior and packing bounds).
static inline ll csq(ll p) {
  ll r = (ll)sqrtl((long double)4 * p);
  while (r * r < 4 * p) r++;
  while (r > 0 && (r - 1) * (r - 1) >= 4 * p) r--;
  return r;
} // ceil(2 sqrt p)
static ll Atri(ll a, ll b, ll u) {
  if (a <= 0 || b <= 0 || u < 0) return 0; // i<a, j<b, i+j<=u
  return tri(u + 1) - tri(u + 1 - a) - tri(u + 1 - b) + tri(u + 1 - a - b);
}
static ll exterior(int n, int c, int m, int K, int d, ll p, int t) {
  ll X = c + 1, Y = n - c;
  ll a = min<ll>(X, 1 + (ll)(K - t) * d), b = min<ll>(Y, 1 + (ll)(K - t) * d), Q = n - max(m, t * d);
  ll u = p - Atri(X, Y, n - m) + Atri(a, b, Q);
  if (u <= 0) return n;
  ll best = 0;
  ll j = 0; // for each i the largest feasible j; decreasing in i
  for (j = b - 1; j >= 0 && Atri(a, b - j, Q - j) < u; j--);
  if (j < 0) return n;
  best = j;
  for (ll i = 1; i < a && j >= 0; i++) {
    while (j >= 0 && Atri(a - i, b - j, Q - i - j) < u) j--;
    if (j >= 0) best = max(best, i + j);
  }
  return best;
}
struct PitchData { ll ind = 0, C = 0, r = 0, q = 0, u0 = 0, U = 0, free = 0; };
static ll labelBound(int n, int c, int m, int k0, ll p, int s, vector<ll> *alpha = nullptr, int cut = 6) {
  int K = k0 - 1;
  int D = (n - 1) / (K - 1);
  ll tot = D / 2;
  static PitchData pd[400];
  // c < 0: no pivot is given; ordinary rows are counted on the whole board and the exterior bound is the largest over pivots
  ll X = c + 1, Y = n - c;
  auto rows = [&](int k) { if (c >= 0) return R(X, Y, k); ll t = 0; for (ll j = k; j <= n; j++) t += min<ll>(j, n + 1 - j); return t; };
  auto ext = [&](int d, int t) { if (c >= 0) return exterior(n, c, m, K, d, p, t); ll b = 0; for (int z = 0; 2 * z <= n - 1 && b < n; z++) if (R(z + 1, n - z, m) >= p) b = max(b, exterior(n, z, m, K, d, p, t)); return b; };
  ll all = rows(m);
  ll W = p > 0 ? n + 1 - csq(p) : n;
  for (int d = 1; d <= D; d++) {
    int L = max(m, 2 * d);
    ll q = p - all + rows(L);
    ll h = n;
    for (ll j = 1; j <= n; j++)
      if (q > d * j + (n + 1 - j) * (n + 1 - j) / 4) {
        h = j;
        break;
      }
    ll e2 = ext(d, 2), e3 = ext(d, 3);
    ll al = min({h, e2 + (d % 2 ? 0 : 2 * ((n - 1) / d)), e3});
    tot += al;
    if (alpha) alpha->push_back(al); // labels at pitch d
    // owners per label
    ll T = (n + d - 1) / d;
    ll sr = 0, sh = 0;
    bool eps = false;
    for (int e = 0; e < d; e++) {
      ll Ti = (n - 1 - e) / d + 1;
      ll ro = (Ti - 1) / (K - 1);
      sr += ro;
      sh += ro / 2;
      if (d % 2 == 0 && Ti >= K && Ti % (K - 1) == 0) eps = true;
    }
    ll Cs = sr + eps;
    if (Cs == 0) { pd[d] = PitchData{}; continue; }
    ll C = min({Cs, 2LL * s, s + (ll)eps + sh});
    ll z = min(C * h, 2 * h + Cs);
    ll ex = z - max({0LL, (z - Cs + 1 >= 0 ? (z - Cs + 1) / 2 : 0), (z + C - 1) / C});
    ll ro = (T - 1) / (K - 1), pi = T / (K - 1);
    ll rstar = 0;
    for (ll u = 1; u <= pi; u++)
      if (u * (K - 1) < T && ((u - 2) * (K - 1)) * d <= W) rstar = u;
    ll b0 = ro <= 1 ? 0 : min({h, T, 1 + 2 * (min(h - 1, 2LL) + max(0LL, h - 3) / d), 2 * max(0LL, T - K - 1)});
    ll g0 = min(3LL, max(0LL, (T - 3) / (K - 1) - 1));
    ll eta = (T >= 2 * K + 3) + (T >= 2 * (2 * K - 1) + 3);
    ll over = max(0LL, ro - 3);
    if (d == 1) over = min(over, 2 * max(0LL, rstar - 3));
    ll I0 = min(b0 + (b0 > 0 ? ro : 0), 4 * g0 + over + eta);
    ll v = 1 + (ro >= 2);
    ll e2nd =
        d == 1 ? I0 : max({pi + I0, pi + min(b0, 2LL) + C - 1, 2 * pi + 4, 3 * pi + 2 * v, min(9LL, 3 * pi + 3 * v)});
    // --- data for the joint estimate
    PitchData &P = pd[d];
    P.ind = max(0LL, min(ex, e2nd)); P.C = C;
    int ev = d % 2 == 0;
    auto most = [&](int j) { ll r = 0; for (ll u = 1; u <= pi; u++) if (u * (K - 1) - j < T && ((u - 2) * (K - 1) - j) * d <= W) r = u; return r; };
    P.r = most(0); P.q = most(ev);
    P.u0 = ev * ((T >= 2 * K - 2) + (T >= 2 * K - 1));
    P.U = max({P.u0, 2LL * (ro >= 2), 3LL * (ev && T >= 4 * K - 3)});
    ll E = max(P.U, P.q - 1), g1 = min(g0, 1 + W / ((K - 2) * d));
    ll eta1 = 0; for (ll t : {(ll)K, 2LL * K - 1}) eta1 += T >= 2 * t + 3 && W >= (2 * t - 4) * d + 2;
    ll I1 = 2 * g1 * (1 + (P.r >= 3 || T >= 4 * K - 4)) + min(max(0LL, ro - 3), 2 * max(0LL, P.r - 3)) + eta1;
    if (d == 1) P.free = I1;
    else {
      P.free = max({E + I1, E + 2 * (T >= 2 * K + 1) + min(C, P.q + P.r * (T >= K + 2)) - 1,
                    2 * E + min(ro, 2 * min({P.r, 2LL, max(0LL, T - K - 1)}))});
      if (d >= 3) P.free = max({P.free, 3 * E, 2 * E + v, 2 * E + min(2LL, P.q), min(3 * E + 2 * v, 3 + P.q + E), min(3 * E + 3 * v, 6LL)});
    }
  }
  // Joint excess: a label seen on many sources at a marked divisor is common to all rows at its multiples.
  ll joint = 0; int bmax = min(cut, D / 2), bits = max(0, bmax - 1);
  for (int M = 0; M < (1 << bits); M++) {
    static char mark[400]; ll sum = 0;
    for (int d = 1; d <= D; d++) { mark[d] = 0; for (int j = 2; j <= bmax; j++) if ((M >> (j - 2) & 1) && d % j == 0) mark[d] = 1; }
    static ll Cd[400];
    for (int d = 1; d <= D; d++) {
      ll t = d; for (int j = 2; j <= bmax; j++) if (d % j == 0 && !mark[j]) t = min<ll>(t, 1 + d / j);
      Cd[d] = min(pd[d].C, pd[d].q + (t - 1) * pd[d].r);
      if (!mark[d]) sum += min(pd[d].ind, max(pd[d].U + max(0LL, Cd[d] - 1), pd[d].free));
    }
    for (int d = 1; d <= D; d++) if (mark[d] && (d % 2 || !mark[d / 2])) { // chain d, 2d, 4d, ...
      vector<ll> best(1, 0); bool firstPitch = true; // best[z]: largest total so far with multiplicity z at the last pitch
      for (int e = d; e <= D; e *= 2) {
        vector<ll> nx(Cd[e] + 1, -1);
        for (ll z = 0; z <= Cd[e]; z++) for (size_t y = 0; y < best.size(); y++)
          if (best[y] >= 0 && (firstPitch || z + (ll)y <= 2 * s)) nx[z] = max(nx[z], best[y] + min(pd[e].ind, pd[e].u0 + max(0LL, z - 1)));
        best.swap(nx); firstPitch = false;
      }
      sum += *max_element(best.begin(), best.end());
    }
    joint = max(joint, sum);
  }
  return tot + joint;
}
