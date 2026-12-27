// Large ordinary counts at a fixed pivot (section "A bound from the ordinary interval diagram").
// Returns an upper bound for (nonunit genuine) + (crooked) when at least p ordinary rows span c, or BIG when the
// construction does not apply.  gcap, glow: known upper / lower bounds for the nonunit count.
// site: bound for the crooked rows through any one site.  quart: crooked quartets 0 unrestricted, 1 share a site,
// 2 share a pair.
static const ll BIG = 1000000000;
struct Large {
  int x, y; // arms, x<=y
  int D_;   // largest pitch
  struct Anchor { ll two, three; };
  // one anchor at distance i from the pivot on the arm of length X (other arm Y); w,u belong to X and z,v to Y
  Anchor anchor(int X, int Y, int w, int z, int i, ll t, bool miss2, bool miss3) const {
    int u = X - w, v = Y - z, A = X - i; ll room = t - (ll)w * z;
    int b1 = 0, b2 = 0;
    auto gone = [&](int e) { return (miss2 && e % 4 == 0) || (miss3 && e % 3 == 0); };
    for (int e = 1; e <= u - i; e++) b1 += gone(e);
    for (int e = i + 1; e <= i + v; e++) b2 += gone(e);
    // extra weight on multiples; near pair on one side needs the far site uncovered
    auto extraWeight = [&](int f, int g, int which) {
      ll s = 0; int Rr = Y + i;
      auto left = [&](int a, int b, int k) { for (int m = 1; m * b <= A; m++) if (m * b > A - f) s += k; (void)a; };
      auto right = [&](int a, int b, int k) { for (int m = 1; m * b <= Rr; m++) if (m * a > i && m * b > Rr - g) s += k; };
      auto mixed = [&](int a, int b, int k) { // distances ma to the left, mb to the right
        for (int m = 1; m * a <= A && m * b <= Rr; m++) if (m * b > i && (ll)(A + 1 - m * a) * (Rr + 1 - m * b) <= t) s += k; };
      left(1, 4, 1); right(1, 4, 1); left(1, 6, which ? 2 : 1); right(1, 6, which ? 2 : 1); mixed(1, 2, 1); mixed(2, 1, 1);
      if (which) { mixed(2, 3, 1); mixed(3, 2, 1); mixed(1, 4, 1); mixed(4, 1, 1); left(3, 4, 1); right(3, 4, 1); }
      return s;
    };
    Anchor best{0, 0};
    for (int f = 0; f <= w && (ll)f * (v + 1) <= room; f++) {
      int gm = min<ll>(z, (room - (ll)f * (v + 1)) / (u - i + 1));
      for (int which = 0; which < 2; which++) {
        int c1 = which ? 0 : b1, c2_ = which ? 0 : b2;
        int from = gm <= Y - c1 - c2_ - 1 ? gm : 0; // nondecreasing in g up to there
        for (int g = from; g <= gm; g++) {
          ll val = (ll)f * (A - c1) - c2(f + 1) + (ll)g * (Y - c2_) - c2(g + 1) +
                   min((ll)(A - c1) * (Y - c2_), pos(t - f - g - (ll)f * c2_ - (ll)g * c1));
          val += extraWeight(f, g, which);
          ll &b = which ? best.three : best.two; b = max(b, val);
        }
      }
    }
    return best;
  }
  ll bound(int c, ll p, ll gcap, ll glow, ll site, int quart, int parts) const;
};
// largest nonunit count for the 12 choices of active pitches (2, 3) and residues, given the forbidden rectangles
static vector<ll> nonunitCounts(int X, int Y, int u, int v, int l, int h) {
  int Dp = N / 3; vector<ll> out(12, 0), cnt;
  for (int d = 2; d <= Dp; d++) {
    cnt.assign(d, 0); ll inact = 0;
    for (int e = 0; e < d; e++) {
      ll s = 0, si = 0;
      for (int i = (d - e) % d; i <= X; i += d) { // the other end at distance j = e mod d
        auto upto = [&](int m) { return m < e ? 0 : (m - e) / d + 1; };
        int low = max(0, 3 * d - i); if (i <= l - 1) low = max(low, v + 1); if (i <= u) low = max(low, h);
        s += pos(upto(Y) - upto(low - 1));
        if (d <= 3) { if (i <= u) low = max(low, v + 1); si += pos(upto(Y) - upto(low - 1)); }
      }
      cnt[e] = s; inact = max(inact, si);
    }
    for (int k = 0; k < 12; k++) {
      int a2 = k % 3 - 1, a3 = k / 3 - 1;
      if ((d == 2 && a2 < 0) || (d == 3 && a3 < 0)) { out[k] += inact; continue; }
      ll m = 0;
      for (int e = 0; e < d; e++) if (!(d % 2 == 0 && a2 >= 0 && e % 2 != a2) && !(d % 3 == 0 && a3 >= 0 && e % 3 != a3)) m = max(m, cnt[e]);
      out[k] += m;
    }
  }
  return out;
}
ll Large::bound(int c, ll p, ll gcap, ll glow, ll site, int quart, int parts) const {
  int X = min(c, N - c), Y = N - X; ll D = (ll)(X + 1) * (Y + 1) - p;
  if (D < 0) return -1;
  if (p <= n || X == 0 || D >= (ll)X * Y) return BIG;
  ll answer = -1;
  for (int z = 0; z <= Y; z++) {
    int w = z * X / Y; if ((ll)w * z > D) break;
    if ((ll)(z + 1) * X / Y == 0) continue; // z was not the largest choice
    int u = X - w, v = Y - z;
    vector<vector<ll>> memo((size_t)(X + 1) * (Y + 1)); // the nonunit counts do not depend on the size of the vacant region
    ll span = D - (ll)w * z + 1; int np = min<ll>(parts, span);
    for (int part = 0; part < np; part++) {
      ll t0 = (ll)w * z + span * part / np, t = (ll)w * z + span * (part + 1) / np - 1;
      ll room = D - t0;
      int lm = room / (v + 1), hm = room / (u + 1);
      if (lm >= u || hm >= v) return BIG;
      ll Jt = t - (ll)w * z, L = w + z;
      // anchors for the 12 choices of active pitches and residues: a2 in {-1,0,1}, a3 in {-1,0,1,2}
      struct Pre { vector<ll> l2, l3, r2, r3, lm, rm; };
      vector<Pre> pre(12);
      for (int k = 0; k < 12; k++) {
        int a2 = k % 3 - 1, a3 = k / 3 - 1; Pre &q = pre[k];
        auto fill = [&](int XX, int YY, int ww, int zz, int len, int sign, vector<ll> &s2, vector<ll> &s3, vector<ll> &sm) {
          s2.assign(1, 0); s3 = s2; sm = s2;
          for (int i = 0; i <= len; i++) {
            int rel = ((sign * i) % 6 + 6) % 6; // residue of the anchor relative to the pivot
            Anchor a = anchor(XX, YY, ww, zz, i, t, a2 >= 0 && rel % 2 != a2, a3 >= 0 && rel % 3 != a3);
            s2.push_back(s2.back() + min(site, a.two / 2)); s3.push_back(s3.back() + a.three); sm.push_back(max(sm.back(), a.two / 2));
          }
        };
        fill(X, Y, w, z, lm, -1, q.l2, q.l3, q.lm); fill(Y, X, z, w, hm, 1, q.r2, q.r3, q.rm);
      }
      for (int l = 0; l <= lm; l++) for (int h = 0; h <= hm; h++) {
        ll M = min((ll)(u - l) * (v - h), room - (ll)l * (v + 1) - (ll)h * (u + 1) + (ll)l * h);
        if (M < 0) continue;
        ll a = u - l, b = v - h;
        auto &gen = memo[(size_t)l * (Y + 1) + h];
        if (gen.empty()) gen = nonunitCounts(X, Y, u, v, l, h);
        ll K = M * (w + z); K = min(K, M * Jt / min(a, b));
        { ll A = min(a + w, b + z), B = max(a + w, b + z);
          if (t <= A * (B - A)) K = min(K, M * t / A);
          else { ll q = pos(A * B - t), sq = csqrt(4 * M * M * q); if (sq * sq > 4 * M * M * q) sq--; K = min(K, M * (A + B) - sq); } }
        { ll a_ = a, z_ = z, b_ = b; if (b < a) { a_ = b; z_ = w; b_ = a; }
          K = min(K, M * min(Jt, a_ * z_) / a_ + M * pos(Jt - a_ * z_) / b_ + 1); }
        ll E = z * b + w * a;
        for (int k = 0; k < 12; k++) {
          int a2 = k % 3 - 1, a3 = k / 3 - 1; ll G = gen[k];
          G = min(G, gcap); if (G < glow) continue;
          ll rem = K;
          if (a2 >= 0) rem = min(rem, (3 * K + E + Jt + L) / 4);
          if (a3 >= 0) rem = min(rem, (7 * K + 2 * E + 4 * Jt + 4 * L) / 9);
          if (a2 >= 0 && a3 >= 0) rem = min(rem, (21 * K + 15 * E + 19 * Jt + 22 * L) / 36);
          const Pre &q = pre[k]; // the pivot is counted once, on the left list
          ll two = q.l2[l + 1] + q.r2[h + 1] - q.r2[1], Dsum = q.l3[l + 1] + q.r3[h + 1] - q.r3[1];
          ll at = two;
          if (quart == 2) at = min(at, (Dsum + n - 2) / 3);
          if (quart == 1) at = min(at, (Dsum + (ll)(l + h) * (n - 2) + max(q.lm[l + 1], q.rm[h + 1])) / 3);
          answer = max(answer, G + at + rem);
        }
      }
    }
  }
  return answer;
}
