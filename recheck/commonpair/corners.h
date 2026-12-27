// Joint bound for the labels of several pitches (Lemma "corners"): every label forces a rectangle of vacant
// ordinary intervals and the vacancies are counted once.  The budget is handled exactly by a knapsack over the
// rows of the vacancy diagram, not with fees.
struct Corners {
  int c, K, X, Y, D, S; // X=c+1<=Y=n-c after reflection; sizes t<S
  // most[(d,label)][t][g]: most ordinary intervals compatible with a block forcing width at most g, given t
  struct Lab { int d, x, side; vector<short> most; };
  vector<Lab> labs; ll valid;
  void build(int c_, int K_, int dmin) {
    c = min(c_, N - c_); K = K_; X = c + 1; Y = n - c; D = N / (K - 1); S = max(X, Y); valid = R(X, Y, 4); labs.clear();
    for (int d = dmin; d <= D; d++) for (int side = 0; side < 2; side++) {
      int cc = side ? N - c : c, XX = cc + 1, YY = n - cc;
      for (int x = 0; x <= cc - side; x++) { // the pivot itself only once
        Lab L{d, x, side, {}}; L.most.assign((size_t)S * (Y + 1 + X), -1); int W = Y + 1 + X;
        for (int type = 0; type < 2; type++) {
          if (type && d % 2) continue;
          int e0 = type ? d / 2 : d, terms = type ? 2 * K - 1 : K;
          for (int a = 0; a + (terms - 1) * e0 < n; a++) {
            int b = a + (terms - 1) * e0;
            if ((x - a) % e0 == 0 && x >= a - e0 && x <= b + e0) continue;
            int l1 = -1, l2 = -1, r1 = n, r2 = n;
            for (int y = a; y <= b; y += e0) { if (y < x) { l2 = l1; l1 = y; } else if (r1 == n) r1 = y; else if (r2 == n) r2 = y; }
            int mid = a + (K - 1) * e0; // touching point of a transfer
            int rr = (l1 >= 0 && r1 < n && l1 + r1 == 2 * x) ? r2 : r1;
            int v = -1; if (r1 <= cc) v = r1 + (cc - r1) / e0 * e0;
            vector<int> hist(S + 1, 0);
            for (int i = 0; i < XX; i++) for (int j = 0; j < YY && i + j <= n - 4; j++) {
              int e = n - 1 - j; bool ok;
              if (i <= x) ok = i > l1 ? e < r2 : (i > l2 && e < rr);
              else if (type) ok = i <= mid && mid <= e;
              else if (r2 == n) ok = i <= r1 && r1 <= e;
              else if (r1 > cc) ok = e >= r1;
              else ok = !(i > v && e < v + e0);
              if (ok) hist[max(i, j)]++;
            }
            int g = min(YY, n - r2), tail = 0;
            for (int t = S - 1; t >= 0; t--) { tail += hist[t]; if (hist[t]) { short &m = L.most[(size_t)t * W + g]; m = max<int>(m, tail); } }
          }
        }
        for (int t = 0; t < S; t++) for (int g = 1; g < W; g++) L.most[(size_t)t * W + g] = max(L.most[(size_t)t * W + g], L.most[(size_t)t * W + g - 1]);
        labs.push_back(L);
      }
    }
  }
  ll bound(ll p) const { // at least p ordinary intervals of length >= 4 through c
    ll A = valid - p, best = 0; int W = Y + 1 + X;
    if (A < 0) return 0;
    vector<vector<int>> profit(X, vector<int>(Y, 0));
    auto cells = [&](int i, int w) { return (int)max(0, min(w, n - 4 - i + 1)); }; // valid cells j<w of row i
    for (int t = 0; t < Y; t++) {
      ll sq = 0; for (int i = 0; i < min(t, X); i++) sq += cells(i, t);
      if (sq > A) break;
      for (auto &r : profit) fill(r.begin(), r.end(), 0);
      ll freeUnits = 0;
      for (auto &L : labs) {
        const short *m = &L.most[(size_t)t * W]; if (m[W - 1] < p) continue;
        int g = 0; while (m[g] < p) g++;
        if (g == 0) { freeUnits++; continue; }
        if (L.side == 0) profit[L.x][g - 1]++; else profit[g - 1][L.x]++;
      }
      // cur[w][q]: largest profit of the rows so far, last width w, cost q
      vector<vector<int>> cur(Y + 2, vector<int>(A + 1, -1)); // cur is stored as maximum over widths >= w
      for (int w = 0; w <= Y; w++) cur[w][0] = 0;
      for (int i = 0; i < X; i++) {
        vector<vector<int>> nx(Y + 2, vector<int>(A + 1, -1)); int gain = 0;
        for (int w = 0; w <= Y; w++) {
          if (w) gain += profit[i][w - 1];
          if ((i < t && w < t) || (i >= t && w > t) || (i == X - 1 && w > t)) continue;
          int co = cells(i, w);
          for (ll q = co; q <= A; q++) if (cur[w][q - co] >= 0) nx[w][q] = cur[w][q - co] + gain;
        }
        for (int w = Y - 1; w >= 0; w--) for (ll q = 0; q <= A; q++) nx[w][q] = max(nx[w][q], nx[w + 1][q]);
        cur.swap(nx);
      }
      int mx = -1; for (ll q = 0; q <= A; q++) mx = max(mx, cur[0][q]);
      if (mx >= 0) best = max(best, freeUnits + mx);
    }
    return best;
  }
};
