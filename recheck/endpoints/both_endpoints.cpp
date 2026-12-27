// Independent recomputation of the case "both endpoints common" (article, section 14.5),
// orders 28..299. Usage: both_endpoints FIRST LAST [LOWER [grouped]]
// LOWER (default 0) lowers the target by that amount, to see that the test can fail.
//
// Board of n sites, pair {x,Y} with gap g, x sites on the left, y = N-x-g on the right,
// pivot x+w. a<=b are the smallest sizes of the rows through only x and only Y (up to reflection).
// Below order 80 every a<=b is treated separately. From 80 on, a>=9 uses the closed inequality.
// "grouped" merges all a>=9 below order 80 into one class, as the article does. It serves only to
// compare the numbers of surviving placements with the original log.
#include "common.hpp"

struct Weight { int u, v, j; };
static const vector<Weight> TABLE[10] = {
    {}, {}, {}, {},
    {{1,4,1},{1,6,1},{-1,2,1}},
    {{-2,3,1},{-1,4,1},{1,4,1},{1,6,2},{3,4,1}},
    {{-2,3,1},{-1,4,1},{1,6,2}},
    {{-1,4,1},{-2,5,1},{1,6,2},{1,8,1},{1,10,1},{1,12,1}},
    {{-1,4,2},{-2,5,1},{-2,3,1},{1,6,3},{1,8,2},{1,9,1},{1,10,2},{1,12,2}},
    {{-3,4,2},{-2,7,2},{1,6,4},{1,8,2},{1,9,1},{1,10,3},{1,12,3},{1,14,1},{1,18,1}}};
static const int RATE[10] = {0, 0, 0, 0, 2, 3, 3, 4, 5, 6};

static int n, N; static ll B, Z;
static ll EX[10];                       // extra allowance E_k
static vector<ll> root4;                // ceil(sqrt(4q))
static ll cs(ll J, ll p) { ll q = p - J + 1; return q <= 0 ? 0 : max(0LL, root4[q] - 2); }
static ll V(ll k) { return (k - 1) * (n - 3) - C2(k - 1); }
static ll betaAt(ll l) { ll r = N - l; return l / 4 + r / 4 + 2 * (min(l, r) / 2); }
static ll lam(ll w) { return pos(7 - 2 * w) * n / 2; }

// Largest number of crooked rows through one endpoint only, given f ordinary rows of that type
// and t ordinary common rows, over all shapes [-i,j] of the union of those rows.
// arm: sites on the far side of this endpoint; the other endpoint is at g, the pivot at w.
// Values above cap are not distinguished.
static ll byShape(int arm, int w, int g, int k, ll f, ll t, ll cap) {
    const int r = min(k, 9), rate = RATE[r], right = N - arm; const bool c = t > 0;
    if (f + t == 0) return cap;
    auto apIn = [&](int i, int j) {     // pairs forming an AP triple with 0 inside [-i,j], other endpoint excluded
        ll v = i / 2 + j / 2 + min(i, j);
        if (g <= j) v -= (g % 2 == 0) + (2 * g <= j) + (g <= i);
        return v;
    };
    const ll apAll = apIn(arm, right);
    ll allowance = 0;
    for (auto& e : TABLE[r]) allowance += (ll)e.j * (arm / e.v + right / e.v);
    ll res = -1;
    for (int i = 0; i <= arm; i++) for (int j = c ? max(g, w) : w; j <= (c ? right : min(right, g - 1)); j++) {
        const ll wide = max(0, min(g, j + 1) - w), far = max(0, j - g + 1);
        if (f > Rect(i + 1, wide, k - w)) continue;
        if (t > Rect(i + 1, far, 3 - g)) continue;
        const ll ax = Rect(i + 1, wide, 3 - w) - f, ac = Rect(i + 1, far, 3 - g) - t;
        const ll open = min((ll)i * max(0, min(j, g - 1) - w), ax) + min((ll)i * max(0, j - g), ac);
        const ll avail = Z - (C2(i + j - c) - open) - (apAll - apIn(i, j));
        if ((avail + allowance) / rate <= res) continue;
        ll extra = 0;
        for (auto& e : TABLE[r]) for (int s = -1; s <= 1; s += 2) for (int d = 1; ; d++) {
            const int p = s * d * e.u, q = s * d * e.v;
            if (d * e.v > max(arm, right)) break;
            if (p == g || q == g || min(p, q) < -arm || max(p, q) > right) continue;
            const int lo = min(p, q), hi = max(p, q);
            if (lo >= -i && hi <= j) {
                if (!(lo < 0 && hi >= w)) continue;
                if ((ll)(1 + i + lo) * max(0, min(g, j + 1) - hi) > ax) continue;
                if ((ll)(1 + i + lo) * max(0, j + 1 - max(g, hi)) > ac) continue;
            }
            extra += e.j;
        }
        res = max(res, (avail + extra) / rate);
        if (res >= cap) return cap;
    }
    return min(res, cap);               // -1: these numbers of rows do not fit at all
}

int main(int argc, char** argv) {
    if (argc < 3) { puts("FAIL usage: both_endpoints FIRST LAST [LOWER [grouped]]"); return 2; }
    const int lo = atoi(argv[1]), hi = atoi(argv[2]), lower = argc > 3 ? atoi(argv[3]) : 0;
    const bool grouped = argc > 4 && !strcmp(argv[4], "grouped");
    if (lo < 28 || hi > 299 || lo > hi) { puts("FAIL orders 28..299 only"); return 2; }
    for (int p = 0; p < 13; p++) for (int d = 0; d < 13; d++) for (int k = -4; k < 30; k++)
        if (Rect(p, d, k) != RectSlow(p, d, k)) { puts("FAIL rectangle formula"); return 1; }
    root4.assign(100000, 0);
    for (ll q = 1, r = 0; q < (ll)root4.size(); q++) { while (r * r < 4 * q) r++; root4[q] = r; }
    ll total[8] = {0}, open = 0;
    for (n = lo; n <= hi; n++) {
        N = n - 1; B = target(n) - lower; Z = C2(n - 2);
        for (int k = 4; k < 10; k++) { EX[k] = 0; for (auto& e : TABLE[k]) EX[k] += (ll)e.j * (N / e.v); }
        EX[4] = 3 * N / 4;
        const int dm = N / 2;
        // Counts per pitch before the pair is placed: short rows contain a fixed segment of k+1 terms.
        vector<vector<ll>> G0(N + 1, vector<ll>(N + 1, 0)), H1 = G0;      // [b][w]
        for (int d = 1; d <= dm; d++) {
            const int L = 1 + N / d;
            vector<ll> S(N + 2, 0); for (int k = 0; k <= N + 1; k++) S[k] = Slots(L, k);
            for (int w = 0; w <= N; w++) {
                const ll k = cdiv(w, d); ll sum = 0;
                for (int b = 4; b <= N; b++) {
                    const int l = b - 1; if (l <= L) sum += min(pos(l - k), (ll)L + 1 - l);
                    (d == 1 ? H1 : G0)[b][w] += S[b] + sum;
                }
            }
        }
        ll c[8] = {0}, left = 0;    // survivors after each successive test
        if (n >= 80) {                                            // both minima at least nine
            ll s = 0; for (int d = 1; d <= N; d++) s += Slots(1 + N / d, 9);
            const ll v = N + 84 + s + (2 * Z + 5 * N + 7 * n - 2 * Slots(n, 9)) / 6;
            if (v > B) { left++; printf("  open: n=%d minima at least nine, value=%lld\n", n, v); }
        }
        for (int b = 4; b <= N; b++) for (int a = 4; a <= (n >= 80 ? min(b, 8) : grouped ? min(b, 9) : b); a++) {
            const int ra = min(a, 9), rb = min(b, 9); const ll da = RATE[ra], db = RATE[rb];
            const int a1 = grouped && a == 9 ? b : a;          // size used for the witness missing Y
            const ll Va = V(a1), Vb = V(b);
            for (int w = 0; w <= N; w++) {
                const ll Ax = Z + EX[ra] + lam(w);
                // total bound from all ordinary rows T, allowance O for those through Y only, nonunit rows G
                auto coarse = [&](ll T, ll O, ll G) {
                    ll m = min(T + Vb, T + (Ax - 2 * pos(T - O)) / da);
                    return N + G + Va + min(m, (2 * (Z + EX[4] + O) + 9 * n) / 4);
                };
                c[0]++;
                if (coarse(H1[b][w], Rect(w, n - w, b), G0[b][w]) <= B) continue;
                c[1]++;
                for (int x = 0; x <= N - w; x++) {
                    const ll O2 = Rect(w, n - x - w, b);
                    if (coarse(O2 + Rect(x + 1, n - x - w, 3 - w), O2, G0[b][w]) <= B) continue;
                    c[2]++;
                    for (int g = max(1, w); g <= N - x; g++) {
                        const int y = N - x - g, z = g - w;
                        const ll P = Rect(1 + x, z, a - w), Q = Rect(1 + y, w, b - z), J = Rect(1 + x, 1 + y, 3 - g);
                        if (coarse(P + Q + J, Q, G0[b][w]) <= B) continue;
                        c[3]++;
                        ll G = 0;
                        for (int d = 2; d <= dm; d++) {
                            const int xd = x / d, yd = y / d, u = (w + d - 1) / d, v = (z + d - 1) / d;
                            if (g % d == 0) {
                                const int q = g / d;
                                G += Rect(1 + xd, q - u, a - u) + Rect(1 + yd, q - v, b - v) + Rect(1 + xd, 1 + yd, 3 - q);
                            } else
                                G += max(Rect(1 + xd, 1 + (N - x) / d - u, a - u), Rect(1 + yd, 1 + (N - y) / d - v, b - v));
                        }
                        if (coarse(P + Q + J, Q, G) <= B) continue;
                        c[4]++;
                        const ll Ay = Z + EX[rb] + lam(z);
                        {   // the two rate bounds together, over the common denominator da*db
                            const ll num = (Ax - 2 * P) * db + (Ay - 2 * Q) * da + pos(da * db - 2 * db - 2 * da) * J;
                            if (num < (B + 1 - N - G - P - Q) * da * db) continue;
                        }
                        // savings of the common rows
                        int inc = 0;
                        for (int p = 1; p <= g; p++) if (g % p == 0) for (int q = p + 1; q <= g; q++) if (g % q == 0 && q % p) inc++;
                        const ll gamma = pos(g - 1 - 2 * inc);
                        ll sw = 0;
                        for (int d = 2; d <= 3; d++) if (g % d == 0 && 2 * d <= g && g <= 78) sw = max<ll>(sw, x / d + y / d);
                        const ll constX = min(Vb, (Z + EX[ra]) / da), constY = min(Va, (Z + EX[rb]) / db);
                        const ll encX = (Z + betaAt(x) + 2 * Q - Rect(w - 1, y, b - z)) / 2;       // C_x + h
                        const ll encY = (Z + betaAt(y) + 2 * P - Rect(z - 1, x, a - w)) / 2;       // C_Y + f
                        if (N + G + max(0LL, J - gamma - cs(1, J)) + min(constX + Q, encX) + min(constY + P, encY) <= B) continue;
                        c[5]++;
                        auto capX = [&](ll f, ll t) { return max(-1LL, min(min(Vb - cs(b - 1, f), constX), (Ax - 2 * (f + t)) / da)); };
                        auto capY = [&](ll h, ll t) { return max(-1LL, min(min(Va - cs(a1 - 1, h), constY), (Ay - 2 * (h + t)) / db)); };
                        for (ll t = 0; t <= J; t++) {
                            ll save = 0;
                            if (t) {
                                ll e = INT64_MAX;
                                for (ll i = 0; i <= x; i++) { ll j = (t + i) / (i + 1) - 1; if (j <= y) e = min(e, i + j); }
                                save = gamma + e;
                            }
                            const ll need = B + 1 - N - G - t + max(save, sw);
                            // f + capX(f) and h + capY(h) are nondecreasing
                            const ll topX = P + capX(P, t), topY = Q + capY(Q, t);
                            if (topX + topY < need || encX + encY < need) continue;
                            if (encX + P + capY(0, t) < need || encY + Q + capX(0, t) < need) continue;
                            ll f0 = 0, h0 = 0;
                            while (f0 <= P && f0 + capX(f0, t) + topY < need) f0++;
                            while (h0 <= Q && h0 + capY(h0, t) + topX < need) h0++;
                            // use both lower bounds in the caps: C_x <= capX(f0), C_Y <= capY(h0)
                            for (bool go = true; go;) {
                                go = false;
                                if (f0 > P || h0 > Q) break;
                                const ll f1 = need - topY - capX(f0, t), h1 = need - topX - capY(h0, t);
                                if (f1 > f0) f0 = f1, go = true;
                                if (h1 > h0) h0 = h1, go = true;
                            }
                            if (f0 > P || h0 > Q) continue;
                            c[6]++;
                            vector<ll> cx(P + 1, -1), cy(Q + 1, -1); ll mxX = -1, mxY = -1;
                            for (ll f = f0; f <= P; f++) {
                                const ll cp = capX(f, t), v = byShape(x, w, g, a, f, t, cp);
                                if (v < 0 || f + v + topY < need) continue;
                                cx[f] = v; mxX = max(mxX, f + v);
                            }
                            if (mxX < 0) continue;
                            for (ll h = h0; h <= Q; h++) {
                                const ll cp = capY(h, t), v = byShape(y, z, g, b, h, t, cp);
                                if (v < 0 || h + v + mxX < need) continue;
                                cy[h] = v; mxY = max(mxY, h + v);
                            }
                            if (mxY < 0) continue;
                            ll worst = -1, wf = 0, wh = 0;
                            for (ll f = f0; f <= P; f++) if (cx[f] >= 0) for (ll h = h0; h <= Q; h++) if (cy[h] >= 0) {
                                const ll v = f + h + min(cx[f], encX - h) + min(cy[h], encY - f);
                                if (v >= need && v - need > worst) worst = v - need, wf = f, wh = h;
                            }
                            if (worst >= 0) {
                                left++;
                                if (left <= 5) printf("  open: n=%d a=%d b=%d w=%d x=%d g=%d t=%lld f=%lld h=%lld excess=%lld\n", n, a, b, w, x, g, t, wf, wh, worst + 1);
                            }
                        }
                    }
                }
            }
        }
        printf("n=%d target=%lld survivors=[%lld, %lld, %lld, %lld, %lld, %lld] tuples=%lld open=%lld\n", n, B, c[0], c[1], c[2], c[3], c[4], c[5], c[6], left);
        fflush(stdout);
        for (int i = 0; i < 7; i++) total[i] += c[i];
        open += left;
    }
    printf("total survivors=[%lld, %lld, %lld, %lld, %lld, %lld] tuples=%lld open=%lld\n", total[0], total[1], total[2], total[3], total[4], total[5], total[6], open);
    printf("%s both endpoints common, orders %d-%d, target lowered by %d\n", open ? "FAIL" : "PASS", lo, hi, lower);
    return open ? 1 : 0;
}
