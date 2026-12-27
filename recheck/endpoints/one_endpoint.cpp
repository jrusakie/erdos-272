// Independent recomputation of the case "one common endpoint" (article, section 14.6),
// orders 28..51. Usage: one_endpoint FIRST LAST [LOWER]
// LOWER (default 0) lowers the target by that amount, to see that the test can fail.
#include "common.hpp"

static int starMin(int n) {                      // table of the lemma on long omitters
    if (n <= 31) return (2 * n + 2) / 3;
    const int t[][2] = {{32,21},{33,20},{38,21},{40,22},{41,23},{44,22},{47,23},{48,21},{50,24},{51,21}};
    for (auto& e : t) if (n <= e[0]) return e[1];
    exit(2);
}
static const int M = 52;
static int best[M][M][M][M + 2];                 // max of R(u+1,v+1;r) over u<=U, v<=V, u+v=W
static void fillBest() {
    memset(best, -1, sizeof best);
    for (int W = 0; W < M; W++) for (int U = 0; U < M; U++) for (int V = 0; V < M; V++) for (int r = 0; r < M + 2; r++) {
        int b = -1;
        if (U + V >= W) {
            if (U && best[U - 1][V][W][r] > b) b = best[U - 1][V][W][r];
            if (V && best[U][V - 1][W][r] > b) b = best[U][V - 1][W][r];
            if (U + V == W) b = max(b, (int)Rect(U + 1, V + 1, r));
        }
        best[U][V][W][r] = b;
    }
}
static int bestAt(int U, int V, int W, int r) { return best[U][V][W][max(r, 0)]; }

static vector<int> memo; static vector<int> stamp; static int now = 0;

int main(int argc, char** argv) {
    if (argc < 3) { puts("FAIL usage: one_endpoint FIRST LAST [LOWER]"); return 2; }
    int lo = atoi(argv[1]), hi = atoi(argv[2]), lower = argc > 3 ? atoi(argv[3]) : 0;
    if (lo < 28 || hi > 51 || lo > hi) { puts("FAIL orders 28..51 only"); return 2; }
    for (int a = 0; a < 14; a++) for (int d = 0; d < 14; d++) for (int k = -4; k < 34; k++)
        if (Rect(a, d, k) != RectSlow(a, d, k)) { puts("FAIL rectangle formula"); return 1; }
    fillBest();
    ll allTuples = 0, allReach = 0, allEval = 0, allLeft = 0, allRefined = 0, allStates = 0, allLengths = 0, allSeveral = 0;
    for (int n = lo; n <= hi; n++) {
        const int N = n - 1; const ll B = target(n) - lower, P0 = C2(N);
        const int smax = starMin(n) - 1;
        vector<ll> R1(N + 1, 0); for (int g = 1; g <= N; g++) R1[g] = supportR(g, N);
        vector<ll> b0(smax + 1, 0);
        for (int s = 4; s <= smax; s++) {
            ll v = INT64_MAX; for (int g = 1; g <= N; g++) v = min(v, reserveSaving(g, N, s - 3));
            b0[s] = max(0LL, v);
        }
        auto V0 = [&](ll j) { return P0 - C2(N - j); };
        ll tuples = 0, reach = 0, evals = 0, left = 0, refined = 0, states = 0, lengths = 0, leftSeveral = 0;
        memo.assign((size_t)(N + 1) * (N + 1) * 700, 0); stamp.assign(memo.size(), 0); now = 0;
        for (int L = 0; L < N; L++) {
            const int R = N - L;
            auto AP = [&](ll i, ll j) { return i / 2 + j / 2 + min(i, j); };
            // P(i,j): coprime pairs of nonzero sites of [-i,j] that form no AP triple with zero
            vector<vector<ll>> Pc(L + 1, vector<ll>(R + 1, 0));
            for (int i = 0; i <= L; i++) for (int j = 0; j <= R; j++) {
                ll c = 0;
                if (i == 0 && j == 0) { Pc[i][j] = 0; continue; }
                // add the last site of the longer description
                if (j > 0) { int z = j; c = Pc[i][j - 1];
                    for (int x = -i; x < z; x++) if (x && std::gcd(abs(x), z) == 1 && x != -z && 2 * x != z) c++;
                } else { int z = i; c = Pc[i - 1][0];
                    for (int x = 1; x < z; x++) if (std::gcd(x, z) == 1 && 2 * x != z) c++;
                }
                Pc[i][j] = c;
            }
            const ll beta = L / 4 + R / 4 + 2 * (min(L, R) / 2);
            const int dm = N / 2;
            vector<vector<vector<ll>>> hd(dm + 1), jd(dm + 1);
            for (int w = 0; w <= R; w++) {
                auto Fd = [&](int d, ll i, ll j, ll m) { ll h = cdiv(w, d); return Rect(i + 1, j + 1 - h, m - h); };
                vector<ll> full(dm + 1, 0);
                for (int d = 2; d <= dm; d++) {
                    int La = L / d, Ra = R / d, h = (int)cdiv(w, d);
                    full[d] = Fd(d, La, Ra, 3);
                    hd[d].assign(La + 1, vector<ll>(Ra + 1, 0)); jd[d] = hd[d];
                    for (int a = 0; a <= La; a++) for (int b = 0; b <= Ra; b++) {
                        ll x = 0, y = 0;
                        for (int i = 0; i <= La; i++) for (int j = h; j <= Ra; j++) {
                            ll Q = Pc[i][j] - Pc[min(i, a)][min(j, b)], f3 = Fd(d, i, j, 3), f4 = Fd(d, i, j, 4);
                            x = max(x, f3 - Q); y = max(y, f3 + f4 - Q);
                        }
                        hd[d][a][b] = x; jd[d][a][b] = y;
                    }
                }
                struct Box { int a, b; ll D0, F, F4, hs, js, hodd; };
                vector<Box> box;
                for (int a = 0; a <= L; a++) for (int b = 0; b <= R; b++) {
                    if (!(a == 0 && b == 0) && (b < w || a + b < 2)) continue;
                    Box q; q.a = a; q.b = b;
                    q.D0 = P0 - AP(L, R) - C2(a + b) + AP(a, b);
                    bool e = a == 0 && b == 0;
                    q.F = e ? 0 : Fd(1, a, b, 3); q.F4 = e ? 0 : Fd(1, a, b, 4);
                    q.hs = q.js = q.hodd = 0;
                    for (int d = 2; d <= dm; d++) { q.hs += hd[d][a / d][b / d]; q.js += jd[d][a / d][b / d]; if (d & 1) q.hodd += hd[d][a / d][b / d]; }
                    box.push_back(q);
                }
                vector<ll> H(box.size()), J(box.size());
                for (int s = 4; s <= smax; s++) {
                  now++;
                  for (int g = max(1, w); g <= R; g++) {
                    tuples++;
                    // omitting slots at the leaf
                    ll O1 = 0, G = 0, Oeven = 0; vector<std::pair<int, ll>> od;
                    for (int d = 1; d <= max(dm, 1); d++) {
                        ll x = R - g, ww = g - w, u = cdiv(ww, d);
                        ll bd = g % d == 0 ? g / d - 1 : (N - x) / d;
                        ll o = Rect(1 + x / d, pos(1 + bd - u), s - u);
                        if (d == 1) { O1 = o; continue; }
                        G += g % d == 0 ? full[d] + o : max(full[d], o);
                        if (o) od.push_back({d, o});
                        if (d % 2 == 0) Oeven += o;
                    }
                    const ll D = N - 2 - b0[s], Vs = V0(s);
                    ll tb = Vs; if (w > 0) tb = min(tb, P0 - C2(L + w - 1));
                    ll mx = INT64_MIN;
                    for (size_t q = 0; q < box.size(); q++) {
                        const Box& z = box[q]; ll h = z.D0 + z.F + z.hs, j = z.D0 + beta + z.F + z.F4 + z.js;
                        for (auto& e : od) {
                            int d = e.first; ll o = e.second, x = hd[d][z.a / d][z.b / d], y = jd[d][z.a / d][z.b / d];
                            if (g % d == 0) h += o, j += 2 * o; else h += pos(o - x), j += pos(2 * o - y);
                        }
                        H[q] = min(h, z.F + G + Vs); J[q] = j;
                        mx = max(mx, min(H[q], (j + tb) / 2));
                    }
                    ll sumR1 = 0; for (int x = -L; x <= R; x++) if (x && x != g) sumR1 += R1[abs(x - g)];
                    bool reached = false;
                    // Several pairs are settled in the text when no nonunit genuine omitter exists.
                    for (int several = 0; several <= (w < g && !od.empty()); several++) {
                        ll yhi = several ? 0 : 2 * D - 1;
                        for (ll y = 0; y <= yhi; y++) {
                            const ll P = several ? N : 1 + y;
                            ll cap = O1;
                            if (!several) { ll e = b0[s] + 2, f = b0[s] + 2 + 2 * D - 1 - y; cap = min(cap, e * e / 4 + f * f / 4); }
                            ll t = tb;
                            if (!several && y >= D + 2) {
                                ll ds = min<ll>(max<ll>(R, (n + 1) / 2) - 1, pos(N - 2 + D - y));
                                t = min(t, N - 1 + min((s - 1) * ds, (N - 1) * ds / 2));
                            }
                            // cheapest screen over all unions
                            ll most = max(0LL, several && cap > 0 ? cap - csave(1, cap) : cap);
                            if (P + mx + most <= B) continue;
                            vector<int> maxo;      // per k, the largest feasible number of ordinary omitters
                            for (size_t q = 0; q < box.size(); q++) {
                                const Box& z = box[q];
                                const ll M0 = min(H[q], (J[q] + t) / 2);
                                // no ordinary omitter
                                if (P + M0 > B) {
                                    bool ok = false;
                                    if (P <= N && 3 * (s - 1) > N && g % 2 && lower <= 1) {
                                        refined++;
                                        ll h = z.D0 + z.F + z.hodd + Oeven;
                                        ok = P + min(M0, h) <= B;
                                    }
                                    if (!ok) { left++; leftSeveral += several; if (left <= 5) printf("  open o=0: n=%d L=%d w=%d g=%d s=%d a=%d b=%d y=%lld several=%d value=%lld\n", n, L, w, g, s, z.a, z.b, y, several, P + M0); }
                                }
                                if (cap < 1) continue;
                                ll m = 1;
                                if (several) { while (m <= cap && P + M0 + m - csave(1, m) < B + 1) m++; }
                                else m = max(1LL, B + 1 - P - M0);
                                if (m > cap) continue;
                                reached = true; states++;
                                const ll Peff = P - (several ? csave(1, m) : 0);
                                if (maxo.empty()) {
                                    maxo.assign(R + 1, -1);
                                    for (int k = g - w + 1; k <= R; k++) for (int l = several ? R : max(k, s); l <= R; l++) {
                                        if (l < max(k, s)) continue;
                                        int W = l - k, U = w - 1, V = R - g;
                                        if (w < 1) continue;
                                        if (several) W = min(W, U + V);
                                        if (W > U + V) continue;
                                        ll c = bestAt(U, V, W, s - k + 1);
                                        if (!several) {
                                            c = min(c, C2(N - 1) - C2(l - 1) + bestAt(U, V, W, 3 - k + 1) - y);
                                            ll rhs = (N - l) * D + (ll)(l - 1) * (N - l) + (ll)(l - k) * (l - k) / 2 + sumR1;
                                            if ((s - 1) * y > rhs) c = -1;
                                        }
                                        maxo[k] = max<ll>(maxo[k], c);
                                    }
                                }
                                for (int k = g - w + 1; k <= R; k++) if (maxo[k] >= m) {
                                  lengths++;
                                  for (int c = 1; c <= w; c++) {
                                    int e = c + k - 1; if (e < g || e > R) continue;
                                    const ll Mce = Rect(c, R - e + 1, s - k + 1);
                                    if (Mce < m) continue;
                                    evals++;
                                    size_t id = ((size_t)c * (N + 1) + e) * 700 + m;
                                    if (stamp[id] != now) {
                                        ll sum = 0;
                                        auto Mab = [&](ll a, ll b) { return Rect(a, R - b + 1, s + a - b); };
                                        for (int x = 1; x < c; x++) for (int zz = e + 1; zz <= R; zz++) if (x % (zz - x) == 0) {
                                            int d = zz - x; ll v0 = 0;
                                            for (int h = 0; h < x; h++) for (int j = 0; j <= R - zz; j++) {
                                                int v = R - j + 1;
                                                if (Rect(c - x, zz - e, s - k + 1) + Mab(h, zz) + Mab(x, v) - Mab(h, v) > Mce - m) continue;
                                                v0 = max<ll>(v0, L + h - h / d + j - 1);
                                            }
                                            sum += v0;
                                        }
                                        stamp[id] = now; memo[id] = (int)sum;
                                    }
                                    ll Sb = 0; for (int i = c; i <= min(e, z.b); i++) Sb += pos(z.b - 1 - R1[i] - (i - c));
                                    ll A = (ll)c * (R - e + 1);
                                    ll total = V0(k) - Sb + A + memo[id] + z.F + G + Peff;
                                    if (total > B) {
                                        left++; leftSeveral += several;
                                        if (left <= 5) printf("  open o>0: n=%d L=%d w=%d g=%d s=%d a=%d b=%d y=%lld several=%d c=%d e=%d m=%lld total=%lld\n", n, L, w, g, s, z.a, z.b, y, several, c, e, m, total);
                                    }
                                  }
                                }
                            }
                        }
                    }
                    if (reached) reach++;
                  }
                }
            }
        }
        printf("n=%d target=%lld tuples=%lld reaching=%lld states=%lld lengths=%lld evaluations=%lld parity=%lld open=%lld (several pairs: %lld)\n", n, B, tuples, reach, states, lengths, evals, refined, left, leftSeveral);
        fflush(stdout);
        allTuples += tuples; allReach += reach; allEval += evals; allLeft += left; allSeveral += leftSeveral; allRefined += refined; allStates += states; allLengths += lengths;
    }
    printf("total tuples=%lld reaching=%lld states=%lld lengths=%lld evaluations=%lld parity=%lld open=%lld (several pairs: %lld)\n", allTuples, allReach, allStates, allLengths, allEval, allRefined, allLeft, allSeveral);
    printf("%s one common endpoint, orders %d-%d, target lowered by %d\n", allLeft ? "FAIL" : "PASS", lo, hi, lower);
    return allLeft ? 1 : 0;
}
