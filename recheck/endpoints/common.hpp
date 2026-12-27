// Shared exact integer helpers, written from the text of the article
// (sections "Grids", "Prices", "Roots"). No code is taken from the original checker.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <vector>
typedef long long ll;
using std::max; using std::min; using std::vector;

inline ll C2(ll z) { return z < 2 ? 0 : z * (z - 1) / 2; }
inline ll pos(ll z) { return z > 0 ? z : 0; }
inline ll cdiv(ll a, ll b) { return (a + b - 1) / b; }          // a >= 0
inline ll target(ll n) { return 1 + n * (n - 1) / 2 + (n - 1) / 4; }

// R(A,D;k): pairs 0<=i<A, 0<=j<D with 1+i+j>=k.
inline ll tau(ll z) { return z > 0 ? z * (z + 1) / 2 : 0; }
inline ll Rect(ll A, ll D, ll k) {
    if (A <= 0 || D <= 0) return 0;
    return A * D - tau(k - 1) + tau(k - 1 - A) + tau(k - 1 - D) - tau(k - 1 - A - D);
}
inline ll RectSlow(ll A, ll D, ll k) {
    ll c = 0;
    for (ll i = 0; i < A; i++) for (ll j = 0; j < D; j++) c += 1 + i + j >= k;
    return c;
}
// S(L,k)
inline ll Slots(ll L, ll k) { ll s = 0; for (ll j = max(k, 1LL); j <= L; j++) s += min(j, L + 1 - j); return s; }

// c_J(p) = max(0, ceil(sqrt(4(p-J+1)_+)) - 2)
inline ll csave(ll J, ll p) {
    ll q = 4 * pos(p - J + 1), r = 0;
    while (r * r < q) r++;
    return max(0LL, r - 2);
}

// ---- Divisor grids ------------------------------------------------------
struct Grid {
    int g; vector<int> dv; vector<int> phi;        // divisors of g
    vector<vector<int>> gc;                        // index of the gcd
    vector<int> below;                             // mask of proper divisors
    static int totient(int m) { int c = 0; for (int i = 1; i <= m; i++) c += std::gcd(i, m) == 1; return c; }
    static bool prime(int p) { if (p < 2) return false; for (int i = 2; i * i <= p; i++) if (p % i == 0) return false; return true; }
    explicit Grid(int gg) : g(gg) {
        for (int i = 1; i <= g; i++) if (g % i == 0) { dv.push_back(i); phi.push_back(totient(i)); }
        int m = (int)dv.size();
        gc.assign(m, vector<int>(m)); below.assign(m, 0);
        for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) {
            gc[i][j] = idx(std::gcd(dv[i], dv[j]));
            if (j != i && dv[i] % dv[j] == 0) below[i] |= 1 << j;
        }
    }
    int idx(int d) const { return int(std::lower_bound(dv.begin(), dv.end(), d) - dv.begin()); }
    // All divisor-closed sets, as masks (each contains 1).
    void closed(vector<int>& out) const {
        out.clear(); rec(1, 1, out);
    }
    void rec(int i, int mask, vector<int>& out) const {
        if (i == (int)dv.size()) { out.push_back(mask); return; }
        rec(i + 1, mask, out);
        if ((below[i] & ~mask) == 0) rec(i + 1, mask | 1 << i, out);
    }
    int lcmOf(int mask) const { int l = 1; for (size_t i = 0; i < dv.size(); i++) if (mask >> i & 1) l = std::lcm(l, dv[i]); return l; }
    int primes(int mask) const { int c = 0; for (size_t i = 0; i < dv.size(); i++) if ((mask >> i & 1) && prime(dv[i])) c++; return c; }
    static int cover(vector<int> adj, int alive) {      // minimum vertex cover, by branching
        int best = -1, bd = 0;
        for (int i = 0; i < (int)adj.size(); i++) if (alive >> i & 1) {
            int d = __builtin_popcount(adj[i] & alive);
            if (d > bd) bd = d, best = i;
        }
        if (best < 0) return 0;
        int a = 1 + cover(adj, alive & ~(1 << best));
        int nb = adj[best] & alive;
        int b = __builtin_popcount(nb) + cover(adj, alive & ~(1 << best) & ~nb);
        return min(a, b);
    }
    // C_u(x): cover number of the graph on strict multiples of u in D, edges gcd(r,t)=u,
    // forced to contain every r with gcd(r,x)=u. x=0: nothing forced.
    int coverNumber(int mask, int u, int x) const {
        int m = (int)dv.size(), V = 0, forced = 0; vector<int> adj(m, 0);
        for (int i = 0; i < m; i++) if (i != u && (mask >> i & 1) && dv[i] % dv[u] == 0) {
            V |= 1 << i;
            if (x && std::gcd(dv[i], x) == dv[u]) forced |= 1 << i;
        }
        for (int i = 0; i < m; i++) for (int j = 0; j < m; j++)
            if (i != j && (V >> i & 1) && (V >> j & 1) && gc[i][j] == u) adj[i] |= 1 << j;
        return __builtin_popcount(forced) + cover(adj, V & ~forced);
    }
    ll room(int u, ll N, ll q) const { return max(0LL, min(2 * q, (N - g) * dv[u] / g)); }   // k=1
    ll Lcover(int mask, int x, ll N, ll q) const {
        ll s = 0;
        for (int u = 0; u < (int)dv.size(); u++) if (mask >> u & 1) s += room(u, N, q) * coverNumber(mask, u, x);
        return s;
    }
    ll Lprime(int mask, int pi, ll N, ll q) const {
        ll s = 0;
        for (int u = 0; u < (int)dv.size(); u++) if (mask >> u & 1) {
            int c = 0;
            for (int i = 0; i < (int)dv.size(); i++) if ((mask >> i & 1) && prime(dv[i]) && dv[i] != pi) {
                long v = (long)dv[u] * dv[i];
                if (g % v == 0 && (mask >> idx((int)v) & 1)) c++;
            }
            s += room(u, N, q) * c;
        }
        return s;
    }
};

// R_q(g) of the support lemma at q=1 on a board of diameter N.
inline ll supportR(int g, ll N) {
    if (g == 1) return 0;
    Grid G(g); int full = (1 << G.dv.size()) - 1;
    ll best = G.Lcover(full, 0, N, 1);
    for (int p : G.dv) if (Grid::prime(p)) best = min(best, G.Lprime(full, p, N, 1));
    return best;
}

// Saving S - max(0, max_D min(b_0(D)+S, b_*(D))) of the grid bound, q=1, only the pair marked.
inline ll reserveSaving(int g, ll N, ll S) {
    Grid G(g); vector<int> Ds; G.closed(Ds); int m = (int)G.dv.size(); ll worst = 0;
    for (int D : Ds) if (G.primes(D) >= 2) {
        int h0 = G.lcmOf(D), bd = 0; ll sumphi = 0;
        for (int i = 0; i < m; i++) {
            if (!(D >> i & 1) && h0 % G.dv[i] == 0 && (G.below[i] & ~D) == 0) bd |= 1 << i;
            if ((D >> i & 1) && i) sumphi += G.phi[i];
        }
        ll L = G.Lcover(D, 0, N, 1);
        for (int p : G.dv) if (Grid::prime(p) && (D >> G.idx(p) & 1)) L = min(L, G.Lprime(D, p, N, 1));
        ll b0 = __builtin_popcount(bd) - sumphi + L;
        std::map<int, ll> bx;
        auto value = [&](int x) {
            auto it = bx.find(x); if (it != bx.end()) return it->second;
            ll v = G.Lcover(D, x, N, 1);
            for (int i = 0; i < m; i++) if (x % G.dv[i]) { if (bd >> i & 1) v++; if (D >> i & 1) v -= G.phi[i]; }
            return bx[x] = v;
        };
        ll bstar = INT64_MAX;
        for (int v = 0; v < m; v++) if (D >> v & 1) {
            bool top = true;
            for (int i = 0; i < m; i++) if (i != v && (D >> i & 1) && G.dv[i] % G.dv[v] == 0) top = false;
            if (!top) continue;
            vector<int> X;
            for (int x : G.dv) if (h0 % x == 0 && x % G.dv[v] == 0) {
                int l = 1; for (int i = 0; i < m; i++) if ((D >> i & 1) && x % G.dv[i] == 0) l = std::lcm(l, G.dv[i]);
                if (l == x) X.push_back(x);
            }
            ll mx = INT64_MIN;
            for (int x : X) for (int y : X) if (std::gcd(x, y) == G.dv[v]) mx = max(mx, min(value(x), value(y)));
            bstar = min(bstar, mx);
        }
        worst = max(worst, min(b0 + S, bstar));
    }
    return S - worst;
}
