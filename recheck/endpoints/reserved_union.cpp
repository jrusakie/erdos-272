// The inequality behind the saving floor(x/d)+floor(y/d) at d=2,3 (article, section 14.5,
// "Paying for the common rows"): for 2d <= g <= 78, d | g, xi = g/d and every
// divisor-closed set D of divisors of g containing xi,
//   #boundary(D) + 2 * sum_u C_u(xi) <= sum_{b in D, b>1} phi(b).
#include "common.hpp"
int main(int argc, char** argv) {
    const ll lower = argc > 1 ? atoi(argv[1]) : 0;     // makes the inequality stricter, as a test
    ll cases = 0, bad = 0, least = INT64_MAX;
    for (int d = 2; d <= 3; d++) for (int g = 2 * d; g <= 78; g += d) {
        Grid G(g); vector<int> Ds; G.closed(Ds); const int m = (int)G.dv.size(), xi = g / d;
        for (int D : Ds) if (D >> G.idx(xi) & 1) {
            cases++;
            const int h = G.lcmOf(D); ll left = 0, right = 0;
            for (int i = 0; i < m; i++) {
                if (!(D >> i & 1) && h % G.dv[i] == 0 && (G.below[i] & ~D) == 0) left++;
                if (D >> i & 1) { if (i) right += G.phi[i]; left += 2 * G.coverNumber(D, i, xi); }
            }
            least = min(least, right - left); bad += left + lower > right;
        }
    }
    printf("cases=%lld least margin=%lld violations=%lld\n", cases, least, bad);
    puts(bad ? "FAIL reserved union" : "PASS reserved union");
    return bad ? 1 : 0;
}
