import Solution.SummitBoth
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Summit.band11200 (p : Summit F n h m) (hn : 11200 ≤ n) (hu : n ≤ 14400) : False := by
  have := p.left
  have := p.right
  by_cases h0 : m ≤ 38
  · exact p.both (show bothOK 11200 14400 27 38 28000 335 125 3 9 2 9 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h1 : m ≤ 51
  · exact p.both (show bothOK 11200 14400 39 51 28000 335 125 6 7 6 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h2 : m ≤ 64
  · exact p.both (show bothOK 11200 14400 52 64 30000 347 112 10 7 10 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h3 : m ≤ 78
  · exact p.both (show bothOK 11200 14400 65 78 43000 415 36 18 7 14 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h4 : m ≤ 335
  · exact p.single (show nearOK 11200 14400 79 335 18 7 0 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h5 : m ≤ 905
  · exact p.single (show nearOK 11200 14400 336 905 1 6 0 by decide +kernel)
      hn hu (by omega) (by omega)
  exact p.top (show lastOK 11200 14400 906 962 3 6 by decide +kernel)
    hn hu (by omega) (by omega)

end Erdos272.Integral

