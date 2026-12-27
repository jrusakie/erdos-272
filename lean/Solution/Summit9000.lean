import Solution.SummitBoth
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Summit.band9000 (p : Summit F n h m) (hn : 9000 ≤ n) (hu : n ≤ 11200) : False := by
  have := p.left
  have := p.right
  by_cases h0 : m ≤ 35
  · exact p.both (show bothOK 9000 11200 27 35 30000 347 112 3 7 2 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h1 : m ≤ 43
  · exact p.both (show bothOK 9000 11200 36 43 29000 341 119 5 7 5 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h2 : m ≤ 50
  · exact p.both (show bothOK 9000 11200 44 50 30000 347 112 7 7 7 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h3 : m ≤ 55
  · exact p.both (show bothOK 9000 11200 51 55 32000 358 99 9 7 9 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h4 : m ≤ 59
  · exact p.both (show bothOK 9000 11200 56 59 35000 375 81 11 7 10 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h5 : m ≤ 63
  · exact p.both (show bothOK 9000 11200 60 63 39000 396 58 13 7 12 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h6 : m ≤ 69
  · exact p.both (show bothOK 9000 11200 64 69 45000 425 25 17 7 12 6 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h7 : m ≤ 202
  · exact p.single (show nearOK 9000 11200 70 202 18 6 0 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h8 : m ≤ 673
  · exact p.single (show nearOK 9000 11200 203 673 2 6 0 by decide +kernel)
      hn hu (by omega) (by omega)
  exact p.top (show lastOK 9000 11200 674 962 3 6 by decide +kernel)
    hn hu (by omega) (by omega)

end Erdos272.Integral

