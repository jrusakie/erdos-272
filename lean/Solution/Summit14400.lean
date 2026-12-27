import Solution.SummitBoth
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Summit.band14400 (p : Summit F n h m) (hn : 14400 ≤ n) (hu : n ≤ 25000) : False := by
  have := p.left
  have := p.right
  by_cases h0 : m ≤ 43
  · exact p.both (show bothOK 14400 25000 27 43 26000 323 139 3 9 2 9 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h1 : m ≤ 62
  · exact p.both (show bothOK 14400 25000 44 62 25000 317 146 8 9 8 9 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h2 : m ≤ 82
  · exact p.both (show bothOK 14400 25000 63 82 30000 347 112 13 7 13 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h3 : m ≤ 313
  · exact p.both (show bothOK 14400 25000 83 313 46000 430 20 26 7 23 7 by decide +kernel)
      hn hu (by omega) (by omega)
  exact p.single (show nearOK 14400 25000 314 962 2 6 0 by decide +kernel)
    hn hu (by omega) (by omega)

end Erdos272.Integral

