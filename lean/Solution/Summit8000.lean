import Solution.SummitBoth
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma Summit.band8000 (p : Summit F n h m) (hn : 8000 ≤ n) (hu : n ≤ 9000) : False := by
  have := p.left
  have := p.right
  by_cases h0 : m ≤ 32
  · exact p.both (show bothOK 8000 9000 27 32 31000 353 106 2 7 2 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h1 : m ≤ 38
  · exact p.both (show bothOK 8000 9000 33 38 30000 347 112 4 7 4 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h2 : m ≤ 42
  · exact p.both (show bothOK 8000 9000 39 42 31000 353 106 5 7 6 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h3 : m ≤ 46
  · exact p.both (show bothOK 8000 9000 43 46 31000 353 106 7 7 7 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h4 : m ≤ 49
  · exact p.both (show bothOK 8000 9000 47 49 32000 358 99 8 7 8 7 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h5 : m ≤ 52
  · exact p.both (show bothOK 8000 9000 50 52 34000 369 87 8 6 8 6 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h6 : m ≤ 55
  · exact p.both (show bothOK 8000 9000 53 55 36000 380 75 11 6 10 6 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h7 : m ≤ 58
  · exact p.both (show bothOK 8000 9000 56 58 39000 396 58 12 6 11 6 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h8 : m ≤ 62
  · exact p.both (show bothOK 8000 9000 59 62 44000 420 30 15 6 12 6 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h9 : m ≤ 104
  · exact p.single (show nearOK 8000 9000 63 104 18 6 0 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h10 : m ≤ 455
  · exact p.single (show nearOK 8000 9000 105 455 6 6 0 by decide +kernel)
      hn hu (by omega) (by omega)
  by_cases h11 : m ≤ 646
  · exact p.single (show nearOK 8000 9000 456 646 1 6 0 by decide +kernel)
      hn hu (by omega) (by omega)
  exact p.top (show lastOK 8000 9000 647 962 2 6 by decide +kernel)
    hn hu (by omega) (by omega)

end Erdos272.Integral

