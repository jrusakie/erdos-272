import Solution.TollCheck
import Solution.CoreCeiling
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U : Row}
variable {N M L V W D : ℕ}

lemma Peak.band25000 (p : Peak F n h m) (hr : n ≤ 37000) : False := by
  have := p.lower
  have := p.left
  have := p.right
  by_cases h0 : m ≤ 71
  · exact p.reject (show passes 25000 37000 47 71 8 9 by decide +kernel)
      (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : m ≤ 94
  · exact p.reject (show passes 25000 37000 72 94 14 9 by decide +kernel)
      (by omega) (by omega) (by omega) (by omega)
  by_cases h2 : m ≤ 109
  · exact p.reject (show passes 25000 37000 95 109 21 7 by decide +kernel)
      (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : m ≤ 165
  · exact p.reject (show passes 25000 37000 110 165 31 7 by decide +kernel)
      (by omega) (by omega) (by omega) (by omega)
  exact p.reject (show passes 25000 37000 166 207 37 7 by decide +kernel)
    (by omega) (by omega) (by omega) (by omega)

lemma Peak.band37000 (p : Peak F n h m) (hr : 37000 ≤ n) : False := by
  have := p.upper
  have := p.left
  have := p.right
  by_cases h0 : m ≤ 86
  · exact p.reject (show passes 37000 94000 47 86 8 14 by decide +kernel)
      (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : m ≤ 132
  · exact p.reject (show passes 37000 94000 87 132 20 9 by decide +kernel)
      (by omega) (by omega) (by omega) (by omega)
  exact p.reject (show passes 37000 94000 133 207 36 9 by decide +kernel)
    (by omega) (by omega) (by omega) (by omega)

end Erdos272.Integral

namespace Erdos272
open Finset
variable {F : Family} {n : ℕ}

theorem upper_25000 (hn : 25000 ≤ n) (hf : IsArithInterSet n F) :
    #F ≤ erdos_272.answer n := by
  rcases le_or_gt 94000 n with h|h
  · exact upper_94000 h hf
  by_contra! hst
  obtain ⟨x,m,p⟩ := Integral.peak_exists hn h.le hf hst
  rcases le_total n 37000 with hl|hu
  · exact p.band25000 hl
  · exact p.band37000 hu

theorem exact_25000 (hn : 25000 ≤ n) : maxArithInterCard n = erdos_272.answer n :=
  le_antisymm ((max_le_iff _ _).mpr (fun _ hf ↦ upper_25000 hn hf))
    (lower_bound n (by omega))

end Erdos272

