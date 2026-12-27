import Solution.RightFour
import Solution.Augment

/-! A median proof for arbitrary finite rows of the diagonal inequality in
Bie's seven-term addendum. A vacant pair with no midpoint gives strictness. -/
namespace Erdos272.Diagram
open Finset
variable {S : Row}

lemma corr_positive (hn : S.Nonempty) (hs : 8 ≤ #S) : 0 < corrected S := by
  obtain ⟨p,hp,hl,hr⟩ := median hn
  have := size_split hp
  have hv := (near_bound hp hl hr).1
  have hd := right_four (S:=S) (p:=p) (by omega)
  have hw := doubles_bound p S
  have hh : #S + #(tri S) + #(quad S) + #(windows S) < 1 + #(edges S) + #(sept S) := by omega
  have hz : (#S : ℚ) + #(tri S) + #(quad S) + #(windows S) < 1 + #(edges S) + #(sept S) :=
    by exact_mod_cast hh
  unfold corrected score defect
  linarith

lemma corr_always (hn : S.Nonempty) : 0 ≤ corrected S := by
  by_cases hs : #S ≤ 8
  · exact corr_nonneg hn hs
  exact (corr_positive hn (by omega)).le

lemma corr_small (hn : S.Nonempty) (hz : corrected S = 0) : #S ≤ 7 := by
  by_contra! h
  exact (corr_positive hn h).ne' hz

end Erdos272.Diagram
