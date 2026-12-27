import Solution.EightCount

namespace Erdos272.Diagram
open Finset Check Intervals
variable {S : Row}

lemma large_score (hs : 8 ≤ #S) : 1 ≤ corrected S := by
  obtain ⟨p,hp,hl,hr⟩ := median (card_pos.mp (by omega : 0 < #S))
  have := size_split hp
  have hv := (near_bound hp hl hr).1
  have hd := right_four (S:=S) (p:=p) (by omega)
  have hw := doubles_bound p S
  have hh : #S + #(tri S) + #(quad S) + #(windows S) + 1 ≤ 1 + #(edges S) + #(sept S) := by omega
  have hz : (#S : ℚ) + #(tri S) + #(quad S) + #(windows S) + 1 ≤ 1 + #(edges S) + #(sept S) :=
    by exact_mod_cast hh
  unfold corrected score defect
  linarith

lemma eight_value (hs : #S = 8) (hg : Good S) : corrected S = 1 := by
  apply le_antisymm _ (large_score hs.ge)
  obtain ⟨a,d,hd,ha⟩ := extract_run hg (by omega)
  have hv := eight_upper hs (ha 0 (by omega)) (ha 1 (by omega)) (ha 2 (by omega))
    (ha 3 (by omega)) (ha 4 (by omega)) (ha 5 (by omega)) (ha 6 (by omega)) (ha 7 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw := windows_of_seven (a:=a) (S:=S) hd (fun i hi ↦ ha i (by omega))
  have he : (#(sept S) : ℚ)+1 ≤ #(windows S) := by
    exact_mod_cast prefix_loss (card_pos.mp (show 0 < #(windows S) by omega))
  unfold corrected score
  linarith

noncomputable def surplus (S : Row) : ℚ := corrected S - if 8 ≤ #S then 1 else 0

lemma surplus_nonneg (hn : S.Nonempty) : 0 ≤ surplus S := by
  unfold surplus
  split_ifs with h
  · exact sub_nonneg.mpr (large_score h)
  exact sub_nonneg.mpr (corr_always hn)

lemma surplus_small (hn : S.Nonempty) (hz : surplus S = 0) : #S ≤ 8 := by
  by_contra! h
  have := nine_score hn h
  rw [surplus,ite_eq_left (show 8 ≤ #S by omega)] at hz
  linarith

end Erdos272.Diagram
