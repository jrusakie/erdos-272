import Solution.TowerKernel

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma Trace.ceiling (ht : Trace F w) (hs : S ∈ F) (hw : w S ≠ 0) : #S ≤ 7 := by
  let A := F.filter fun T ↦ w T ≠ 0
  have ha : S ∈ A := mem_filter.mpr ⟨hs,hw⟩
  obtain ⟨T,hm,hl⟩ := exists_max_image A card ⟨S,ha⟩
  suffices #T ≤ 7 from (hl S ha).trans this
  by_contra! h
  obtain ⟨hf,hw'⟩ := mem_filter.mp hm
  obtain ⟨U,hu,hv,he⟩ := ht.follow T hf hw' (rate_pos.mpr (.inr h))
  exact (card_lt_card he).not_ge (hl U (mem_filter.mpr ⟨hu,hv⟩))

lemma Trace.seven (ht : Trace F w) (hs : S ∈ F) (hw : w S ≠ 0) (he : #S = 7) :
    Good S := by
  have hu := ht.tight S hs hw
  rw [margin,sub_eq_zero,he,show markTotal 7 = 1 by decide,Nat.cast_one] at hu
  have hn := card_pos.mp (show 0 < #S by omega)
  have hh : 1 < #(windows S) := by
    by_contra! h
    linarith [defect_gap hn he.ge h]
  have hc := excess (show #S ≤ 8 by omega)
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < #(sept S) by omega)
  obtain ⟨ha,hb,hg⟩ := mem_sept.mp ha
  exact eq_of_subset_of_card_le ha (he.trans hb.symm).le ▸ hg

lemma Trace.six (ht : Trace F w) (hf : IsArithInterSet n F)
    (hs : S ∈ F) (hw : w S ≠ 0) (he : #S = 6) :
    Good S ∧ ∃ T ∈ F, w T ≠ 0 ∧ #T = 7 ∧ S ⊆ T := by
  obtain ⟨T,hT,hT',hi⟩ := ht.follow S hs hw (rate_pos.mpr (.inl he))
  have hl := ht.ceiling hT hT'
  have hu : #S < #T := card_lt_card hi
  have hg : Good (S ∩ T) := hf.2 hs hT (ne_of_apply_ne card hu.ne)
  rw [inter_eq_left.mpr hi.1] at hg
  exact ⟨hg,T,hT,hT',by omega,hi.1⟩

lemma Trace.short_row (ht : Trace F w) (hs : S ∈ F) (hw : w S ≠ 0)
    (h : #S ≤ 5) (hn : S.Nonempty) : FirstFour S ∨ Five S := by
  have hh := ht.tight S hs hw
  rw [margin,mark_zero h,Nat.cast_zero,sub_zero] at hh
  exact tight_shape hn (defect_zero.mp hh)

end Tower
end Erdos272.Diagram
