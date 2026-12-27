import Solution.LongScore

namespace Erdos272.Diagram
open Finset
variable {F G : Family} {w : Row → ℚ} {S T U : Row} {n : ℕ}

def MeetSeven (F : Family) := ∀ S ∈ F, ∀ T ∈ F, S ≠ T → #(S ∩ T) ≤ 7

lemma eight_implies (hc : Eight F) : MeetSeven F :=
  fun _ hs _ ht hn ↦ size_meet hc hs ht hn

lemma long_diagonal (hf : IsArithInterSet n F) (hc : MeetSeven F) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * corrected (S ∩ T)) =
    ∑ S ∈ F, w S ^ 2 * corrected S := by
  refine sum_congr rfl ?_
  intro S hs
  rw [sum_eq_single_of_mem S hs,inter_self,sq]
  intro T ht hn
  rw [corrected_zero (hf.2 hs ht hn.symm) (hc S hs T ht hn.symm),mul_zero]

lemma long_form (hf : IsArithInterSet n F) (hc : MeetSeven F) (w : Row → ℚ) :
    (∑ S ∈ F, w S ^ 2 * corrected S) =
    (∑ S ∈ F, w S)^2 + (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) -
    ((∑ x ∈ Icc 1 n, weight F w (one x)^2) + (∑ x ∈ edges (Icc 1 n), weight F w (three x)^2) +
      (∑ x ∈ edges (Icc 1 n), weight F w (four x)^2)) -
    (∑ P ∈ windows (Icc 1 n), weight F w P ^ 2) + (∑ P ∈ reserve F, weight F w P ^ 2) := by
  rw [← long_diagonal hf hc,← window_form hf.1 w]
  have hg := gram F w (reserve F) id
  simp only [id_eq] at hg
  rw [← hg,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rw [corrected,count_sept hs,mul_add]

lemma long_eliminate (hf : IsArithInterSet n F) (hm : Meets F)
    (hs : ∀ S ∈ F, w S ≠ 0 → corrected S = 0)
    (hz : ∀ P ∈ reserve F, weight F w P = 0)
    (hw : ∀ P ∈ windows (Icc 1 n), weight F w P = 0) : Restricted F w := by
  have h7 : ∀ R ∈ F, w R ≠ 0 → #R ≤ 7 := fun R hR h ↦
    corr_small (meets_pos hm hR) (hs _ hR h)
  have hnone : ∀ R ∈ F, w R ≠ 0 → sept R = ∅ := by
    intro R hR h
    apply eq_empty_of_forall_notMem
    intro P hp
    obtain ⟨hp',hp7,_⟩ := mem_sept.mp hp
    exact peel_top h7 hR h hp' hp7 (hz P (mem_biUnion.mpr ⟨_,hR,hp⟩))
  have hscore : ∀ R ∈ F, w R ≠ 0 → score R = 0 := by
    intro R hR h
    simpa [corrected,hnone _ hR h] using hs _ hR h
  have h6 : ∀ R ∈ F, w R ≠ 0 → #R ≤ 6 := by
    intro R hR h
    have hu := excess (show #R ≤ 8 by have := h7 R hR h; omega)
    rw [hnone _ hR h,card_empty] at hu
    exact score_bound (meets_pos hm hR) hu (hscore _ hR h)
  intro S hS h
  have hu : windows S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro P hp
    obtain ⟨hp',hp6,_⟩ := mem_windows.mp hp
    exact peel_top h6 hS h hp' hp6 (hw P (windows_mono (mem_powerset.mp (hf.1 hS)) hp))
  have hh : defect S = 0 := by simpa [score,hu] using hscore S hS h
  exact tight_shape (meets_pos hm hS) (defect_zero.mp hh)

end Erdos272.Diagram

