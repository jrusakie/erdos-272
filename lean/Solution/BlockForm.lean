import Solution.BlockEight

namespace Erdos272.Diagram
open Finset
variable {F G : Family} {w : Row → ℚ} {S T U : Row} {n : ℕ}

lemma block_square (F : Family) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * ∑ A ∈ classes F, marker F A S * marker F A T) =
      ∑ A ∈ classes F, total F w A ^ 2 := by
  simp_rw [mul_sum]
  calc
    _ = ∑ S ∈ F, ∑ A ∈ classes F, ∑ T ∈ F, w S * w T * (marker F A S * marker F A T) :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [sq,total,sum_mul]
      apply sum_congr rfl
      intro S _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring

lemma block_diagonal (hf : IsArithInterSet n F) (hc : Octaves F) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * corrected (S ∩ T)) =
    (∑ S ∈ F, w S ^ 2 * surplus S) + (∑ A ∈ classes F, total F w A ^ 2) := by
  rw [← block_square,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  have he : w S ^ 2 * surplus S =
      ∑ T ∈ F, w S * w T * (if S = T then surplus S else 0) := by
    rw [sum_eq_single_of_mem S hs,ite_eq_left rfl,sq]
    intro T _ h
    rw [ite_eq_right (Ne.symm h),mul_zero]
  rw [he,← sum_add_distrib]
  apply sum_congr rfl
  intro T ht
  rw [block_value hf hc hs ht,mul_add]

lemma block_form (hf : IsArithInterSet n F) (hc : Octaves F) (w : Row → ℚ) :
    (∑ S ∈ F, w S ^ 2 * surplus S) + (∑ A ∈ classes F, total F w A ^ 2) =
    (∑ S ∈ F, w S)^2 + (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) -
    ((∑ x ∈ Icc 1 n, weight F w (one x)^2) + (∑ x ∈ edges (Icc 1 n), weight F w (three x)^2) +
      (∑ x ∈ edges (Icc 1 n), weight F w (four x)^2)) -
    (∑ P ∈ windows (Icc 1 n), weight F w P ^ 2) + (∑ P ∈ reserve F, weight F w P ^ 2) := by
  rw [← block_diagonal hf hc,← window_form hf.1 w]
  have hg := gram F w (reserve F) id
  simp only [id_eq] at hg
  rw [← hg,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rw [corrected,count_sept hs,mul_add]

lemma block_small (hm : Meets F)
    (hs : ∀ S ∈ F, w S ≠ 0 → surplus S = 0)
    (hz : ∀ A ∈ classes F, total F w A = 0) :
    ∀ S ∈ F, w S ≠ 0 → corrected S = 0 := by
  intro S hS h
  have he := hs S hS h
  by_cases hh : 8 ≤ #S
  · have hh' := hz (friends F S) (mem_image_of_mem _ hS)
    rw [total,sum_eq_single_of_mem S hS] at hh'
    · exact (h (by simpa [marker,hh] using hh')).elim
    intro T ht hn
    by_cases hw : w T = 0
    · simp [hw]
    have hn' : ¬ (friends F T = friends F S ∧ 8 ≤ #T) := by
      intro heq
      have h8 := friends_ge hS heq.1 hh
      have hT := surplus_small (meets_pos hm ht) (hs _ ht hw)
      have hS' := surplus_small (meets_pos hm hS) he
      exact hn ((eq_of_subset_of_card_le inter_subset_left (hT.trans h8)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (hS'.trans h8)))
    simp only [marker,ite_eq_right hn',mul_zero]
  simpa [surplus,hh] using he

end Erdos272.Diagram
