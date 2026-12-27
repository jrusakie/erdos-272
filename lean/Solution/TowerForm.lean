import Solution.TowerLayers

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def blockScore (F : Family) (S T : Row) (k : ℕ) :=
  ∑ A ∈ blocks F k, flag F k A S * flag F k A T

lemma rent (hc : Nested F) (hs : S ∈ F) (ht : T ∈ F)
    (hu : #(S ∩ T) ≤ n) :
    (markTotal #(S ∩ T) : ℚ) = ∑ k ∈ Icc 1 n, (rate k : ℚ) * blockScore F S T k := by
  rw [markTotal,Nat.cast_sum]
  have hi : Icc 1 #(S ∩ T) ⊆ Icc 1 n := Icc_subset_Icc le_rfl hu
  trans ∑ k ∈ Icc 1 #(S ∩ T), (rate k : ℚ) * blockScore F S T k
  · apply sum_congr rfl
    intro k hk
    by_cases h : 0 < rate k
    · simp [blockScore,class_dot (hc k h) hs ht,(mem_Icc.mp hk).2]
    simp [Nat.eq_zero_of_not_pos h]
  apply sum_subset hi
  intro k hk hn
  have hh : ¬ k ≤ #(S ∩ T) := fun h ↦ hn (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h⟩)
  by_cases h : 0 < rate k
  · simp [blockScore,class_dot (hc k h) hs ht,hh]
  simp [Nat.eq_zero_of_not_pos h]

def charges (F : Family) (w : Row → ℚ) (k : ℕ) : ℚ :=
  (rate k : ℚ) * ∑ A ∈ blocks F k, tally F k w A ^ 2

lemma rent_form (hf : F ⊆ (Icc 1 n).powerset) (hc : Nested F) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * (markTotal #(S ∩ T) : ℚ)) =
      ∑ k ∈ Icc 1 n, charges F w k := by
  calc
    _ = ∑ S ∈ F, ∑ k ∈ Icc 1 n, ∑ T ∈ F, (rate k : ℚ) * (w S * w T * blockScore F S T k) := by
      refine sum_congr rfl ?_
      intro S hs
      rw [sum_comm]
      apply sum_congr rfl
      intro T ht
      have hh : #(S ∩ T) ≤ n :=
        (card_le_card inter_subset_left).trans ((card_le_card (mem_powerset.mp (hf hs))).trans
          (by simp))
      rw [rent hc hs ht hh,mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro k _
      rw [charges,← layer_square,mul_sum]
      exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm

lemma whole (hf : IsArithInterSet n F) (hc : Nested F) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * defect (S ∩ T)) =
    (∑ S ∈ F, w S ^ 2 * margin S) + (∑ k ∈ Icc 1 n, charges F w k) := by
  rw [← rent_form hf.1 hc,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  have he : w S ^ 2 * margin S =
      ∑ T ∈ F, w S * w T * (if S = T then margin S else 0) := by
    rw [sum_eq_single_of_mem S hs,ite_eq_left rfl,sq]
    intro T _ h
    rw [ite_eq_right (Ne.symm h),mul_zero]
  rw [he,← sum_add_distrib]
  apply sum_congr rfl
  intro T ht
  by_cases h : S = T
  · subst T
    rw [inter_self,ite_eq_left rfl,margin]
    ring
  rw [ite_eq_right h,mul_zero,zero_add,exact_value (hf.2 hs ht h)]

end Tower
end Erdos272.Diagram
