import Solution.EndRank
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


def unitCost (_ : Row) (_ : Cord) : ℚ := 1

lemma pair_terms (ht : T ⊆ U) (S : Row) (f : Cord → ℚ) :
    (∑ e ∈ edges U, inc (two e) S * (f e * inc (two e) T)) = ∑ e ∈ edges (S ∩ T), f e := by
  have he : edges (S ∩ T) = (edges U).filter (fun e ↦ two e ⊆ S ∧ two e ⊆ T) := by
    ext ⟨x,y⟩
    simp only [mem_edges,mem_inter,mem_filter,two,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun h ↦ ⟨⟨ht h.1.2,ht h.2.1.2,h.2.2⟩,⟨h.1.1,h.2.1.1⟩,h.1.2,h.2.1.2⟩,
      fun h ↦ ⟨⟨h.2.1.1,h.2.2.1⟩,⟨h.2.1.2,h.2.2.2⟩,h.1.2.2⟩⟩
  rw [he,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hs : two e ⊆ S <;> by_cases ht : two e ⊆ T <;> simp [inc,hs,ht]

lemma stamp_dot (ht : T ⊆ U) (hc : Fits (c T) (S ∩ T)) :
    ∑ i, stamp U 1 unitCost S i * stamp U (-1) c T i = 0 := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [stamp,unitCost,one_mul,neg_mul]
  have hs : (∑ i : ↥U, inc (one i.val) S * (-inc (one i.val) T)) = -(#(S ∩ T) : ℚ) := by
    rw [sum_coe_sort U (fun i ↦ inc (one i) S * (-inc (one i) T)),inter_comm S,
      card_one ht S,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hs,sum_coe_sort (edges U) (fun e ↦ inc (two e) S * (c T e * inc (two e) T)),
    pair_terms ht S (c T),hc]
  ring

variable {u v : Row → Space U}

lemma zero_blocks (ho : ∀ S ∈ H, ∀ T ∈ G, ∑ i, u S i * v T i = 0)
    (hz : (∑ S ∈ H, w S • u S) + (∑ T ∈ G, w T • v T) = 0) :
    (∑ S ∈ H, w S • u S) = 0 ∧ (∑ T ∈ G, w T • v T) = 0 := by
  let X := ∑ S ∈ H, w S • u S
  let Y := ∑ T ∈ G, w T • v T
  have he : ∑ i, X i * Y i = 0 := by
    unfold X Y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro S hS
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro T hT
    have hh := congrArg (w S * w T * ·) (ho S hS T hT)
    rw [mul_zero,mul_sum] at hh
    refine Eq.trans (sum_congr rfl ?_) hh
    intro i _
    ring
  have hv : Y = -X := eq_neg_of_add_eq_zero_right hz
  rw [hv] at he
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,neg_eq_zero,← sq] at he
  have hx : X=0 := by
    funext i
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sq_nonneg (X i))).mp he i (mem_univ i))
  exact ⟨hx,hv.trans (by rw [hx,neg_zero])⟩

end Erdos272.EndTransfer
