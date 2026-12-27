import Solution.GapPrices

namespace Erdos272.Duel
open Finset Gaps

variable {F : Family} {n k t d s : ℕ} {S : Row}

lemma fee_layer (hs : 0 < s) (hk : s ≤ k) (hd : 0 < d) (n : ℕ) :
    fee n k d = ∑ t ∈ Icc s (2*n),
      if d ≤ 2*n/t then if k ≤ t then loss n t else 0 else 0 := by
  have he : Icc k (2*n/d) =
      ((Icc s (2*n)).filter (fun t ↦ d ≤ 2*n/t)).filter (fun t ↦ k ≤ t) := by
    ext t
    simp only [mem_Icc,mem_filter]
    constructor
    · rintro ⟨hl,hu⟩
      have ht := hk.trans hl
      refine ⟨⟨⟨ht,hu.trans (Nat.div_le_self _ _)⟩,?_⟩,hl⟩
      rw [Nat.le_div_iff_mul_le (hs.trans_le ht),mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hu
    · rintro ⟨⟨⟨ht,_⟩,hu⟩,hl⟩
      rw [Nat.le_div_iff_mul_le hd,mul_comm]
      exact ⟨hl,(Nat.le_div_iff_mul_le (hs.trans_le ht)).mp hu⟩
  rw [fee,he,sum_filter,sum_filter]

lemma price_layers (hs : 0 < s) (hk : s ≤ #S) (n : ℕ) :
    price n #S S = ∑ t ∈ Icc s (2*n), loss n t *
      ∑ d ∈ Icc 1 (2*n/t), if #S ≤ t then #(starts S d) else 0 := by
  unfold price
  have he (d : ℕ) (hd : d ∈ Icc 1 (2*n)) :
      fee n #S d * #(starts S d) = ∑ t ∈ Icc s (2*n),
        if d ≤ 2*n/t then loss n t * (if #S ≤ t then #(starts S d) else 0) else 0 := by
    rw [fee_layer hs hk (mem_Icc.mp hd).1,sum_mul]
    exact sum_congr rfl fun t _ ↦ by split_ifs <;> simp
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro t _
  have hu : (Icc 1 (2*n)).filter (fun d ↦ d ≤ 2*n/t) = Icc 1 (2*n/t) := by
    ext d
    simp only [mem_filter,mem_Icc]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
  rw [← sum_filter,hu,mul_sum]

lemma price_total (hs : 0 < s) (hl : ∀ S ∈ F, s ≤ #S) (n : ℕ) :
    ∑ S ∈ F, price n #S S = ∑ t ∈ Icc s (2*n), loss n t *
      ∑ d ∈ Icc 1 (2*n/t), ∑ S ∈ F.filter (fun S ↦ #S ≤ t), #(starts S d) := by
  rw [sum_congr rfl (fun S h ↦ price_layers hs (hl S h) n),sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← mul_sum,sum_comm]
  simp only [sum_filter]

lemma plate (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (t : ℕ) :
    ∑ d ∈ Icc 1 (2*n/t), ∑ S ∈ F.filter (fun S ↦ #S ≤ t), #(starts S d) ≤ 8*n^2 := by
  have hh : F.filter (fun S ↦ #S ≤ t) ⊆ F := filter_subset _ _
  have he := sum_le_sum (s:=Icc 1 (2*n/t)) (fun d hd ↦
    uniform (legal_sub hf hh) (meets_sub hm hh) (fun S hs ↦ hn _ (hh hs))
      (fun S hs ↦ (mem_filter.mp hs).2) (mem_Icc.mp hd).1)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] at he
  apply he.trans
  linarith only [Nat.mul_le_mul_left n (Nat.div_mul_le_self (2*n) t)]

end Erdos272.Duel
