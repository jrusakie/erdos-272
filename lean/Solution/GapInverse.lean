import Solution.GapLayers

namespace Erdos272.Duel
open Finset Gaps

variable {F : Family} {n s : ℕ}

theorem inverse (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, s ≤ #S) :
    (s-2)*#F ≤ 16*n^2 := by
  rcases F.eq_empty_or_nonempty with h|⟨U,hu⟩
  · simp [h]
  by_cases h : s < 2
  · rw [Nat.sub_eq_zero_of_le h.le,zero_mul];omega
  have hs : 0 < s := by omega
  have he := (hl _ hu).trans (card_le_card (board_sub hf _ hu))
  rw [Nat.card_Icc] at he
  have h1 := sum_le_sum (s:=F) (fun S hS ↦ row_price (by omega : 0 < n) (le_of_not_gt h)
    (hl _ hS) (board_sub hf _ hS))
  rw [sum_const,smul_eq_mul,← mul_sum,price_total hs hl] at h1
  have h2 := sum_le_sum (s:=Icc s (2*n))
    (fun t _ ↦ Nat.mul_le_mul_left (loss n t) (plate hf hm hn t))
  rw [← sum_mul] at h2
  have h3 := telescope (b:=2*n) n hs (by omega)
  have h4 : (∑ t ∈ Icc s (2*n), loss n t) ≤ rate n s := by omega
  have h5 := Nat.mul_le_mul_left (2*s) (h2.trans (Nat.mul_le_mul_right _ h4))
  have hr := rate_exact (n:=n) hs (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < unit n from Nat.factorial_pos _)
  linarith only [h1,h5,congrArg (·*n^2) hr]

end Erdos272.Duel
