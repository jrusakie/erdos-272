import Solution.GapScale

namespace Erdos272.Duel
open Finset Gaps Intervals

variable {n k t d a b s : ℕ} {S : Row}

lemma price_step (ha : ∀ x ∈ S, x < a) (hs : S.Nonempty) (hu : a ≤ n) (k : ℕ) :
    price n k S + fee n k (a-last S) ≤ price n k (insert a S) := by
  let d := a-last S
  have h := ha _ (last_mem hs)
  have hd : d ∈ Icc 1 (2*n) := mem_Icc.mpr ⟨by unfold d;omega,by unfold d;omega⟩
  have hh (i : ℕ) : fee n k i * #(starts S i) + (if i=d then fee n k i else 0) ≤
      fee n k i * #(starts (insert a S) i) := by
    by_cases he : i=d
    · subst i
      rw [ite_eq_left rfl,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (new_start ha hs)
    · rw [ite_eq_right he,add_zero]
      exact Nat.mul_le_mul_left _ (card_le_card (monotone_starts ha _))
  have hl := sum_le_sum (s:=Icc 1 (2*n)) (fun i _ ↦ hh i)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left hd] at hl
  exact hl

lemma price_last (hk : 0 < k) (hs : S ⊆ Icc 1 n) :
    2*n*rate n k*#S ≤ unit n*last S + 2*n*rate n k + 2*n*price n k S := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hane : a ∉ S := fun h ↦ (ha a h).false
    have hu := last_mem (insert_nonempty a S)
    have hle := (site_bounds (mem_insert_self a S)).2
    have he : last (insert a S)=a := by
      rcases mem_insert.mp hu with e|h
      · exact e
      · have := ha _ h;omega
    rw [he,card_insert_of_notMem hane,Nat.mul_succ]
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,mul_zero,zero_add];omega
    have hi := ih ((subset_insert _ _).trans hs)
    have hl := ha _ (last_mem h)
    have hf := fee_lower (n:=n) hk (show 0 < a-last S by omega)
    rw [Nat.mul_sub] at hf
    have hw := Nat.mul_le_mul_left (unit n) hl.le
    have ht := price_step ha h (mem_Icc.mp (hs (mem_insert_self _ _))).2 k
    have hfinal := Nat.mul_le_mul_left (2*n) ht
    rw [mul_add] at hfinal
    have := Nat.sub_add_cancel hw
    omega

lemma row_price (hn : 0 < n) (h2 : 2 ≤ s) (hk : s ≤ #S) (hs : S ⊆ Icc 1 n) :
    (s-2)*unit n ≤ 2*s*price n #S S := by
  have hpos : 0 < #S := by omega
  have hu := card_le_card hs
  rw [Nat.card_Icc] at hu
  have hr := rate_exact (n:=n) hpos (by omega)
  have hl := price_last hpos hs
  have he := (mem_Icc.mp (hs (last_mem (card_pos.mp hpos)))).2
  have hv : unit n ≤ 2*rate n #S + 2*price n #S S := by
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hl,Nat.mul_le_mul_left (unit n) he,congrArg (n*·) hr]
  have hw := Nat.mul_le_mul_left (rate n #S) hk
  rw [Nat.sub_mul]
  exact Nat.sub_le_iff_le_add.mpr (by linarith only [hr,hw,Nat.mul_le_mul_left s hv])

end Erdos272.Duel
