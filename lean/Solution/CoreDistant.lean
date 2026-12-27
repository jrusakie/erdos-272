import Solution.DivisorPrimes
import Solution.CoreSum

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps Wu
open scoped Classical

variable {F A B : Family} {n a b x y d g z k p i j l r m t u : ℕ} {S T P Q U : Row}

lemma slots_bound (hg : 0 < g) (hu : g < 510510) (ht : 1536*g ≤ 35*t^3) :
    ∑ b ∈ occupied F x g, #(valid b g) ≤ 12*t := by
  have he : #g.divisors ≤ t := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (show 3 ≠ 0 by decide)
    have := divisor_cube hg
    omega
  have hh (b : ℕ) : #(valid b g) ≤ 12 :=
    (valid_count hg).trans (Nat.mul_le_mul_left 2 (factors_six hg hu))
  have hl := sum_le_sum (s:=occupied F x g) (fun b _ ↦ hh b)
  rw [sum_const,smul_eq_mul,mul_comm] at hl
  exact hl.trans (Nat.mul_le_mul_left 12 ((card_le_card (filter_subset _ _)).trans he))

lemma through_gap (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Almost S j)
    (hg : 0 < g) (hc : ∀ S ∈ F, x ∈ S ∧ x+g ∈ S)
    (hu : n < 510510) (ht : 1536*n ≤ 35*t^3) :
    (j+1)*#F ≤ n+12*j*t := by
  rcases F.eq_empty_or_nonempty with h|⟨U,hU⟩
  · simp [h]
  have hl : g ≤ n := by
    have := (mem_Icc.mp (board_sub hf _ hU (hc U hU).2)).2
    omega
  have hm := slots_bound (F:=F) (x:=x) (t:=t) hg (by omega) (by omega)
  have he : ∑ b ∈ occupied F x g, #(valid b g) ≤ ∑ b ∈ occupied F x g, b.totient := by
    exact sum_le_sum (fun b hb ↦ (card_le_card (show valid b g ⊆ slots b from
      filter_subset _ _)).trans (slots_card (in_occupied hb).1))
  have hfar (S : Row) (hs : S ∈ F) (r : ℕ) (h : Principal x g S r) :
      j+1 ≤ #(loose S x (g/r)) := by
    have hpos := Nat.pos_of_dvd_of_pos h.1.1 hg
    have hnext : x+g/r ∈ S := by simpa using h.1.2 1 hpos
    have hgood := axis_good (pitch_pos hg h.1.1) (board_sub hf _ hs) (hc _ hs).1 hnext
    by_contra! hc'
    exact hn S hs ⟨axis S x (g/r),axis_sub _ _ _,hgood,Nat.le_of_lt_succ hc'⟩
  have hy := weighted_layers (q:=j+1) (w:=fun _ ↦ j+1) hf hg
    (fun S hs ↦ layer_one (hc _ hs).1 (hc _ hs).2) (board_sub hf)
    (fun _ _ ↦ le_rfl) hfar
  rw [sum_const,smul_eq_mul,← mul_sum] at hy
  have hv := card_le_card (show Icc 1 n \ {x,x+g} ⊆ Icc 1 n from sdiff_subset)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hv
  linarith only [hy,hv,he,Nat.mul_le_mul_left j hm]

theorem distant_pair (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Almost S j)
    (hxy : x ≠ y) (hc : ∀ S ∈ F, x ∈ S ∧ y ∈ S)
    (hu : n < 510510) (ht : 1536*n ≤ 35*t^3) : (j+1)*#F ≤ n+12*j*t := by
  rcases lt_or_gt_of_ne hxy with h|h
  · apply through_gap hf hn (by omega : 0 < y-x) (x:=x) _ hu ht
    simpa [Nat.add_sub_of_le h.le] using hc
  · apply through_gap hf hn (by omega : 0 < x-y) (x:=y) _ hu ht
    intro S hs
    rw [Nat.add_sub_of_le h.le]
    exact (hc S hs).symm

end Erdos272.Core
