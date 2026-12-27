import Solution.Triangle

namespace Erdos272.Scale
open Finset
variable {a b k i j t : ℕ}

lemma tri_below (r : ℕ) : 2*#(tri (r-1)) ≤ r^2 := by
  rw [tri_count]
  rcases Nat.eq_zero_or_pos r with h|h
  · simp [h]
  rw [Nat.sub_add_cancel h,pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

lemma tri_above (r : ℕ) : r^2 ≤ 2*#(tri (r-2)) + 3*r := by
  rw [tri_count]
  by_cases h : r ≤ 1
  · interval_cases r <;> decide
  have he : r-2+2 = r := by omega
  linarith only [congrArg (· ^2) he,he]

lemma amgm (a b : ℕ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  have h : ((a:ℤ)+b)^2 ≤ 2*((a:ℤ)^2+(b:ℤ)^2) := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast h

lemma box_count (a b t : ℕ) :
    4*#(box a b t) ≤ phi (a+b) t + 6*(a+b) := by
  have hm := Nat.pow_le_pow_left (by omega : a+b-2*t ≤ a-t+(b-t)) 2
  have he := hm.trans (amgm _ _)
  have hu := tri_outside a b t
  have hv := tri_below (a+b-t)
  have h1 := tri_above (a-t)
  have h2 := tri_above (b-t)
  have ep := phi_eq (a+b) t
  omega

/-- All short rows must cross the marked offset w. -/
def crossed (a b w t : ℕ) :=
  (range (a+w+1) ×ˢ range (b-w+1)).filter fun p ↦ w ≤ p.1 ∨ t+2 ≤ p.1 + p.2

lemma mem_crossed {w : ℕ} : (i,j) ∈ crossed a b w t ↔
    i ≤ a+w ∧ j ≤ b-w ∧ (w ≤ i ∨ t+2 ≤ i+j) := by
  simp only [crossed,mem_filter,mem_product,mem_range]
  omega

lemma crossed_partition (a b w t : ℕ) :
    #(crossed a b w t) ≤ (a+1)*(b-w+1) + w*(a+1) +
        #(box (min w (b-a)) (b-w-a) t) := by
  let R := Icc w (a+w) ×ˢ range (b-w+1)
  let Y := range w ×ˢ Icc (b-w-a) (b-w)
  have hu : crossed a b w t ⊆ R ∪ Y ∪ box (min w (b-a)) (b-w-a) t := by
    rintro ⟨i,j⟩ h
    rw [mem_crossed] at h
    simp only [mem_union,R,Y,mem_product,mem_Icc,mem_range,mem_box]
    omega
  apply (card_le_card hu).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  unfold R Y
  rw [card_product,card_product,card_range,card_range,Nat.card_Icc,Nat.card_Icc,
    show a+w+1-w = a+1 by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

lemma crossed_bound {w : ℕ} (hw : w ≤ b) (a t : ℕ) :
    4 * #(crossed a b w t) ≤ 4*a*b + phi (b-a) t + 10*(a+b+1) := by
  have h : min w (b-a) + (b-w-a) ≤ b-a := by omega
  have hh := phi_mono_b h t
  have hb := box_count (min w (b-a)) (b-w-a) t
  have hp := crossed_partition a b w t
  have he : (a+1)*(b-w+1) + w*(a+1) = a*b+a+b+1 := by
    linarith only [Nat.sub_add_cancel hw,congrArg (a*·) (Nat.sub_add_cancel hw)]
  rw [he] at hp
  rw [Nat.mul_assoc 4 a b]
  omega

end Erdos272.Scale
