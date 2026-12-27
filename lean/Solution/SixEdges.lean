import Solution.TailDensity

namespace Erdos272.Density
open Finset Erdos272.Star

def edge (r : ℕ) := 6*r - 9*(r/2) - 6*(r/3)
def corner (r s : ℕ) := r*s - 3*((r/2)*(s/2)+(r/3)*(s/3))

lemma edge_le : ∀ r < 6, edge r ≤ 6 ∧ 9*(r/2)+6*(r/3) ≤ 6*r := by decide +kernel
lemma corner_le : ∀ r < 6, ∀ s < 6,
    corner r s ≤ r+s ∧ 3*((r/2)*(s/2)+(r/3)*(s/3)) ≤ r*s := by decide +kernel

lemma exact_reject (a b : ℕ) :
    3*#(rejected a b) + edge (a%6)*(b/6) + edge (b%6)*(a/6) + corner (a%6) (b%6) = a*b := by
  have ha := Nat.mod_lt a (by decide : 0 < (6:ℕ))
  have hb := Nat.mod_lt b (by decide : 0 < (6:ℕ))
  have hc := (corner_le _ ha _ hb).2
  have h1 := (edge_le _ ha).2
  have h2 := (edge_le _ hb).2
  have he (r : ℕ) (h : r%6 < 6) : edge (r%6) + (9*(r%6/2)+6*(r%6/3)) = 6*(r%6) := by
    have := (edge_le _ h).2
    unfold edge
    omega
  have hh : corner (a%6) (b%6) + 3*((a%6/2)*(b%6/2)+(a%6/3)*(b%6/3)) = a%6*(b%6) :=
    Nat.sub_add_cancel hc
  have h := reject_count a b
  unfold productCount at h
  rw [show a/2 = a%6/2+3*(a/6) by omega, show b/2 = b%6/2+3*(b/6) by omega,
      show a/3 = a%6/3+2*(a/6) by omega, show b/3 = b%6/3+2*(b/6) by omega] at h
  linarith only [h,hh,congrArg (·*(b/6)) (he a ha),congrArg (·*(a/6)) (he b hb),
    congrArg₂ (· * ·) (Nat.mod_add_div a 6) (Nat.mod_add_div b 6)]

def rebate (a : ℕ) := if a = 15 ∨ a = 35 then 1 else 0

lemma refund (a b : ℕ) (hab : a ≤ b) :
    12*#(rejected a b) + rebate a*b ≤ 4*(a*b) := by
  have h := exact_reject a b
  unfold rebate
  split
  · next ha =>
      have he : edge (a%6) ≥ 3 := by rcases ha with rfl|rfl <;> decide
      have := Nat.mul_le_mul_right (b/6) he
      rw [one_mul]
      omega
  · rw [zero_mul]
    omega

lemma residual (a b : ℕ) : 3*#(allowed23 a b) ≤ 2*(a*b) + a+b := by
  have hs : rejected a b ⊆ segment a ×ˢ segment b :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have he := card_sdiff_add_card_eq_card hs
  rw [card_product,segment_card,segment_card] at he
  have ha := Nat.mod_lt a (by decide : 0 < (6:ℕ))
  have hb := Nat.mod_lt b (by decide : 0 < (6:ℕ))
  have := Nat.mul_le_mul_right (b/6) (edge_le _ ha).1
  have := Nat.mul_le_mul_right (a/6) (edge_le _ hb).1
  have := (corner_le _ ha _ hb).1
  have := exact_reject a b
  unfold allowed23
  omega

end Erdos272.Density
