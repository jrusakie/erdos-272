import Solution.SixFine

namespace Erdos272.Density
open Finset Erdos272.Star
variable {a b d : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma finite_fees : ∀ a < 128, 60*(10+blocks a)*fee a small + 1000000*a^2*blocks a ≤
    (12*a+15*rebate a)*(10+blocks a)*1000000*a := by decide +kernel

lemma joint_fee (a : ℕ) : 60*(10+blocks a)*fee a small + 1000000*a^2*blocks a ≤
    (12*a+15*rebate a)*(10+blocks a)*1000000*a := by
  by_cases ha : a < 128
  · exact finite_fees a ha
  have ht : 52124240*(10+blocks a) ≤ 10000000*a := by unfold blocks;omega
  have hs := Nat.mul_le_mul_right (10+blocks a) (show 128 ≤ a by omega)
  have he := Nat.mul_le_mul_left (10+blocks a) (parabola a)
  rw [show rebate a = 0 by simp [rebate,show a ≠ 15 by omega,show a ≠ 35 by omega]]
  linarith only [he,Nat.mul_le_mul_right a ht,Nat.mul_le_mul_right a hs]

lemma two_fifths_rect (hab : a ≤ b) : 5*#(bad a b) ≤ 2*(a*b) := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp [bad,segment]
  have hc : #(bad a b) ≤ #(rejected a b) + #(fine a b small) + #(coarse a b) :=
    (card_le_card (cover2 a b)).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hs : 60*(#(fine a b small)+#(coarse a b)) ≤ (4*a+5*rebate a)*b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3000000*(10+blocks a)*a by positivity)
    have h1 := Nat.mul_le_mul_right b (joint_fee a)
    have h2 := Nat.mul_le_mul_left (10+blocks a) (fee_bound a b hab small small_positive)
    have h3 := Nat.mul_le_mul_left a (coarse_bound a b)
    linarith only [h1,h2,h3]
  linarith only [hc,hs,refund a b hab]

/-- At least three fifths of the points of every initial rectangle are primitive. -/
theorem sharp (a b : ℕ) : 5*#(bad a b) ≤ 2*(a*b) := by
  rcases le_total a b with h|h
  · exact two_fifths_rect h
  have hu : #(bad a b) ≤ #(bad b a) := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨k,l⟩ hk
      obtain ⟨h1,h2,h3⟩ := mem_bad.mp hk
      exact mem_bad.mpr ⟨h2,h1,fun h ↦ h3 h.symm⟩
    · exact fun _ _ _ _ he ↦ congrArg Prod.swap he
  rw [mul_comm a]
  exact (Nat.mul_le_mul_left _ hu).trans (two_fifths_rect h)

end Erdos272.Density
