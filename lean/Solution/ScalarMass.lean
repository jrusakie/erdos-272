import Solution.Phi
import Solution.StripCheck
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos272.Scale
open Finset
variable {n x y a b s t : ℕ}

lemma total_eq (f : ℕ → ℕ) (D : ℕ) :
    total f D = ∑ i ∈ range D, f (i+1) := by
  induction D with
  | zero => simp [total]
  | succ D ih => rw [total,ih,sum_range_succ]

lemma total_mono {f g : ℕ → ℕ} (D : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ D → f i ≤ g i) : total f D ≤ total g D := by
  rw [total_eq,total_eq]
  exact sum_le_sum (fun i hi ↦ h (i+1) (by omega) (mem_range.mp hi))

lemma total_scale {f g : ℕ → ℕ} (D k : ℕ)
    (h : ∀ i, f i = k*g i) : total f D = k*total g D := by
  induction D with
  | zero => simp [total]
  | succ D ih => rw [total,total,ih,h,mul_add]

lemma total_loss (h : a ≤ b) (t D : ℕ) :
    total (part b t) D + total rate D * a^2 ≤
      total (part a t) D + total rate D * b^2 := by
  induction D with
  | zero => simp [total]
  | succ D ih =>
    have hh := Nat.mul_le_mul_left (rate (D+1)) (phi_loss h ((D+1)*t))
    rw [total,total,total]
    unfold part at *
    linarith only [ih,hh]

lemma supply_step (h : x ≤ y) (hy : 2*y ≤ n) (t : ℕ) :
    supply n x t ≤ supply n y t := by
  have hh : n-2*y ≤ n-2*x := by omega
  have he := total_loss hh t 12
  have hc' := Nat.mul_le_mul_left (coeff-total rate 12) (Nat.pow_le_pow_left hh 2)
  have hk : ∀ z, 2*z ≤ n → (n-2*z)^2 + 4*z*(n-z)=n^2 := by
    intro z hz
    have ht : n-2*z+2*z=n := by omega
    have hs : n-z+z=n := by omega
    linarith only [congrArg (·^2) ht,congrArg (z*·) ht,congrArg (z*·) hs]
  have hw := Nat.sub_add_cancel rates_le
  unfold supply
  linarith only [he,hc',congrArg (coeff*·) (hk x (by omega)),congrArg (coeff*·) (hk y hy),
    congrArg (·*(n-2*x)^2) hw,congrArg (·*(n-2*y)^2) hw]

lemma supply_mono (h : x ≤ y) (hy : 2*y ≤ n) (ht : s ≤ t) :
    supply n x t ≤ supply n y s := by
  apply (supply_step h hy t).trans
  apply Nat.add_le_add_left
  apply total_mono
  intro i _ _
  exact Nat.mul_le_mul_left _ (phi_mono_t _ (Nat.mul_le_mul_left i ht))

lemma target_mono (n : ℕ) (h : s ≤ t) : target n t ≤ target n s :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left h n) 2)

lemma extra_mono (e n : ℕ) (h : x ≤ y) (ht : s ≤ t) :
    extra e n y t ≤ extra e n x s := by
  apply total_mono
  intro i _ _
  by_cases hi : i=1
  · rw [ite_eq_left hi,ite_eq_left hi]
  rw [ite_eq_right hi,ite_eq_right hi]
  have he : span e n y i ≤ span e n x i := by
    unfold span
    split_ifs
    · exact Nat.sub_le_sub_left h n
    · exact le_rfl
  exact Nat.mul_le_mul_left _ ((phi_mono_b he _).trans (phi_mono_t _ (Nat.mul_le_mul_left i ht)))

lemma saving_mono (e n : ℕ) (h : x ≤ y) (ht : s ≤ t) :
    saving e n x t ≤ saving e n y s := by
  apply Nat.add_le_add (Nat.mul_le_mul_left _ _) (Nat.mul_le_mul_left _ _)
  · let f := fun z ↦ 2*z^2 - (z-x)^2
    have mono : Monotone f := by
      intro i j hij
      induction j,hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih =>
        apply ih.trans
        unfold f
        by_cases hx : j < x
        · rw [show j+1-x=0 by omega,show j-x=0 by omega]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
        · rw [show j+1-x=j-x+1 by omega]
          have he : (j-x+1)^2 + 2*j^2 ≤ (j-x)^2+2*(j+1)^2 := by
            linarith only [Nat.sub_le j x,Nat.zero_le j]
          omega
    rw [show n-x-t=n-t-x by omega,show n-y-s=n-s-y by omega]
    apply (mono (Nat.sub_le_sub_left ht n)).trans
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) _) _
  · exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) _) _

end Erdos272.Scale
