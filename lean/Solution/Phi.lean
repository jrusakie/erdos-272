import Solution.ScalarTest
import Mathlib.Data.Nat.Dist

namespace Erdos272.Scale

variable {a b k s t : ℕ}

lemma phi_eq (b t : ℕ) :
    phi b t + (b-2*t)^2 = 2*(b-t)^2 := by
  unfold phi
  have hh := Nat.pow_le_pow_left (show b-2*t ≤ b-t by omega) 2
  omega

lemma phi_zero (h : b ≤ t) : phi b t = 0 := by
  rw [phi,Nat.sub_eq_zero_of_le h]
  simp

lemma phi_b_next (b t : ℕ) :
    phi b t ≤ phi (b+1) t ∧ phi (b+1) t + b^2 ≤ phi b t + (b+1)^2 := by
  have e := phi_eq b t
  have e' := phi_eq (b+1) t
  by_cases h : b < t
  · rw [phi_zero (by omega : b+1 ≤ t),phi_zero h.le]
    exact ⟨le_rfl,by rw [zero_add,zero_add];exact Nat.pow_le_pow_left (by omega) _⟩
  rw [show b+1-t=b-t+1 by omega] at e'
  by_cases h2 : b < 2*t
  · rw [show b+1-2*t=0 by omega] at e'
    rw [show b-2*t=0 by omega] at e
    have := (show 2*(b-t)+1 ≤ b by omega)
    constructor <;> linarith only [e,e',this,Nat.zero_le (b-t)]
  · rw [show b+1-2*t=b-2*t+1 by omega] at e'
    have := (show 2*(b-t)=b+(b-2*t) by omega)
    constructor <;> linarith only [e,e',this,Nat.zero_le b]

lemma phi_mono_b (h : a ≤ b) (t : ℕ) : phi a t ≤ phi b t := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (phi_b_next b t).1

lemma phi_loss (h : a ≤ b) (t : ℕ) : phi b t + a^2 ≤ phi a t + b^2 := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => linarith only [ih,(phi_b_next b t).2]

lemma phi_t_next (b t : ℕ) : phi b (t+1) ≤ phi b t := by
  by_cases h : b ≤ t+1
  · rw [phi_zero h]
    omega
  have e := phi_eq b t
  have e' := phi_eq b (t+1)
  rw [show b-t=b-(t+1)+1 by omega] at e
  by_cases h2 : 2*t+2 ≤ b
  · rw [show b-2*t=b-2*(t+1)+2 by omega] at e
    have := (show b-2*(t+1)+1 ≤ b-(t+1) by omega)
    linarith only [e,e',this]
  · have := Nat.pow_le_pow_left (show b-2*t≤1 by omega) 2
    rw [show b-2*(t+1)=0 by omega] at e'
    linarith only [e,e',this,Nat.zero_le (b-(t+1))]

lemma phi_mono_t (b : ℕ) (h : s ≤ t) : phi b t ≤ phi b s := by
  induction t,h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (phi_t_next b t).trans ih

lemma phi_scale (k b t : ℕ) : phi (k*b) (k*t) = k^2*phi b t := by
  have e := phi_eq (k*b) (k*t)
  rw [show 2*(k*t) = k*(2*t) by ring,← Nat.mul_sub,← Nat.mul_sub] at e
  linarith only [e,congrArg (k^2 * ·) (phi_eq b t)]

lemma phi_spread (a b t : ℕ) :
    phi (a+b) t ≤ 4*a*b + phi (Nat.dist a b) t := by
  have he := phi_loss (show Nat.dist a b ≤ a+b by unfold Nat.dist;omega) t
  have hh : (a+b)^2 = 4*a*b+(Nat.dist a b)^2 := by
    unfold Nat.dist
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add]
      nlinarith only [congrArg (· ^2) (Nat.sub_add_cancel h),
        congrArg (a*·) (Nat.sub_add_cancel h)]
    · rw [Nat.sub_eq_zero_of_le h,add_zero]
      nlinarith only [congrArg (· ^2) (Nat.sub_add_cancel h),
        congrArg (b*·) (Nat.sub_add_cancel h)]
  omega

end Erdos272.Scale
