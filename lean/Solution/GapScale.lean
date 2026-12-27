import Solution.GapUniform

namespace Erdos272.Duel
open Finset Gaps Intervals

/-- An exact common denominator. No factorial is evaluated. -/
def unit (n : ℕ) := (2*n+1).factorial
def rate (n t : ℕ) := unit n/t
def loss (n t : ℕ) := rate n t - rate n (t+1)
def fee (n k d : ℕ) := ∑ t ∈ Icc k (2*n/d), loss n t
noncomputable def price (n k : ℕ) (S : Row) :=
  ∑ d ∈ Icc 1 (2*n), fee n k d * #(starts S d)

variable {n k t d a b : ℕ} {S : Row}

lemma rate_exact (h : 0 < t) (hu : t ≤ 2*n+1) : rate n t * t = unit n :=
  Nat.div_mul_cancel (Nat.dvd_factorial h hu)

lemma rate_le (n : ℕ) (h : 0 < a) (hu : a ≤ b) : rate n b ≤ rate n a :=
  Nat.div_le_div_left hu h

lemma telescope (n : ℕ) (ha : 0 < a) (hb : a ≤ b+1) :
    (∑ t ∈ Icc a b, loss n t) + rate n (b+1) = rate n a := by
  induction b with
  | zero =>
    rw [Icc_eq_empty_of_lt ha,sum_empty,zero_add,show a = 1 by omega]
  | succ b ih =>
    by_cases h : a = b+1+1
    · rw [Icc_eq_empty_of_lt (by omega),sum_empty,zero_add,h]
    have hl : a ≤ b+1 := by omega
    have he : Icc a (b+1) = insert (b+1) (Icc a b) := by
      ext t
      simp only [mem_insert,mem_Icc]
      omega
    rw [he,sum_insert (by simp),loss]
    have h1 := rate_le n (show 0 < b+1 by omega) (Nat.le_succ _)
    change rate n (b+1+1) ≤ rate n (b+1) at h1
    have h2 := ih hl
    omega

lemma fee_lower (hk : 0 < k) (hd : 0 < d) :
    2*n*rate n k ≤ unit n*d + 2*n*fee n k d := by
  let b := 2*n/d
  have he : rate n k ≤ fee n k d + rate n (b+1) := by
    rcases le_total k (b+1) with h|h
    · exact (telescope n hk h).ge
    · exact (rate_le n (Nat.succ_pos b) h).trans (Nat.le_add_left _ _)
  have hl : 2*n < (b+1)*d := Nat.lt_mul_div_succ _ hd |>.trans_eq (mul_comm _ _)
  have hu : b ≤ 2*n := Nat.div_le_self _ _
  have hx := Nat.mul_le_mul_right (rate n (b+1)) hl.le
  have hy := rate_exact (n:=n) (Nat.succ_pos b) (Nat.succ_le_succ hu)
  linarith only [hx,Nat.mul_le_mul_left (2*n) he,congrArg (·*d) hy]

end Erdos272.Duel
