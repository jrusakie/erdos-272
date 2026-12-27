import Solution.SquareSum

namespace Erdos272.Stock
open Finset Gaps

variable {N k d : ℕ}

lemma price_first (b N : ℕ) (hd : 0 < d) :
    b*(N/d) ≤ (b/d+1)*N := by
  apply (Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ b hd).le).trans
  rw [mul_comm d, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

def accumInv (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accumInv b k + (b/(k+1)+1)

lemma prefix_first (b N k : ℕ) :
    b*harmonic N k ≤ (accumInv b k)*N := by
  induction k with
  | zero => simp [harmonic,accumInv]
  | succ k ih =>
    rw [harmonic,sum_range_succ,mul_add,accumInv,add_mul]
    exact Nat.add_le_add ih (price_first b N (by omega))

lemma cap_tail (N k j : ℕ) (hk : 0 < k) (hle : k ≤ j) :
    8 * (∑ i ∈ range j, quota (N/(i+1))) + (3*N^2)/j ≤
    8 * (∑ i ∈ range k, quota (N/(i+1))) + (3*N^2)/k := by
  induction j,hle using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [sum_range_succ,Nat.mul_add]
    have := step_quota N j (hk.trans_le h)
    omega

lemma head_bound (hu : 2*k ≤ N) :
    4*((∑ i ∈ range k, quota (N/(i+1))) + 2*k) ≤ squares N k + 4*harmonic N k := by
  have he : 2*k = ∑ _ ∈ range k, (2:ℕ) := by rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm]
  unfold squares harmonic
  rw [he,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have ht := mem_range.mp hi
  have hh : 2 ≤ N/(i+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  unfold quota
  omega

lemma fit (h : 48 ≤ N) : 60*(stock N + 48) ≤ 25*N^2 + 183*N := by
  have ht := cap_tail N 24 (N/2) (by decide) (by omega)
  have he := head_bound (N:=N) (k:=24) (by omega)
  have hh := prefix_first 1000000 N 24
  have hs := inv_squares N 1000000 24
  have hl : 6*N ≤ 3*N^2/(N/2) := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by linarith only [Nat.mul_le_mul_left N (show 2*(N/2) ≤ N by omega)])
  have hu : 24*(3*N^2/24) ≤ 3*N^2 := Nat.mul_div_le _ _
  rw [show invPrefix 1000000 24 = 1604142 by decide +kernel] at hs
  rw [show accumInv 1000000 24 = 3775976 by decide +kernel] at hh
  unfold stock
  linarith only [ht,he,hh,hs,hl,hu,Nat.zero_le N,Nat.zero_le (N^2)]

end Erdos272.Stock
