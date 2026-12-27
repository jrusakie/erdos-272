import Solution.LongRows

namespace Erdos272.Stock
open Finset
open Erdos272.Gaps

def squares (n D : ℕ) := ∑ i ∈ range D, (n/(i+1))^2
def invPrice (b d : ℕ) := b / d^2 + 1
def invPrefix (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => invPrefix b k + invPrice b (k+1)

lemma inv_square (n b : ℕ) {d : ℕ} (hd : 0 < d) :
    b*(n/d)^2 ≤ invPrice b d*n^2 := by
  have hh : b ≤ invPrice b d * d^2 := (Nat.lt_mul_div_succ b (by positivity : 0 < d^2)).le.trans_eq
    (mul_comm _ _)
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) 2)

lemma inv_squares (n b k : ℕ) : b*squares n k ≤ invPrefix b k * n^2 := by
  induction k with
  | zero => simp [squares,invPrefix]
  | succ k ih =>
    rw [squares,sum_range_succ,mul_add,invPrefix,add_mul]
    exact Nat.add_le_add ih (inv_square n b (by omega))

lemma telescoping_step (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n/(d+1))^2 + n^2/(d+1) ≤ n^2/d := by
  have he : (d+1)*(n/(d+1))^2 ≤ n^2/(d+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
    rw [mul_right_comm,← sq,← mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_div_le _ _) 2
  have hl := (Nat.mul_le_mul_right ((n/(d+1))^2) (Nat.le_succ d)).trans he
  apply (Nat.le_div_iff_mul_le hd).mpr
  have hu := Nat.mul_div_le (n^2) (d+1)
  nlinarith only [hl,hu]

lemma telescoping (n : ℕ) {k D : ℕ} (hk : 0 < k) (hle : k ≤ D) :
    squares n D + n^2/D ≤ squares n k + n^2/k := by
  induction D,hle using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih =>
    rw [squares,sum_range_succ,add_assoc]
    exact (Nat.add_le_add_left (telescoping_step n (hk.trans_le h)) _).trans ih

lemma squares_bound (n D : ℕ) : 1000*squares n D ≤ 1646*n^2 := by
  have hs : squares n D ≤ squares n 32 + n^2/32 := by
    rcases le_total 32 D with h|h
    · exact (Nat.le_add_right _ _).trans (telescoping n (by decide) h)
    · apply (show squares n D ≤ squares n 32 from
        sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ Nat.zero_le _)).trans
      exact Nat.le_add_right _ _
  have ht := inv_squares n 1000000 32
  have hu : invPrefix 1000000 32 ≤ 1614750 := by decide +kernel
  have hv := ht.trans (Nat.mul_le_mul_right _ hu)
  have hw := Nat.mul_div_le (n^2) 32
  linarith only [hs,hv,hw]

lemma stock_sharp (N : ℕ) :
    4000*stock N ≤ 1646*N^2 + 4000*harmonic N (N/2) := by
  have he : 4*stock N ≤ squares N (N/2) + 4*harmonic N (N/2) := by
    unfold stock squares harmonic
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold quota
    omega
  linarith only [he,squares_bound N (N/2)]

end Erdos272.Stock
