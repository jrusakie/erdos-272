import Solution.Flow
namespace Erdos272.Gaps
open Finset
variable {F : Family} {n N h v D s a u : ℕ}

lemma triangle_sum (D : ℕ) : 2*(∑ i ∈ range D, (D-i)) = D*(D+1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    linarith only [ih]

lemma weighted_sum (n u D : ℕ) :
    2*(∑ i ∈ range D, (D-i)*toll n u (i+1)) ≤
      D*n*(4*harmonic n D + (D+1)*(2+u)) := by
  have hh : (∑ i ∈ range D, (D-i)*toll n u (i+1)) ≤
      ∑ i ∈ range D, (2*D*n*(n/(i+1))+(D-i)*(n*(2+u))) := by
    apply sum_le_sum
    intro i _
    unfold toll
    linarith only [Nat.mul_le_mul_right (n*(n/(i+1))) (Nat.sub_le D i)]
  rw [sum_add_distrib,← mul_sum,← sum_mul] at hh
  unfold harmonic
  linarith only [hh,congrArg (·*(n*(2+u))) (triangle_sum D)]

theorem triangular (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, s ≤ #S) (hu : n ≤ u*u) (hD : 0 < D)
    (ha : n + D + D*a ≤ (D+1)*s) :
    2*#F*a ≤ n*(4*harmonic n D + (D+1)*(2+u)) := by
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [← mul_assoc D]
  have he : D*a ≤ (D+1)*s-(n+D) := by omega
  have hh := (Nat.mul_le_mul_left #F he).trans (gap_inequality hf hm hn hl hu D)
  linarith only [Nat.mul_le_mul_left 2 hh,weighted_sum n u D]

lemma harmonic_block (n k r : ℕ) :
    harmonic n (k*(r+1)) ≤ harmonic n k + harmonic n r := by
  induction r with
  | zero => simp [harmonic]
  | succ r ih =>
    have hh : (∑ i ∈ range k, n/(k*(r+1)+i+1)) ≤ n/(r+1) := by
      have hl := sum_le_sum (s:=range k) (fun i _ ↦ Nat.div_le_div_left (a:=n)
        (show k*(r+1)+1 ≤ k*(r+1)+i+1 by omega) (by omega))
      rw [sum_const,card_range,smul_eq_mul] at hl
      apply hl.trans
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.mul_div_le _ _)
    rw [Nat.mul_succ k (r+1),harmonic,sum_range_add]
    apply (Nat.add_le_add ih hh).trans
    rw [add_assoc]
    conv_rhs => rhs; rw [harmonic,sum_range_succ]
    exact le_rfl

lemma harmonic_wide (n : ℕ) : 100*harmonic n 16384 ≤ 1085*n := by
  have hh := Stock.prefix_first 100000 n 512
  have hu := Stock.prefix_first 100000 n 31
  rw [show Stock.accumInv 100000 512 = 681916 by decide +kernel] at hh
  rw [show Stock.accumInv 100000 31 = 402744 by decide +kernel] at hu
  have hv := harmonic_block n 512 31
  rw [show 512*(31+1) = 16384 by rfl] at hv
  omega

lemma harmonic_12 (n : ℕ) (hv : 1732 ≤ v) :
    100*16384*harmonic n (12*v) ≤ (985*16384+1200*v)*n := by
  have he : 16384+(12*v-16384)=12*v := by omega
  have hh : (∑ i ∈ range (12*v-16384), n/(16384+i+1)) ≤ (12*v-16384)*(n/16384) := by
    refine le_trans (b:=∑ _ ∈ range (12*v-16384), n/16384)
      (sum_le_sum (fun i _ ↦ Nat.div_le_div_left (by omega) (by decide))) ?_
    rw [sum_const,card_range,smul_eq_mul]
  have h1 := harmonic_wide n
  unfold harmonic at *
  conv_lhs => rhs;rw [← he,sum_range_add]
  have h2 := Nat.mul_le_mul_left (12*v-16384) (Nat.mul_div_le n 16384)
  linarith only [hh,h1,h2,congrArg (·*n) he]

end Erdos272.Gaps
