import Solution.GapWeight

namespace Erdos272.Gaps
open Finset

def harmonic (n D : ℕ) := ∑ i ∈ range D, n/(i+1)

lemma harmonic_double (n D : ℕ) : harmonic n (D+D) ≤ harmonic n D + n := by
  unfold harmonic
  rw [sum_range_add]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ ∈ range D, n/(D+1) :=
      sum_le_sum (fun i _ ↦ Nat.div_le_div_left (by omega) (by omega))
    _ = D*(n/(D+1)) := by rw [sum_const,card_range,smul_eq_mul]
    _ ≤ _ := (Nat.mul_le_mul_right _ (show D ≤ D+1 by omega)).trans (Nat.mul_div_le _ _)

lemma harmonic_power (n k : ℕ) : harmonic n (2^k) ≤ (k+1)*n := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    rw [pow_succ,mul_two,(show k+1+1 = (k+1).succ by rfl),Nat.succ_mul (k+1)]
    exact (harmonic_double _ _).trans (Nat.add_le_add_right ih n)

lemma harmonic_cut (n D k : ℕ) :
    harmonic n D ≤ (k+1)*n + D*(n/(2^k)) := by
  have hh : harmonic n D ≤ harmonic n (2^k+D) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
    exact fun _ _ _ ↦ Nat.zero_le _
  apply hh.trans
  rw [harmonic,sum_range_add]
  apply Nat.add_le_add (harmonic_power n k)
  conv_rhs => rw [← card_range D,← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun i _ ↦ Nat.div_le_div_left (by omega) (pow_pos (by decide : 0 < (2:ℕ)) k))

variable {F : Family} {n u s : ℕ}

theorem gap_inequality (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, s ≤ #S) (hu : n ≤ u*u) (D : ℕ) :
    #F*((D+1)*s-(n+D)) ≤ ∑ i ∈ range D, (D-i)*toll n u (i+1) :=
  (count_bound hf hl D).trans
    (sum_le_sum fun _ _ ↦ Nat.mul_le_mul_left _ (pitch_bound hf hm hn hu (by omega)))

theorem long_bound (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, s ≤ #S) (hu : n ≤ u*u) (D : ℕ) :
    #F*((D+1)*s-(n+D)) ≤ D*n*(2*harmonic n D + D*(2+u)) := by
  apply (gap_inequality hf hm hn hl hu D).trans
  calc
    _ ≤ ∑ i ∈ range D, D*n*(2*(n/(i+1)) + (2+u)) := by
      apply sum_le_sum
      intro i _
      unfold toll
      rw [mul_add 2 _ 1,mul_one,add_assoc,mul_assoc D]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,harmonic,sum_const,card_range,smul_eq_mul]

theorem long_average (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, s ≤ #S) (hu : n ≤ u*u)
    (D a : ℕ) (hD : 0 < D) (ha : n + D + D*a ≤ (D+1)*s) :
    #F*a ≤ n*(2*harmonic n D + D*(2+u)) := by
  have he : D*a ≤ (D+1)*s-(n+D) := by omega
  have hh := (Nat.mul_le_mul_left #F he).trans (long_bound hf hm hn hl hu D)
  rw [mul_left_comm #F D,mul_assoc D] at hh
  exact Nat.le_of_mul_le_mul_left hh hD

end Erdos272.Gaps
