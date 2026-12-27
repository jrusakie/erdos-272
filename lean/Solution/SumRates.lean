import Solution.Pitch
import Mathlib.Data.Nat.Factorial.Basic

namespace Erdos272.Scale
open Finset Stock Gaps

variable {n d t z f g a C b : ℕ}

def allowance (n : ℕ) := harmonic n n + n

lemma large_zero (ht : 77*n ≤ 1000*t) (hb : b ≤ n) (hd : 12 < d) :
    phi b (d*t) = 0 := by
  have := Nat.mul_le_mul_right t (show 13 ≤ d by omega)
  exact phi_zero (by omega)

lemma full_price (ht : 77*n ≤ 1000*t) (hb : b ≤ n) (hd : 0 < d) :
    d^2*part b t d = M*phi b (d*t) := by
  rcases le_or_gt d 12 with h|h
  · rw [part,← mul_assoc,mul_comm (d^2),exact_rate hd h]
  · simp [part,large_zero ht hb h]

lemma extend_rate (ht : 77*n ≤ 1000*t) (hb : b ≤ n) (hd : 12 < d) :
    part b t d = 0 := by simp [part,large_zero ht hb hd]

lemma common_multiple (hd : 0 < d) (hz : d ∣ z)
    (hu : M*(4*d^2*f) ≤ M*(4*a)+d^2*g+M*(C*d*n)) :
    z^2*(4*M*f) ≤ 4*M*a*(z/d)^2 + z^2*g + z^2*M*C*(n/d+1) := by
  have he : z^2 = d^2*(z/d)^2 := by rw [← mul_pow,Nat.mul_div_cancel' hz]
  have h1 : d*n ≤ d^2*(n/d+1) := by
    have := (Nat.lt_mul_div_succ n hd).le
    rw [pow_two,mul_assoc]
    exact Nat.mul_le_mul_left d this
  have hh : M*(4*d^2*f) ≤ M*(4*a)+d^2*g+M*C*(d^2*(n/d+1)) := by
    apply hu.trans
    exact Nat.add_le_add_left (by rw [mul_assoc C,← mul_assoc];exact Nat.mul_le_mul_left _ h1) _
  rw [he]
  linarith only [Nat.mul_le_mul_left ((z/d)^2) hh]

lemma common_sum (n a C : ℕ) (f g : ℕ → ℕ)
    (hu : ∀ d, 0 < d → d ≤ n → M*(4*d^2*f d) ≤ M*(4*a)+d^2*g d+M*(C*d*n)) :
    4*M*total f n ≤ 4*coeff*a + total g n + M*C*allowance n := by
  let z := n.factorial
  have hz : 0 < z^2 := pow_pos (Nat.factorial_pos _) _
  have by_sum := sum_le_sum (s:=range n)
    (f:=fun i ↦ z^2*(4*M*f (i+1)))
    (g:=fun i ↦ 4*M*a*(z/(i+1))^2 + z^2*g (i+1) + z^2*M*C*(n/(i+1)+1))
    (fun i hi ↦ common_multiple (by omega)
      (Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi))
      (hu (i+1) (by omega) (mem_range.mp hi)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at by_sum
  have hq : M*squares z n ≤ coeff*z^2 := by
    have he : 1000*coeff = 1646*M := by linarith only [coeff_eq]
    linarith only [Nat.mul_le_mul_left M (squares_bound z n),congrArg (· * z^2) he]
  change z^2*(4*M*∑ i ∈ range n, f (i+1)) ≤ 4*M*a*squares z n +
    z^2*(∑ i ∈ range n, g (i+1)) + z^2*M*C*allowance n at by_sum
  apply Nat.le_of_mul_le_mul_left _ hz
  rw [total_eq,total_eq]
  linarith only [by_sum,Nat.mul_le_mul_left a hq]

lemma truncate {g : ℕ → ℕ} (hn : 12 ≤ n) (hg : ∀ d, 12 < d → g d = 0) :
    total g n = total g 12 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k h ih => rw [total,ih,hg (k+1) (by omega),add_zero]

lemma allowance_bound (hn : 10000000000 ≤ n) :
    250000000 * allowance n ≤ n^2 := by
  have hu := harmonic_cut n n 32
  norm_num at hu
  have hh := Nat.mul_div_le n 4294967296
  unfold allowance
  linarith only [hu,Nat.mul_le_mul_left n hh,Nat.mul_le_mul_left n hn,Nat.zero_le n]

end Erdos272.Scale
