import Solution.SummitDense
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

def raw (b v i : ℕ) := min (1000000/(b-i-1)) (1000*v/(i+1))
def rate (N b v i : ℕ) := raw b v i - roundUp 1000000 N
def discount (N b e v i : ℕ) := 2*(1000-e)*rate N b v i/1000
def saving (N b e v q : ℕ) := Scale.total (discount N b e v) q

lemma rate_aux (h0 : 0 < N) (hn : N ≤ n) (ht : 0 < t)
    (hh : k*t*n ≤ 1000000*r) : (k-roundUp 1000000 N)*n ≤ 1000000*(r/t) := by
  by_cases hk : k ≤ roundUp 1000000 N
  · rw [Nat.sub_eq_zero_of_le hk,zero_mul];omega
  apply Nat.le_of_mul_le_mul_left _ ht
  have he : 1000000 ≤ roundUp 1000000 N*n := by
    rw [mul_comm]
    exact (round_ge h0 _).trans (Nat.mul_le_mul_right _ hn)
  have h1 := Nat.mul_le_mul_left t he
  rw [Nat.sub_mul]
  have hu := Nat.lt_mul_div_succ r ht
  have hv := Nat.mul_le_mul_right n (le_of_not_ge hk)
  rw [Nat.mul_sub]
  have hf := Nat.mul_le_mul_left t hv
  have hz : t*(k*n) ≤ t*(roundUp 1000000 N*n)+t*(1000000*(r/t)) := by
    linarith only [h1,hu,hh]
  omega

lemma rate_bound (h0 : 0 < N) (hn : N ≤ n) (hb : m ≤ b) (hi : i+2 ≤ m) (v : ℕ) :
    rate N b v i*n ≤ 1000000*min (n/(m-i-1)) (reach n v/(i+1)) := by
  rw [rate,← min_mul_mul_left]
  apply le_min
  · apply rate_aux h0 hn (by omega)
    have ht : raw b v i*(m-i-1) ≤ 1000000 :=
      (Nat.mul_le_mul (min_le_left _ _) (show m-i-1 ≤ b-i-1 by omega)).trans
        (by rw [mul_comm];exact Nat.mul_div_le _ _)
    exact Nat.mul_le_mul_right _ ht
  · apply rate_aux h0 hn (by omega)
    have ht : raw b v i*(i+1) ≤ 1000*v :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (by rw [mul_comm];exact Nat.mul_div_le _ _)
    unfold reach
    linarith only [Nat.mul_le_mul_right n ht,Nat.lt_mul_div_succ (v*n) (by decide : 0 < 1000)]

lemma discount_bound (h0 : 0 < N) (hn : N ≤ n) (hb : m ≤ b) (hi : i+2 ≤ m)
    (e v : ℕ) :
    discount N b e v i*n^2 ≤ 1000000*rebate n (slack n e) (reach n v) i (m-i) := by
  have h1 : (1000-e)*n ≤ 1000*(n-slack n e) := by
    unfold slack
    rw [Nat.sub_mul,Nat.mul_sub]
    have := Nat.mul_div_le (e*n) 1000
    omega
  have h2 := rate_bound h0 hn hb hi v
  have h3 : 1000*discount N b e v i ≤ 2*(1000-e)*rate N b v i := Nat.mul_div_le _ _
  unfold rebate
  linarith only [Nat.mul_le_mul h1 h2,Nat.mul_le_mul_right (n^2) h3]

end Erdos272.Integral
