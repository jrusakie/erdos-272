import Solution.TollRoot
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}
variable {N M L V W D : ℕ}

def roundUp (a b : ℕ) := a/b+1

lemma round_ge (hb : 0 < b) (a : ℕ) : a ≤ b*roundUp a b := (Nat.lt_mul_div_succ a hb).le

def harmonicOK (L M a q : ℕ) : Prop :=
  (L=7 ∧ M < 513*(a-q-1)) ∨ (L=9 ∧ M < 2049*(a-q-1)) ∨ L=14

lemma h9 (n : ℕ) : harmonic n 2048 ≤ 9*n := by
  have hh : harmonic n 3 ≤ 2*n := by
    unfold harmonic
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
    omega
  have hu := harmonic_block n 512 3
  rw [show 512*(3+1) = 2048 by rfl] at hu
  linarith only [hu,hh,Cross.Solver.harmonic_head n]

lemma hscale (hc : harmonicOK L M a q) (ha : 3*q+2 ≤ a)
    (hi : i ≤ q) (hm : a ≤ m) (hu : n ≤ M) (hn : n ≤ 94000) :
    harmonic n (n/(m-i-1)) ≤ L*n := by
  have hdiv : n/(m-i-1) ≤ n/(a-q-1) := Nat.div_le_div_left (by omega) (by omega)
  rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩|rfl
  · have hh : n/(a-q-1) < 513 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    apply le_trans _ (Cross.Solver.harmonic_head n)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _
  · have hh : n/(a-q-1) < 2049 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    apply le_trans _ (h9 n)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _
  exact Faults.harmonic14 n ((Nat.div_le_self _ _).trans hn)

def upperFee (N L V W i : ℕ) :=
  roundUp (1000000*(2*N*W+4*(i+1)^2*W+i*N+4*(i+1)*L*V*W)) (N*V*W)

lemma linear_fee (h0 : 0 < N) (hn : N ≤ n) (hv : 0 < V) (hw : 0 < W)
    (hv' : V*D ≤ n) (hw' : W*k ≤ n) (hh : t ≤ L*n) :
    1000000*(D*(2*n+4*(i+1)^2+i*k)+4*(i+1)*t) ≤ upperFee N L V W i*n^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N*V*W by positivity)
  have he : N*V*W*(D*(2*n+4*(i+1)^2+i*k)+4*(i+1)*t) ≤
      (2*N*W+4*(i+1)^2*W+i*N+4*(i+1)*L*V*W)*n^2 := by
    have h1 := Nat.mul_le_mul_right (2*N*W*n) hv'
    have h2 := Nat.mul_le_mul_right (4*(i+1)^2*W) (Nat.mul_le_mul hn hv')
    have h3 := Nat.mul_le_mul_right (i*N) (Nat.mul_le_mul hv' hw')
    have h4 := Nat.mul_le_mul_right (4*(i+1)*V*W) (Nat.mul_le_mul hn hh)
    linarith only [h1,h2,h3,h4]
  unfold upperFee
  have hq := round_ge (show 0 < N*V*W by positivity)
    (1000000*(2*N*W+4*(i+1)^2*W+i*N+4*(i+1)*L*V*W))
  linarith only [he,Nat.mul_le_mul_right (n^2) hq]

def unitFee (N L a i : ℕ) := upperFee N L (a-i-1) (a-i-i-1) i
def sumFee (N L a q : ℕ) := Scale.total (unitFee N L a) q

lemma units (hc : harmonicOK L M a q) (ha : 3*q+2 ≤ a) (hm : a ≤ m)
    (h0 : 0 < N) (hn : N ≤ n) (hu : n ≤ M) (hn' : n ≤ 94000) :
    1000000*addition n m q ≤ sumFee N L a q*n^2 := by
  rw [addition,sumFee,Cross.Solver.total_segment,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have hq := (mem_Icc.mp hi).2
  unfold unitFee Core.total
  apply linear_fee h0 hn (by omega) (by omega) _ _ (hscale hc ha hq hm hu hn')
  · exact (Nat.mul_le_mul_right _ (show a-i-1 ≤ m-i-1 by omega)).trans (Nat.mul_div_le _ _)
  · exact (Nat.mul_le_mul_right _ (show a-i-i-1 ≤ m-i-i-1 by omega)).trans (Nat.mul_div_le _ _)

end Erdos272.Integral

