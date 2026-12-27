import Solution.Summit
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}

set_option maxRecDepth 8192 in
lemma h220 (hc : M < 221*(a-q-1)) (ha : 3*q+2 ≤ a)
    (hi : i ≤ q) (hm : a ≤ m) (hu : n ≤ M) :
    harmonic n (n/(m-i-1)) ≤ 6*n := by
  have hh := prefix_first 100000 n 220
  rw [show accumInv 100000 220 = 597428 by decide +kernel] at hh
  have he : n/(m-i-1) < 221 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  apply le_trans (b:=harmonic n 220) _ (by omega)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _

def hOK (L M a q : ℕ) : Prop := harmonicOK L M a q ∨ L=6 ∧ M<221*(a-q-1)

lemma refined (hc : hOK L M a q) (ha : 3*q+2 ≤ a) (hm : a ≤ m)
    (h0 : 0 < N) (hn : N ≤ n) (hu : n ≤ M) (hn' : n ≤ 94000) :
    1000000*addition n m q ≤ sumFee N L a q*n^2 := by
  rcases hc with h|⟨rfl,h⟩
  · exact units h ha hm h0 hn hu hn'
  rw [addition,sumFee,Cross.Solver.total_segment,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have hq := (mem_Icc.mp hi).2
  unfold unitFee Core.total
  apply linear_fee h0 hn (by omega) (by omega) _ _ (h220 h ha hq hm hu)
  · exact (Nat.mul_le_mul_right _ (show a-i-1 ≤ m-i-1 by omega)).trans (Nat.mul_div_le _ _)
  · exact (Nat.mul_le_mul_right _ (show a-i-i-1 ≤ m-i-i-1 by omega)).trans (Nat.mul_div_le _ _)


def twoFee (N b q : ℕ) := roundUp (1000000*(b^2*(18+q))) (18*N)
def allFee (M a q : ℕ) := roundUp (1000000*(M+168*q)) (a*(a-1))
def minFee (N M a b q : ℕ) := min (twoFee N b q) (min (oneFee N a q) (allFee M a q))

lemma two_scaled (hn : N ≤ n) (hb : m ≤ b) (h0 : 0 < N)
    (hx : k ≤ m^2*(n+q*(n/18))) : 1000000*k ≤ twoFee N b q*n^2 := by
  apply scale_fee (by positivity)
  have he := Nat.mul_le_mul_right (n+q*(n/18)) (Nat.pow_le_pow_left hb 2)
  have ht : 18*(n+q*(n/18)) ≤ (18+q)*n := by
    linarith only [Nat.mul_le_mul_left (q) (Nat.mul_div_le n 18)]
  linarith only [Nat.mul_le_mul_left (18*N) (hx.trans he),
    Nat.mul_le_mul_left (b^2) (Nat.mul_le_mul hn ht)]


lemma spread_scaled (hu : n ≤ M) (ha : a ≤ m) (h1 : 2 ≤ a)
    (hx : m*(m-1)*k ≤ n^2*(n+168*q)) : 1000000*k ≤ allFee M a q*n^2 := by
  apply scale_fee (show 0 < a*(a-1) from Nat.mul_pos (by omega) (by omega))
  rw [mul_comm (M+168*q)]
  exact ((Nat.mul_le_mul_right k (Nat.mul_le_mul ha (Nat.sub_le_sub_right ha 1))).trans hx).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hu _))

lemma Summit.min_cost (p : Summit F n h m) (h0 : 0 < N) (hn : N ≤ n)
    (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b) (h1 : 2 ≤ a) (q : ℕ) :
    1000000*paid q (Omits (crooked F) h) ≤ minFee N M a b q*n^2 := by
  obtain ⟨hd,hv,hw⟩ := p.cost q
  unfold minFee
  rw [← min_mul_mul_right,← min_mul_mul_right]
  exact le_min (two_scaled hn hb h0 hd)
    (le_min (axis_scaled hn ha h1 h0 hv) (spread_scaled hu ha h1 hw))

end Erdos272.Integral
