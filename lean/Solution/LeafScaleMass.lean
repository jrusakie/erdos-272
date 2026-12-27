import Solution.LeafScaleLoss
namespace Erdos272.Cross.Solver
open Finset Balance Scale Stock Gaps Erdos272.Star
variable {L R D m s Z u N n e t w l k i d b : ℕ}

def shorten (e L d : ℕ) := if e=2 ∧ d=2 then 0 else L/d
def sumCoef (e : ℕ) := if e=2 then 1396 else 1646

lemma discount (e L : ℕ) (hk : 2 ≤ k) :
    (∑ d ∈ segment k, (shorten e L d)^2) + (if e=2 then (L/2)^2 else 0) = squares L k := by
  rw [← total_segment]
  induction k,hk using Nat.le_induction with
  | base =>
    rw [squares,sum_range_succ,sum_range_succ,total,total,total]
    by_cases he : e=2 <;> simp [shorten,he]
  | succ k h ih =>
    rw [total,add_right_comm,ih,squares,squares,sum_range_succ,shorten,ite_eq_right (by omega)]

lemma sum_squares (hn : 1000 ≤ N) (hl : L ≤ N) (e : ℕ) :
    1000*(∑ d ∈ segment (N+1), (shorten e L d)^2) ≤ sumCoef e*L^2 + N^2 := by
  have hs := squares_bound L (N+1)
  rw [← discount e L (by omega : 2 ≤ N+1)] at hs
  unfold sumCoef
  by_cases he : e=2
  · rw [ite_eq_left he] at hs ⊢
    have hh := diff_sq (x:=L) (y:=2*(L/2)) (z:=1) (by omega) (by omega)
    linarith only [hs,hh,Nat.mul_le_mul (show 500 ≤ N by omega) hl]
  rw [ite_eq_right he] at hs ⊢
  omega

set_option maxRecDepth 8192 in
lemma harmonic_head (L : ℕ) : harmonic L 512 ≤ 7*L := by
  have hh := prefix_first 100000 L 512
  rw [show accumInv 100000 512 = 681916 by decide +kernel] at hh
  omega

lemma harmonic_cost (hn : 1000 ≤ N) (L : ℕ) : 1000*harmonic L (N+1) ≤ 9*N*L := by
  have hh : harmonic L (N+1) ≤ harmonic L (512+(N+1)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) fun _ _ _ ↦ Nat.zero_le _
  have hb : (∑ i ∈ range (N+1), L/(512+i+1)) ≤ (N+1)*(L/512) := by
    refine le_trans (b:=∑ _ ∈ range (N+1), L/512) (sum_le_sum (fun i _ ↦ ?_)) ?_
    · exact Nat.div_le_div_left (by omega) (by decide)
    rw [sum_const,card_range,smul_eq_mul]
  have ha := harmonic_head L
  unfold harmonic at *
  conv_rhs at hh => rw [sum_range_add]
  linarith only [hh,hb,ha,Nat.mul_le_mul_right L hn,
    Nat.mul_le_mul (show 1000*(N+1) ≤ 2*N*512 by omega) (le_refl (L/512)),
    Nat.mul_le_mul_left N (Nat.mul_div_le L 512)]

lemma sum_first (hn : 1000 ≤ N) (e L : ℕ) :
    1000*(∑ d ∈ segment (N+1), shorten e L d) ≤ 9*N*L := by
  rw [← total_segment,total_eq]
  exact (Nat.mul_le_mul_left _ (sum_le_sum (s:=range (N+1)) (g:=fun i ↦ L/(i+1))
    (fun _ _ ↦ by unfold shorten;split <;> simp))).trans (harmonic_cost hn L)

end Erdos272.Cross.Solver
