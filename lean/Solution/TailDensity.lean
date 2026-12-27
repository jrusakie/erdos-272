import Solution.SixResidues
namespace Erdos272.Density
open Finset Erdos272.Star Gaps

def tail (a b k : ℕ) := ∑ i ∈ range k, both a b (3+i)

lemma pair_term (a b j : ℕ) :
    18*j*(j+1)*both a b j ≤ a*b := by
  have he (d : ℕ) (hd : 6*j+5 ≤ d) : 36*j*(j+1)*productCount a b d ≤ a*b := by
    have hh := Nat.pow_le_pow_left hd 2
    have hu : 36*j*(j+1) ≤ d^2 := by linarith only [hh,Nat.zero_le j]
    exact (Nat.mul_le_mul_right _ hu).trans (count_le a b d)
  unfold both
  linarith only [he (6*j+5) le_rfl,he (6*j+7) (by omega)]

lemma telescoping (a b k : ℕ) : 54*(3+k)*tail a b k ≤ k*(a*b) := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    rw [show tail a b (k+1)=tail a b k + both a b (3+k) from sum_range_succ _ _]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3+k by omega)
    have h := Nat.mul_le_mul_left (k+4) ih
    linarith only [h,pair_term a b (3+k)]

lemma initial_terms (a b : ℕ) :
    10000*(∑ i ∈ range 3, both a b i) ≤ 809*(a*b) := by
  rw [show (3:ℕ)=2+1 by rfl,sum_range_succ,sum_range_succ,sum_range_one]
  unfold both
  norm_num only [Nat.reduceAdd,Nat.reduceMul]
  linarith only [count_le a b 5,count_le a b 7,count_le a b 11,count_le a b 13,
    count_le a b 17,count_le a b 19,Nat.zero_le (a*b)]

lemma both_bound (a b k : ℕ) :
    2000*(∑ i ∈ range k, both a b i) ≤ 199*(a*b) := by
  have hu : (∑ i ∈ range k, both a b i) ≤ ∑ i ∈ range (3+k), both a b i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) (fun _ _ _ ↦ Nat.zero_le _)
  rw [sum_range_add] at hu
  have ht : 54*tail a b k ≤ a*b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3+k by omega)
    linarith only [telescoping a b k,Nat.zero_le (a*b)]
  unfold tail at ht
  linarith only [hu,ht,initial_terms a b,Nat.zero_le (a*b)]

lemma partial_bound (a b k : ℕ) (hk : k ≤ b) :
    65536*harmonic a k ≤ 65536*17*a + a*b := by
  have hu := harmonic_cut a k 16
  norm_num at hu
  have hh := Nat.mul_le_mul hk (Nat.mul_div_le a 65536)
  linarith only [hu,hh]

theorem two_fifths (a b : ℕ) : 5*#(bad a b) ≤ 2*(a*b) + 172*(a+b) := by
  let k := min a b
  have h1 := (card_le_card (cover a b)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hs := sum_le_sum (s:=range k) (fun i _ ↦ slab_bound a b i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib] at hs
  have h2 := partial_bound a b k (min_le_right _ _)
  have h3 := partial_bound b a k (min_le_left _ _)
  unfold harmonic at h2 h3
  change #(bad a b) ≤ #(rejected a b) + ∑ i ∈ range k, #(slab a b i) at h1
  linarith only [h1,h2,h3,hs,reject_le a b,both_bound a b k,Nat.zero_le (a*b),Nat.zero_le a,
    Nat.zero_le b]

end Erdos272.Density
