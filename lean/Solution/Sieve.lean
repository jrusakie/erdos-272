import Solution.Small
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- A sieve for ordered, distinct, noncoprime pairs.  Only the four
   smallest primes need to be singled out. -/
namespace Erdos272.Star
open Finset

abbrev segment (v : ℕ) := Icc 1 v

@[simp]
lemma segment_card (v : ℕ) : #(segment v) = v := by
  simp [segment,Nat.card_Icc]

def misses (v : ℕ) : Finset (ℕ × ℕ) :=
  (segment v).offDiag.filter fun p ↦ ¬ Nat.Coprime p.1 p.2

private def pairs (v d : ℕ) : Finset (ℕ × ℕ) :=
  ((segment (v/d)).offDiag).image fun t ↦ (d*t.1,d*t.2)

private def count (v d : ℕ) := (v/d) * (v/d - 1)

private lemma pairs_card (v d : ℕ) : #(pairs v d) ≤ count v d := by
  unfold pairs count
  apply card_image_le.trans
  rw [offDiag_card,segment_card,Nat.mul_sub,Nat.mul_one]

private lemma divides {v d x y : ℕ} (h : (x,y) ∈ (segment v).offDiag)
    (hd : 0 < d) (hx : d ∣ x) (hy : d ∣ y) : (x,y) ∈ pairs v d := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  simp only [mem_offDiag,segment,mem_Icc] at h
  refine mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨?_,?_,?_⟩,rfl⟩
  · exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h.1.1,
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h.1.2)⟩
  · exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h.2.1.1,
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h.2.1.2)⟩
  · exact fun hij ↦ h.2.2 (congrArg (d * ·) hij)

private lemma cover (v : ℕ) :
    misses v ⊆ (pairs v 2 ∪ pairs v 3) ∪ (pairs v 5 ∪ pairs v 7) ∪
      (range v).biUnion (fun i ↦ pairs v (2*(i+5)+1)) := by
  rintro ⟨x,y⟩ h
  obtain ⟨ho,hn⟩ := mem_filter.mp h
  have hx := mem_Icc.mp (mem_offDiag.mp ho).1
  change 1 ≤ x ∧ x ≤ v at hx
  change ¬x.gcd y = 1 at hn
  have hpos := Nat.gcd_pos_of_pos_left y hx.1
  have hle := Nat.le_of_dvd hx.1 (Nat.gcd_dvd_left x y)
  have he : ∀ d : ℕ, 0 < d → d ∣ x.gcd y → (x,y) ∈ pairs v d :=
    fun d hd hdiv ↦ divides ho hd (hdiv.trans (Nat.gcd_dvd_left x y))
      (hdiv.trans (Nat.gcd_dvd_right x y))
  simp only [mem_union,mem_biUnion,mem_range]
  by_cases h2 : 2 ∣ x.gcd y
  · exact Or.inl (Or.inl (Or.inl (he _ (by decide) h2)))
  by_cases h3 : 3 ∣ x.gcd y
  · exact Or.inl (Or.inl (Or.inr (he _ (by decide) h3)))
  by_cases h5 : 5 ∣ x.gcd y
  · exact Or.inl (Or.inr (Or.inl (he _ (by decide) h5)))
  by_cases h7 : 7 ∣ x.gcd y
  · exact Or.inl (Or.inr (Or.inr (he _ (by decide) h7)))
  have h11 : 11 ≤ x.gcd y := by
    by_contra! hlo
    generalize x.gcd y = g at hpos hn h2 h3 h5 h7 hlo
    interval_cases g <;> solve | norm_num at hn | norm_num at h2 | norm_num at h3 | norm_num at h5 | norm_num at h7
  right
  refine ⟨x.gcd y / 2 - 5,by omega,?_⟩
  rw [show 2*(x.gcd y / 2 - 5+5)+1 = x.gcd y by omega]
  exact he _ hpos dvd_rfl

private lemma sieve (v : ℕ) : #(misses v) ≤ count v 2 + count v 3 +
    (count v 5 + count v 7) + ∑ i ∈ range v, count v (2*(i+5)+1) := by
  apply (card_le_card (cover v)).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ((card_union_le _ _).trans ?_) (card_biUnion_le.trans ?_)
  · exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (pairs_card _ _)
      (pairs_card _ _))) ((card_union_le _ _).trans (Nat.add_le_add (pairs_card _ _)
      (pairs_card _ _)))
  · exact sum_le_sum fun _ _ ↦ pairs_card _ _

private lemma small_bound (v d : ℕ) : d*d*count v d ≤ v*(v-d) := by
  have h := Nat.mul_div_le v d
  have hs : d*(v/d-1) ≤ v-d := by
    rw [Nat.mul_sub,Nat.mul_one]
    exact Nat.sub_le_sub_right h d
  unfold count
  calc
    _ = (d*(v/d)) * (d*(v/d-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul h hs

private lemma tail_term (v j : ℕ) (hj : 5 ≤ j) :
    j * (j+1) * (4 * count v (2*j+1)) ≤ (v-5)^2 := by
  set q := v / (2*j+1) with hq
  have h : (2*j+1)*q ≤ v := Nat.mul_div_le _ _
  unfold count
  rw [← hq]
  by_cases h0 : q = 0
  · simp [h0]
  have h1 : (2*j+1)*(2*q-1) ≤ 2*(v-5) := by
    rw [Nat.mul_sub,Nat.mul_one,show (2*j+1)*(2*q) = 2*((2*j+1)*q) by ring]
    omega
  have h2 : 4*j*(j+1) ≤ (2*j+1)^2 := by nlinarith
  have h3 : 4*q*(q-1) ≤ (2*q-1)^2 := by
    have := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    rw [show 2*q-1 = 2*(q-1)+1 by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    _ = 4*j*(j+1)*(4*q*(q-1)) := by ring
    _ ≤ (2*j+1)^2 * (2*q-1)^2 := Nat.mul_le_mul h2 h3
    _ = ((2*j+1)*(2*q-1))^2 := by ring
    _ ≤ (2*(v-5))^2 := Nat.pow_le_pow_left h1 _
    _ = _ := by ring

private lemma telescope {x j a : ℕ} (hj : 0 < j) (h : j*(j+1)*a ≤ x) :
    a + x/(j+1) ≤ x/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j+1 by omega)
  calc
    _ = j*(j+1)*a + j*(x/(j+1)*(j+1)) := by ring
    _ ≤ x + j*x := Nat.add_le_add h (Nat.mul_le_mul_left j (Nat.div_mul_le_self x _))
    _ = _ := by ring

private lemma tail_bound (v k : ℕ) :
    4 * (∑ i ∈ range k, count v (2*(i+5)+1)) + (v-5)^2/(k+5) ≤ (v-5)^2/5 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.mul_add]
    have ht := telescope (show 0 < k+5 by omega) (tail_term v (k+5) (by omega))
    rw [show k.succ + 5 = k+5+1 by omega]
    omega

private lemma combine (v : ℕ) (hv : 9 ≤ v) :
    2 * #(misses v) ≤ (v-2)^2 := by
  apply (Nat.mul_le_mul_left 2 (sieve v)).trans
  have a := small_bound v 2
  have b := small_bound v 3
  have c := small_bound v 5
  have d := small_bound v 7
  have e := (Nat.le_div_iff_mul_le (show 0 < 5 by decide)).mp
    (le_trans (Nat.le_add_right _ _) (tail_bound v v))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hv
  simp only [show 9+m-2 = m+7 by omega,show 9+m-3 = m+6 by omega,show 9+m-5 = m+4 by omega,
    show 9+m-7 = m+2 by omega] at a b c d e ⊢
  nlinarith

theorem misses_bound (v : ℕ) : 2 * #(misses v) ≤ (v-2)^2 := by
  by_cases h : 9 ≤ v
  · exact combine v h
  apply (Nat.mul_le_mul_left 2 (sieve v)).trans
  interval_cases v <;> decide +kernel

end Erdos272.Star
