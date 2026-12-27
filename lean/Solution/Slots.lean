import Solution.ShortRank

namespace Erdos272.Stock
open Finset
def quota (k : ℕ) := k^2 / 4 + k - 2
def stock (N : ℕ) := ∑ i ∈ range (N/2), quota (N/(i+1))

def slots (a b : ℕ) := (range (a+1) ×ˢ range (b+1)).filter fun t ↦ 2 ≤ t.1+t.2

lemma quota_mono {a b : ℕ} (h : a ≤ b) : quota a ≤ quota b := by
  have := Nat.pow_le_pow_left h 2
  unfold quota
  omega

lemma left_zero (b : ℕ) : #(slots 0 b) ≤ quota b := by
  have hsub : slots 0 b ⊆ (Icc 2 b).image (fun j ↦ (0,j)) := by
    rintro ⟨i,j⟩ h
    simp only [slots,mem_filter,mem_product,mem_range] at h
    exact mem_image.mpr ⟨j,mem_Icc.mpr (by omega),Prod.ext (by change 0=i; omega) rfl⟩
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  rw [Nat.card_Icc]
  by_cases hb : 2 ≤ b
  · have := Nat.pow_le_pow_left hb 2
    unfold quota
    norm_num at this
    omega
  · omega

lemma right_zero (a : ℕ) : #(slots a 0) ≤ quota a := by
  have hsub : slots a 0 ⊆ (slots 0 a).image Prod.swap := by
    rintro ⟨i,j⟩ h
    simp only [slots,mem_filter,mem_product,mem_range] at h
    exact mem_image.mpr ⟨(j,i),by simp only [slots,mem_filter,mem_product,mem_range]; omega,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (left_zero _))

lemma slots_bound (a b : ℕ) : #(slots a b) ≤ quota (a+b) := by
  rcases Nat.eq_zero_or_pos a with h|ha
  · simpa [h] using left_zero b
  rcases Nat.eq_zero_or_pos b with h|hb
  · simpa [h] using right_zero a
  let D : Finset (ℕ × ℕ) := {(0,0),(0,1),(1,0)}
  have hd : #D = 3 := by decide
  have hdis : Disjoint (slots a b) D := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h he
    have := (mem_filter.mp h).2
    simp only [D,mem_insert,mem_singleton,Prod.mk.injEq] at he
    change 2 ≤ i+j at this
    omega
  have hu : slots a b ∪ D ⊆ (range (a+1) ×ˢ range (b+1)) := by
    apply union_subset (filter_subset _ _)
    rintro ⟨i,j⟩ h
    simp only [D,mem_insert,mem_singleton,Prod.mk.injEq] at h
    simp only [mem_product,mem_range]
    omega
  have hc := card_le_card hu
  rw [card_union_of_disjoint hdis,hd,card_product,card_range,card_range] at hc
  have he : 4*(a*b) ≤ (a+b)^2 := by
    have hz : 4*((a:ℤ)*b) ≤ ((a:ℤ)+b)^2 := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast hz
  rw [show (a+1)*(b+1)=a*b+a+b+1 by ring] at hc
  unfold quota
  omega

lemma quota_sq (k : ℕ) : 8*quota k ≤ 3*k^2 := by
  by_cases h : k < 2
  · interval_cases k <;> decide
  have hh : 8*k ≤ k^2+16 := by
    have hz : 8*(k:ℤ) ≤ (k:ℤ)^2+16 := by nlinarith only [sq_nonneg ((k:ℤ)-4)]
    exact_mod_cast hz
  unfold quota
  omega

lemma step_quota (N j : ℕ) (hj : 0 < j) :
    8*quota (N/(j+1)) + (3*N^2)/(j+1) ≤ (3*N^2)/j := by
  have he : j*(j+1)*(8*quota (N/(j+1))) ≤ 3*N^2 := by
    calc
      _ ≤ (j+1)*(j+1)*(3*(N/(j+1))^2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
        (quota_sq _)
      _ = 3*((j+1)*(N/(j+1)))^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le N (j+1)) _)
  apply (Nat.le_div_iff_mul_le hj).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j+1 by omega)
  calc
    _ = j*(j+1)*(8*quota (N/(j+1))) + j*((3*N^2)/(j+1)*(j+1)) := by ring
    _ ≤ 3*N^2 + j*(3*N^2) := Nat.add_le_add he
      (Nat.mul_le_mul_left j (Nat.div_mul_le_self (3*N^2) _))
    _ = _ := by ring

lemma stock_tail (N k : ℕ) (hk : 4 ≤ k) :
    8 * (∑ i ∈ range k, quota (N/(i+1))) + (3*N^2)/k ≤
    8 * (∑ i ∈ range 4, quota (N/(i+1))) + (3*N^2)/4 := by
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    rw [sum_range_succ,Nat.mul_add]
    have := step_quota N k (by omega)
    omega

end Erdos272.Stock
