import Solution.FreeFrame

namespace Erdos272.Forks
open Finset Scale Stock Gaps

variable {l r s t m k : ℕ}

def quota (l r t : ℕ) :=
  ∑ i ∈ range t, (l/(i+1)+1)*(r/(i+1)+1)

lemma term (l r : ℕ) (hm : 0 < m) :
    4*((l/m+1)*(r/m+1)) ≤ ((l+r)/m+2)^2 := by
  apply (product_sq _ _).trans
  apply Nat.pow_le_pow_left
  have he : l/m+r/m ≤ (l+r)/m := (Nat.le_div_iff_mul_le hm).mpr
    (by rw [mul_comm,mul_add];exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _))
  omega

lemma harmonic_half (s : ℕ) (ht : 1 ≤ t) : 2*harmonic s t ≤ s*(t+1) := by
  induction t,ht using Nat.le_induction with
  | base => simp [harmonic,Nat.mul_comm]
  | succ t ht ih =>
    rw [harmonic,sum_range_succ,mul_add]
    have h1 := (Nat.mul_le_mul_right (s/(t+1)) (show 2 ≤ t+1 by omega)).trans (Nat.mul_div_le _ _)
    unfold harmonic at ih
    linarith

lemma total (l r : ℕ) (ht : 1 ≤ t) :
    4*quota l r t ≤ 2*(l+r)^2+2*(l+r)*(t+1)+4*t := by
  have h1 : 4*quota l r t ≤ squares (l+r) t + 4*harmonic (l+r) t + 4*t := by
    unfold quota squares harmonic
    rw [mul_sum,mul_sum,← sum_add_distrib,show 4*t = ∑ _ ∈ range t, 4 by
      rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm],← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [term l r (show 0 < i+1 by omega)]
  have h2 := telescoping (l+r) (by decide : 0 < 1) ht
  rw [show squares (l+r) 1 = (l+r)^2 by simp [squares],Nat.div_one] at h2
  linarith only [h1,h2,harmonic_half (l+r) ht,Nat.zero_le ((l+r)^2/t)]

lemma unit_quota (l r : ℕ) : quota l r 1 ≤ (l+r).choose 2+3 := by
  by_contra! h
  have he := term l r (by decide : 0 < 1)
  simp only [Nat.div_one] at he
  rw [show quota l r 1 = (l+1)*(r+1) by simp [quota]] at h
  linarith only [h,he,twice_pairs (l+r),product_sq (l+r) 3]

lemma double_quota (l r : ℕ) : quota l r 2 ≤ (l+r+1).choose 2+3 := by
  have he : 16*quota l r 2 ≤ 5*(l+r)^2 + 24*(l+r) + 32 := by
    have hu := term l r (by decide : 0 < 1)
    have hv := term l r (by decide : 0 < 2)
    have hw := Nat.pow_le_pow_left (show 2*((l+r)/2+2) ≤ l+r+4 by omega) 2
    rw [quota,sum_range_succ,sum_range_one]
    simp only [Nat.zero_add,show 1+1=2 from rfl,Nat.div_one] at hu ⊢
    linarith only [hu,hv,hw]
  by_contra! h
  linarith only [h,he,twice_pairs (l+r+1),product_sq (3*(l+r)) 8]

lemma general_quota (l r : ℕ) (ht : 4 ≤ t) :
    quota l r t + t ≤ (l+r+t-1).choose 2 + 5 := by
  have h1 := total l r (show 1 ≤ t by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show l+r+(4+a)-1 = l+r+3+a by omega]
  linarith only [h1,twice_pairs (l+r+3+a),Nat.zero_le a,Nat.zero_le (a^2),
    Nat.zero_le (a*(l+r))]

theorem quota_bound (l r : ℕ) (ht : 0 < t) (h3 : ¬ 3 ∣ t) :
    quota l r t ≤ (l+r+t-1).choose 2 + 3 ∧
    quota l r t + t ≤ (l+r+t-1).choose 2 + 5 := by
  by_cases h : 4 ≤ t
  · have := general_quota l r h
    omega
  interval_cases t
  · simp only [Nat.add_sub_cancel]
    have := unit_quota l r
    omega
  · rw [show l+r+2-1 = l+r+1 by omega]
    have := double_quota l r
    omega
  · exact (h3 (dvd_refl _)).elim

end Erdos272.Forks

