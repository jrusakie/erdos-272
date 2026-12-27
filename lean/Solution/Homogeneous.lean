import Solution.ScalarMass

namespace Erdos272.Scale

lemma part_scale (k n t d : ℕ) :
    part (k*n) (k*t) d = k^2*part n t d := by
  unfold part
  rw [mul_left_comm d k,phi_scale,mul_left_comm]

lemma supply_scale (k n x t : ℕ) :
    supply (k*n) (k*x) (k*t) = k^2*supply n x t := by
  unfold supply
  rw [← Nat.mul_sub,mul_left_comm 2 k,← Nat.mul_sub,total_scale 12 (k^2) (part_scale k (n-2*x) t)]
  ring

lemma target_scale (k n t : ℕ) :
    target (k*n) (k*t) = k^2*target n t := by
  unfold target
  rw [← Nat.mul_sub]
  ring

lemma extra_scale (e k n x t : ℕ) :
    extra e (k*n) (k*x) (k*t) = k^2*extra e n x t := by
  apply total_scale
  intro i
  have he : span e (k*n) (k*x) i = k*span e n x i := by
    unfold span
    split_ifs
    · exact (Nat.mul_sub k n x).symm
    · rfl
  by_cases h : i=1
  · rw [ite_eq_left h,ite_eq_left h,mul_zero]
  · rw [ite_eq_right h,ite_eq_right h,he,part_scale]

lemma saving_scale (e k n x t : ℕ) :
    saving e (k*n) (k*x) (k*t) = k^2*saving e n x t := by
  unfold saving
  rw [← Nat.mul_sub,← Nat.mul_sub k n x,← Nat.mul_sub k (n-x) t,
    mul_pow,mul_pow,mul_pow,mul_pow,mul_left_comm 2,mul_left_comm 2 (k^2) (n^2),
    ← Nat.mul_sub,← Nat.mul_sub]
  ring

lemma left_iff (k n x t r : ℕ) (hk : 0 < k) :
    leftTest (k*n) (k*x) (k*t) (k*r) ↔ leftTest n x t r := by
  unfold leftTest
  rw [supply_scale,target_scale,mul_pow]
  constructor
  · intro hh
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
    linarith only [hh]
  · intro hh
    linarith only [Nat.mul_le_mul_left (k^2) hh]

lemma right_iff (e k n x t r : ℕ) (hk : 0 < k) :
    rightTest e (k*n) (k*x) (k*t) (k*r) ↔ rightTest e n x t r := by
  unfold rightTest
  rw [extra_scale,saving_scale,mul_pow]
  constructor
  · intro hh
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
    linarith only [hh]
  · intro hh
    linarith only [Nat.mul_le_mul_left (k^2) hh]

variable {n x t e l r w : ℕ}

lemma apply_left (hn : 0 < n) (hl : n*l ≤ K*t) (hr : K*t ≤ n*r)
    (hx : K*x ≤ n*w) (hw : 2*w ≤ K)
    (h : leftTest K w l r) : leftTest n x t t := by
  have hw' : 2*(n*w) ≤ K*n := by rw [mul_left_comm,mul_comm K];exact Nat.mul_le_mul_left n hw
  have hc := (left_iff n K w l r hn).mpr h
  rw [mul_comm n K] at hc
  apply (left_iff K n x t t K_pos).mp
  unfold leftTest at *
  linarith only [hc,supply_mono hx hw' hl,target_mono (K*n) hr]

lemma apply_right (hn : 0 < n) (hl : n*l ≤ K*t) (hr : K*t ≤ n*r)
    (hx : n*w ≤ K*x) (h : rightTest e K w l r) : rightTest e n x t t := by
  have hc := (right_iff e n K w l r hn).mpr h
  rw [mul_comm n K] at hc
  apply (right_iff e K n x t t K_pos).mp
  unfold rightTest at *
  linarith only [hc,extra_mono e (K*n) hx hl,saving_mono e (K*n) hx hr]

end Erdos272.Scale
