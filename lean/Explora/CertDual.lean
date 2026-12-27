import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Explora.CertCampos

/-!
Integer dual inequality and its fieldwise check in a single number.
Nothing in this module is specific to problem #272.
-/
namespace Cert
open Finset

/-- **Dual inequality.** For `0 ≤ x ≤ u`, constraints `Σ a_ji x_i ≤ b_j` and weights `w ≥ 0`:
`d (c + Σ h_i x_i) ≤ d c + Σ w_j b_j + Σ u_i (d h_i - Σ w_j a_ji)₊`. -/
theorem dual_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ) (a : κ → ι → ℤ)
    (x u h : ι → ℤ) (b w : κ → ℤ) (c d : ℤ)
    (h0 : ∀ i ∈ I, 0 ≤ x i) (hu : ∀ i ∈ I, x i ≤ u i) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hc : ∀ j ∈ J, ∑ i ∈ I, a j i * x i ≤ b j) :
    d * (c + ∑ i ∈ I, h i * x i) ≤
      d * c + ∑ j ∈ J, w j * b j + ∑ i ∈ I, u i * max 0 (d * h i - ∑ j ∈ J, w j * a j i) := by
  have h1 : ∑ j ∈ J, w j * ∑ i ∈ I, a j i * x i ≤ ∑ j ∈ J, w j * b j :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hc j hj) (hw j hj)
  have h2 : ∑ j ∈ J, w j * ∑ i ∈ I, a j i * x i = ∑ i ∈ I, (∑ j ∈ J, w j * a j i) * x i := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h3 : ∑ i ∈ I, (d * h i - ∑ j ∈ J, w j * a j i) * x i ≤
      ∑ i ∈ I, u i * max 0 (d * h i - ∑ j ∈ J, w j * a j i) := by
    refine sum_le_sum fun i hi => ?_
    calc _ ≤ max 0 (d * h i - ∑ j ∈ J, w j * a j i) * x i :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 i hi)
      _ ≤ max 0 (d * h i - ∑ j ∈ J, w j * a j i) * u i :=
          mul_le_mul_of_nonneg_left (hu i hi) (le_max_left _ _)
      _ = _ := mul_comm _ _
  have h4 : ∑ i ∈ I, (d * h i - ∑ j ∈ J, w j * a j i) * x i =
      d * ∑ i ∈ I, h i * x i - ∑ i ∈ I, (∑ j ∈ J, w j * a j i) * x i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [mul_add]
  linarith

/-! ### Packed vectors -/

variable {k N M : ℕ} {f g : ℕ → ℕ}

/-- `Σ_{i<N} f i · 2^(k i)`. -/
def vec (k N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range N, f i * 2^(k*i)

lemma vec_emp (N : ℕ) : vec k N f = emp k f (List.range N) := by
  induction N with
  | zero => simp [vec]
  | succ N ih =>
    rw [vec, sum_range_succ, ← vec, ih, List.range_succ, emp_append, List.length_range]
    simp [mul_comm]

lemma vec_add : vec k N f + vec k N g = vec k N fun i => f i + g i := by
  rw [vec, vec, vec, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma vec_mul (c : ℕ) : c * vec k N f = vec k N fun i => c * f i := by
  rw [vec, vec, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma vec_ge {i : ℕ} (hi : i < N) : f i * 2^(k*i) ≤ vec k N f :=
  single_le_sum (f := fun i => f i * 2^(k*i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

lemma vec_corta (h : N ≤ M) : vec k N f = vec k M fun i => if i < N then f i else 0 := by
  rw [vec, vec, ← sum_subset (range_subset_range.mpr h)]
  · exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]
  · intro i _ hi
    rw [ite_eq_right (by simpa using hi), zero_mul]

/-- **Soundness of the fieldwise comparison.** -/
theorem domina_fiel (hk : 0 < k) (hN : N ≤ M) (hf : ∀ i < M, f i < 2^(k-1))
    (hg : ∀ i < M, g i < 2^(k-1)) (h : domina k N (vec k M f) (vec k M g) = true) :
    ∀ i < M, f i ≤ g i := by
  have h2 : 2^k = 2 * 2^(k-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (k-1)
  let q : ℕ → ℕ := fun i => if i < N then 2^(k-1) else 0
  have hq : ∀ i, q i ≤ 2^(k-1) := by intro i; simp only [q]; split <;> omega
  have hH : (unos k N) <<< (k-1) = vec k M q := by
    rw [unos_eq hk N List.length_range, ← vec_emp, Nat.shiftLeft_eq, mul_comm, vec_mul, vec_corta hN]
    congr 1
    funext i
    simp only [q, mul_one]
  have h1 : (Nat.blt (vec k M f) (1 <<< (k*N)) &&
      Nat.beq ((vec k M g + (unos k N) <<< (k-1) - vec k M f) &&& (unos k N) <<< (k-1))
        ((unos k N) <<< (k-1))) = true := h
  rw [Bool.and_eq_true, Nat.shiftLeft_eq 1, one_mul] at h1
  have h3 : vec k M f < 2^(k*N) := by simpa [Nat.blt_eq] using h1.1
  have h0 : ∀ i < M, N ≤ i → f i = 0 := by
    intro i hi hN'
    by_contra hne
    have h4 := vec_ge (k := k) (f := f) hi
    have h5 : 2^(k*N) ≤ 2^(k*i) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hN')
    have h6 : 1 * 2^(k*i) ≤ f i * 2^(k*i) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hle : ∀ i < M, f i ≤ g i + q i := by
    intro i hi
    by_cases h : i < N
    · have := hf i hi
      simp only [q, h, ite_true]; omega
    · rw [h0 i hi (by omega)]; omega
  have h4 := Nat.eq_of_beq_eq_true h1.2
  rw [hH, vec_add, vec_emp, vec_emp, vec_emp,
    emp_sub (fun i hi => hle i (List.mem_range.mp hi)), emp_and] at h4
  · have h5 := emp_inj ?_ ?_ h4
    · intro i hi
      by_cases h : i < N
      · have h6 := h5 i (List.mem_range.mpr hi)
        have h7 := hf i hi
        have h8 := hg i hi
        have hqi : q i = 2^(k-1) := by simp only [q, h, ite_true]
        rw [hqi, alto hk (by omega)] at h6
        by_contra hc
        rw [ite_eq_left (by omega)] at h6
        omega
      · rw [h0 i hi (by omega)]; omega
    · intro i _
      exact (Nat.and_le_right).trans_lt (by have := hq i; omega)
    · intro i _
      have := hq i; omega
  · intro i hi
    have := hq i
    have := hg i (List.mem_range.mp hi)
    omega
  · intro i _
    have := hq i; omega

/-! ### Index lists with multipliers -/

/-- Coefficient of the variable `i` in `Σ_r w_r Σ_{j ∈ ix r} x_j`. -/
def coef {ρ : Type*} (w : ρ → ℕ) (ix : ρ → List ℕ) (R : List ρ) (i : ℕ) : ℕ :=
  (R.map fun r => w r * (ix r).count i).sum

variable {ρ : Type*} {w : ρ → ℕ} {ix : ρ → List ℕ} {R : List ρ}

lemma cuenta_suma {L : List ℕ} (h : ∀ i ∈ L, i < M) (f : ℕ → ℕ) :
    (L.map f).sum = ∑ i ∈ range M, L.count i * f i := by
  rw [Finset.sum_list_map_count]
  refine sum_subset (fun i hi => mem_range.mpr (h i (List.mem_toFinset.mp hi))) ?_
  intro i _ hi
  rw [List.count_eq_zero_of_not_mem (fun hc => hi (List.mem_toFinset.mpr hc)), zero_smul]

/-- Exchange of summation: by rules or by variables. -/
lemma coef_suma (h : ∀ r ∈ R, ∀ i ∈ ix r, i < M) (f : ℕ → ℕ) :
    (R.map fun r => w r * ((ix r).map f).sum).sum = ∑ i ∈ range M, coef w ix R i * f i := by
  induction R with
  | nil => simp [coef]
  | cons r R ih =>
    rw [List.map_cons, List.sum_cons, ih fun r hr => h r (List.mem_cons_of_mem _ hr),
      cuenta_suma (h r List.mem_cons_self), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [coef, coef, List.map_cons, List.sum_cons]; ring

lemma coef_cota (i : ℕ) : coef w ix R i ≤ (R.map fun r => w r * (ix r).length).sum := by
  induction R with
  | nil => simp [coef]
  | cons r R ih =>
    rw [coef, List.map_cons, List.sum_cons, ← coef, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ List.count_le_length) ih

lemma coef_vec (h : ∀ r ∈ R, ∀ i ∈ ix r, i < M) :
    (R.map fun r => w r * ((ix r).map fun i => 2^(k*i)).sum).sum = vec k M (coef w ix R) :=
  coef_suma h _

/-- The indices of a finite list of rules have a common bound. -/
lemma cota_indices (R : List ρ) (ix : ρ → List ℕ) : ∃ M, ∀ r ∈ R, ∀ i ∈ ix r, i < M := by
  induction R with
  | nil => exact ⟨0, by simp⟩
  | cons r R ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ ix r, i < m := by
      refine ⟨(ix r).sum + 1, fun i hi => ?_⟩
      have := List.single_le_sum (l := ix r) (fun _ _ => Nat.zero_le _) i hi
      omega
    refine ⟨max M m, fun s hs i hi => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact lt_max_of_lt_right (hm i hi)
    · exact lt_max_of_lt_left (hM s hs i hi)

end Cert
