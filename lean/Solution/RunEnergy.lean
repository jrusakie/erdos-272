import Solution.Runs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- The signed incidence calculation used for interval intersections,
   following O'Keefe, Section 23. Work over the rationals. -/
namespace Erdos272.Intervals
open Finset

def point (x : ℕ) (S : Row) : ℚ := if x ∈ S then 1 else 0
def adjacent (x : ℕ) (S : Row) : ℚ := if x ∈ S ∧ x+1 ∈ S then 1 else 0

def defect (S : Row) : ℚ := #(tops S) - (1:ℚ)

lemma run_identity {S T U : Row} (hs : S ⊆ U) :
    (#(tops (S ∩ T)) : ℚ) = (∑ x ∈ U, point x S * point x T) -
      ∑ x ∈ U, adjacent x S * adjacent x T := by
  have he : tops (S ∩ T) = U.filter (fun x ↦ x ∈ S ∩ T ∧ x+1 ∉ S ∩ T) := by
    ext x
    simp only [tops,mem_filter]
    exact ⟨fun h ↦ ⟨hs (mem_inter.mp h.1).1,h⟩,fun h ↦ h.2⟩
  rw [he,← sum_boole,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [point,adjacent,mem_inter]
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1,h2]
  split_ifs <;> norm_num <;> grind

lemma gram (F : Family) (U : Row) (w : Row → ℚ) (a : ℕ → Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * ∑ x ∈ U, a x S * a x T) =
      ∑ x ∈ U, (∑ S ∈ F, w S * a x S)^2 := by
  simp_rw [mul_sum]
  calc
    _ = ∑ S ∈ F, ∑ x ∈ U, ∑ T ∈ F, w S * w T * (a x S * a x T) := by
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro S _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring

variable {F : Family} {U : Row} {w : Row → ℚ}

lemma run_energy (hs : ∀ S ∈ F, S ⊆ U) (hz : ∀ x ∈ U, (∑ S ∈ F, w S * point x S) = 0) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * (#(tops (S ∩ T)) : ℚ)) ≤ 0 := by
  calc
    _ = (∑ S ∈ F, ∑ T ∈ F, w S * w T * ∑ x ∈ U, point x S * point x T) -
        ∑ S ∈ F, ∑ T ∈ F, w S * w T * ∑ x ∈ U, adjacent x S * adjacent x T := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro S hS
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro T _
      rw [run_identity (hs S hS),mul_sub]
    _ ≤ 0 := by
      rw [gram,gram,show (∑ x ∈ U, (∑ S ∈ F, w S * point x S)^2) = 0 from
        sum_eq_zero fun x hx ↦ by rw [hz x hx]; norm_num]
      exact sub_nonpos.mpr (sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma diagonal (hw : (∑ S ∈ F, w S)=0) (hm : IntervalMeets F) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * (#(tops (S ∩ T)) : ℚ)) =
      ∑ S ∈ F, w S ^ 2 * defect S := by
  apply sum_congr rfl
  intro S hs
  calc
    _ = ∑ T ∈ F, (w S * w T + if S=T then w S ^ 2 * defect S else 0) := by
      apply sum_congr rfl
      intro T ht
      by_cases he : S=T
      · subst T
        rw [ite_eq_left rfl,inter_self,defect]
        ring
      · rw [ite_eq_right he,tops_ordinary (hm S hs T ht he)]
        simp
    _ = _ := by rw [sum_add_distrib,← mul_sum,hw,sum_ite_eq,ite_eq_left hs]; ring

lemma relation (hf : Meets F) (hm : IntervalMeets F) (hs : ∀ S ∈ F, S ⊆ U)
    (hw : (∑ S ∈ F, w S)=0) (hz : ∀ x ∈ U, (∑ S ∈ F, w S * point x S) = 0) :
    ∀ S ∈ F, w S ≠ 0 → Ordinary S := by
  have hn : ∀ S ∈ F, 0 ≤ w S ^ 2 * defect S := by
    intro S hS
    have hpos := tops_pos (meets_pos hf hS)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hpos))
  have he := run_energy hs hz
  rw [diagonal hw hm] at he
  have heq := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm he (sum_nonneg hn))
  intro S hS hnz
  have ht := (mul_eq_zero.mp (heq S hS)).resolve_left (pow_ne_zero _ hnz)
  have hc : #(tops S) = 1 := by exact_mod_cast (sub_eq_zero.mp ht : (#(tops S):ℚ)=1)
  exact ordinary_of_tops (meets_pos hf hS) hc

end Erdos272.Intervals
