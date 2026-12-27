import Solution.TraceCounts

namespace Erdos272.Diagram
open Finset

abbrev Cord := ℕ × ℕ
def one (x : ℕ) : Row := {x}
def two (x : Cord) : Row := {x.1,x.2}
def three (x : Cord) : Row := {x.1,x.2,2*x.2-x.1}
def four (x : Cord) : Row := {x.1,x.2,2*x.2-x.1,3*x.2-2*x.1}
def inc (A S : Row) : ℚ := if A ⊆ S then 1 else 0
def defect (S : Row) : ℚ :=
  (1 + (#(edges S) : ℚ)) - (#S + (#(tri S) : ℚ) + (#(quad S) : ℚ))

def weight (F : Family) (w : Row → ℚ) (A : Row) : ℚ :=
  ∑ S ∈ F, w S * inc A S

variable {F : Family} {w : Row → ℚ} {S T U : Row} {α : Type}

lemma defect_nonneg (hn : S.Nonempty) : 0 ≤ defect S := by
  apply sub_nonneg.mpr
  exact_mod_cast diagram_bound hn

lemma defect_zero : defect S = 0 ↔ Tight S := by
  rw [defect,sub_eq_zero,eq_comm]
  norm_cast

lemma card_features (D : Finset α) (A : α → Row) (P : Finset α)
    (he : ∀ i, i ∈ P ↔ i ∈ D ∧ A i ⊆ S ∩ T) :
    (#P : ℚ) = ∑ i ∈ D, inc (A i) S * inc (A i) T := by
  have hp : P = D.filter fun i ↦ A i ⊆ S ∩ T := by
    ext x
    rw [mem_filter,he]
  rw [hp,← sum_boole]
  refine sum_congr rfl ?_
  intro i _
  by_cases hs : A i ⊆ S <;> by_cases ht : A i ⊆ T <;> simp [inc,subset_inter_iff,hs,ht]

lemma card_one (hs : S ⊆ U) (T : Row) :
    (#(S ∩ T) : ℚ) = ∑ i ∈ U, inc (one i) S * inc (one i) T :=
  card_features U one _ (by
    intro x
    simp only [one,singleton_subset_iff]
    exact ⟨fun h ↦ ⟨hs (mem_inter.mp h).1,h⟩,fun h ↦ h.2⟩)

lemma card_two (hs : S ⊆ U) (T : Row) :
    (#(edges (S ∩ T)) : ℚ) = ∑ i ∈ edges U, inc (two i) S * inc (two i) T :=
  card_features (edges U) two _ (by
    rintro ⟨a,b⟩
    simp only [mem_edges,two,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun h ↦ ⟨⟨hs (mem_inter.mp h.1).1,hs (mem_inter.mp h.2.1).1,h.2.2⟩,h.1,h.2.1⟩,
      fun h ↦ ⟨h.2.1,h.2.2,h.1.2.2⟩⟩)

lemma card_three (hs : S ⊆ U) (T : Row) :
    (#(tri (S ∩ T)) : ℚ) = ∑ i ∈ edges U, inc (three i) S * inc (three i) T :=
  card_features (edges U) three _ (by
    rintro ⟨a,b⟩
    simp only [tri_mem,mem_edges,three,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun h ↦ ⟨⟨hs (mem_inter.mp h.1).1,hs (mem_inter.mp h.2.1).1,h.2.2.1⟩,
      h.1,h.2.1,h.2.2.2⟩,fun h ↦ ⟨h.2.1,h.2.2.1,h.1.2.2,h.2.2.2⟩⟩)

lemma card_four (hs : S ⊆ U) (T : Row) :
    (#(quad (S ∩ T)) : ℚ) = ∑ i ∈ edges U, inc (four i) S * inc (four i) T :=
  card_features (edges U) four _ (by
    rintro ⟨a,b⟩
    simp only [quad_mem,mem_edges,four,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun h ↦ ⟨⟨hs (mem_inter.mp h.1).1,hs (mem_inter.mp h.2.1).1,h.2.2.1⟩,
      h.1,h.2.1,h.2.2.2⟩,fun h ↦ ⟨h.2.1,h.2.2.1,h.1.2.2,h.2.2.2⟩⟩)

lemma gram (F : Family) (w : Row → ℚ) (D : Finset α) (A : α → Row) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * ∑ x ∈ D, inc (A x) S * inc (A x) T) =
      ∑ x ∈ D, weight F w (A x)^2 := by
  simp_rw [mul_sum]
  calc
    _ = ∑ S ∈ F, ∑ x ∈ D, ∑ T ∈ F, w S * w T * (inc (A x) S * inc (A x) T) := by
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sq,weight,sum_mul]
      apply sum_congr rfl
      intro S _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring

lemma signed (hf : F ⊆ U.powerset) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * defect (S ∩ T)) =
    (∑ S ∈ F, w S)^2 + (∑ x ∈ edges U, weight F w (two x)^2) -
    ((∑ x ∈ U, weight F w (one x)^2) + (∑ x ∈ edges U, weight F w (three x)^2) +
      (∑ x ∈ edges U, weight F w (four x)^2)) := by
  rw [sq,sum_mul,← gram,← gram,← gram,← gram,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro S hs
  have h := mem_powerset.mp (hf hs)
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  rw [defect,card_one h T,card_two h T,card_three h T,card_four h T]
  ring

def CompactMeets (F : Family) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Tight (S ∩ T)

theorem compact_of_short {n : ℕ} (hf : IsArithInterSet n F)
    (h : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → #(S ∩ T) ≤ 5) : CompactMeets F :=
  fun _ hs _ ht hne ↦ short_tight (hf.2 hs ht hne) (h _ hs _ ht hne)

theorem diagonal (hc : CompactMeets F) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * defect (S ∩ T)) =
    ∑ S ∈ F, w S ^ 2 * defect S := by
  refine sum_congr rfl ?_
  intro S hs
  rw [sum_eq_single_of_mem S hs,inter_self,sq]
  intro T ht hn
  rw [defect_zero.mpr (hc S hs T ht hn.symm),mul_zero]

end Erdos272.Diagram
