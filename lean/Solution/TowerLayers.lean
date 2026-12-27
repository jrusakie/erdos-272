import Solution.TowerProgression

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def Cluster (F : Family) (k : ℕ) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, ∀ U ∈ F, k ≤ #(S ∩ T) → k ≤ #(T ∩ U) → k ≤ #(S ∩ U)

def Nested (F : Family) : Prop := ∀ k, 0 < rate k → Cluster F k

def linked (F : Family) (k : ℕ) (S : Row) := F.filter fun T ↦ k ≤ #(S ∩ T)
def blocks (F : Family) (k : ℕ) := F.image (linked F k)
def flag (F : Family) (k : ℕ) (A : Family) (S : Row) : ℚ := if linked F k S = A ∧ k ≤ #S then 1 else 0
def tally (F : Family) (k : ℕ) (w : Row → ℚ) (A : Family) : ℚ := ∑ S ∈ F, w S * flag F k A S

lemma linked_eq (hc : Cluster F k) (hs : S ∈ F) (ht : T ∈ F) (h : k ≤ #(S ∩ T)) :
    linked F k S = linked F k T := by
  ext U
  rw [linked,linked,mem_filter,mem_filter]
  exact ⟨fun ⟨hu,hh⟩ ↦ ⟨hu,hc T ht S hs U hu (by rwa [inter_comm]) hh⟩,
    fun ⟨hu,hh⟩ ↦ ⟨hu,hc S hs T ht U hu h hh⟩⟩

lemma linked_ge (ht : T ∈ F) (he : linked F k S = linked F k T) (hh : k ≤ #T) :
    k ≤ #(S ∩ T) := by
  have hm : T ∈ linked F k S := he.symm ▸ (mem_filter.mpr ⟨ht,by rwa [inter_self]⟩ : T ∈ linked F k T)
  exact (mem_filter.mp hm).2

lemma class_dot (hc : Cluster F k) (hs : S ∈ F) (ht : T ∈ F) :
    (∑ A ∈ blocks F k, flag F k A S * flag F k A T) =
    if k ≤ #(S ∩ T) then 1 else 0 := by
  rw [blocks,sum_eq_single_of_mem (linked F k S) (mem_image_of_mem _ hs)]
  · by_cases h : k ≤ #(S ∩ T)
    · have h1 := h.trans (card_le_card inter_subset_left)
      have h2 := h.trans (card_le_card inter_subset_right)
      simp [flag,h,h1,h2,linked_eq hc hs ht h]
    have hn : ¬ (linked F k T = linked F k S ∧ k ≤ #T) :=
      fun hh ↦ h (linked_ge ht hh.1.symm hh.2)
    simp only [flag,ite_eq_right hn,mul_zero,ite_eq_right h]
  · intro A _ h
    simp [flag,Ne.symm h]

lemma layer_square (F : Family) (k : ℕ) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * ∑ A ∈ blocks F k, flag F k A S * flag F k A T) =
      ∑ A ∈ blocks F k, tally F k w A ^ 2 := by
  simp_rw [mul_sum]
  calc
    _ = ∑ S ∈ F, ∑ A ∈ blocks F k, ∑ T ∈ F, w S * w T * (flag F k A S * flag F k A T) :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [sq,tally,sum_mul]
      apply sum_congr rfl
      intro S _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring


end Tower
end Erdos272.Diagram
