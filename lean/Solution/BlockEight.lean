import Solution.EightValue

namespace Erdos272.Diagram
open Finset
variable {F G : Family} {w : Row → ℚ} {S T U : Row} {n : ℕ}

structure Octaves (F : Family) : Prop where
  length : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → #(S ∩ T) ≤ 8
  trans : ∀ S ∈ F, ∀ T ∈ F, ∀ U ∈ F,
    8 ≤ #(S ∩ T) → 8 ≤ #(T ∩ U) → 8 ≤ #(S ∩ U)

def friends (F : Family) (S : Row) := F.filter fun T ↦ 8 ≤ #(S ∩ T)
def classes (F : Family) := F.image (friends F)
def marker (F A : Family) (S : Row) : ℚ := if friends F S = A ∧ 8 ≤ #S then 1 else 0
def total (F : Family) (w : Row → ℚ) (A : Family) : ℚ := ∑ S ∈ F, w S * marker F A S

lemma friends_eq (hc : Octaves F) (hs : S ∈ F) (ht : T ∈ F) (h : 8 ≤ #(S ∩ T)) :
    friends F S = friends F T := by
  ext U
  rw [friends,friends,mem_filter,mem_filter]
  exact ⟨fun ⟨hu,hh⟩ ↦ ⟨hu,hc.trans T ht S hs U hu (by rwa [inter_comm]) hh⟩,
    fun ⟨hu,hh⟩ ↦ ⟨hu,hc.trans S hs T ht U hu h hh⟩⟩

lemma friends_ge (ht : T ∈ F) (he : friends F S = friends F T) (hh : 8 ≤ #T) :
    8 ≤ #(S ∩ T) := by
  have hm : T ∈ friends F S := he.symm ▸ (mem_filter.mpr ⟨ht,by rwa [inter_self]⟩ : T ∈ friends F T)
  exact (mem_filter.mp hm).2

lemma class_dot (hc : Octaves F) (hs : S ∈ F) (ht : T ∈ F) :
    (∑ A ∈ classes F, marker F A S * marker F A T) =
    if 8 ≤ #(S ∩ T) then 1 else 0 := by
  rw [classes,sum_eq_single_of_mem (friends F S) (mem_image_of_mem _ hs)]
  · by_cases h : 8 ≤ #(S ∩ T)
    · have h1 := h.trans (card_le_card inter_subset_left)
      have h2 := h.trans (card_le_card inter_subset_right)
      simp [marker,h,h1,h2,friends_eq hc hs ht h]
    have hn : ¬ (friends F T = friends F S ∧ 8 ≤ #T) :=
      fun hh ↦ h (friends_ge ht hh.1.symm hh.2)
    simp only [marker,ite_eq_right hn,mul_zero,ite_eq_right h]
  · intro A _ h
    simp [marker,Ne.symm h]

lemma block_value (hf : IsArithInterSet n F) (hc : Octaves F) (hs : S ∈ F) (ht : T ∈ F) :
    corrected (S ∩ T) =
      (if S = T then surplus S else 0) + ∑ A ∈ classes F, marker F A S * marker F A T := by
  rw [class_dot hc hs ht]
  by_cases h : S=T
  · subst T
    rw [inter_self,ite_eq_left rfl,surplus,sub_add_cancel]
  rw [ite_eq_right h,zero_add]
  have he := hc.length S hs T ht h
  split_ifs with hh
  · exact eight_value (le_antisymm he hh) (hf.2 hs ht h)
  exact corrected_zero (hf.2 hs ht h) (by omega)

end Erdos272.Diagram
