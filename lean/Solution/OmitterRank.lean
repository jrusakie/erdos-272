import Solution.IntervalBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

namespace Erdos272.Intervals
open Finset
open scoped Classical

def coeff (U P : Row) (S : Row) : Option ↥(U \ P) → ℚ
  | none => 1
  | some x => point x.val S

variable {F : Family} {U P : Row}

lemma free (hf : Meets F) (hm : IntervalMeets F) (hs : ∀ S ∈ F, S ⊆ U)
    (hp : ∀ S ∈ F, P ⊆ S) (he : ∀ S ∈ F, ∀ T ∈ F, ¬ encloses S T) :
    LinearIndepOn ℚ (coeff U P) ↑F := by
  apply linearIndepOn_finset_iff.mpr
  intro w hz
  have hw : (∑ S ∈ F, w S)=0 := by
    have hh := congrFun hz none
    simpa [sum_apply,coeff] using hh
  have hx : ∀ x, (∑ S ∈ F, w S * point x S) = 0 := by
    intro x
    by_cases h : x ∈ P
    · have h1 : (∑ S ∈ F, w S * point x S) = ∑ S ∈ F, w S := by
        exact sum_congr rfl fun S hS ↦ by simp [point,hp S hS h]
      exact h1.trans hw
    by_cases hn : x ∈ U
    · have hh := congrFun hz (some ⟨x,mem_sdiff.mpr ⟨hn,h⟩⟩)
      simpa [sum_apply,coeff] using hh
    · apply sum_eq_zero
      intro S hS
      have hh : x ∉ S := fun h' ↦ hn (hs S hS h')
      simp [point,hh]
  have ho := relation hf hm hs hw (fun i _ ↦ hx i)
  by_contra! h
  obtain ⟨A,ha,B,hb,hab⟩ := support_encloses hf ho hx h
  exact he A ha B hb hab

theorem omitter_rank (hf : Meets F) (hm : IntervalMeets F) (hs : ∀ S ∈ F, S ⊆ U)
    (hp : ∀ S ∈ F, P ⊆ S) (hpu : P ⊆ U) :
    #F + #P ≤ #U + 1 + #(drop F) := by
  let G := F \ drop F
  have hsub : G ⊆ F := sdiff_subset
  have hg : IntervalMeets G := fun _ h _ h' ↦ hm _ (hsub h) _ (hsub h')
  have he : ∀ S ∈ G, ∀ T ∈ G, ¬ encloses S T := by
    intro S hS T hT h
    exact (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨hsub hS,T,hsub hT,h⟩)
  have hl := free (meets_sub hf hsub) hg (fun S h ↦ hs S (hsub h))
    (fun S h ↦ hp S (hsub h)) he
  have hlin : LinearIndependent ℚ (fun x : ↥G ↦ coeff U P x.val) := hl
  have hc := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at hc
  change #(F \ drop F) ≤ #(U \ P)+1 at hc
  have hd : drop F ⊆ F := filter_subset _ _
  rw [card_sdiff_of_subset hpu,card_sdiff_of_subset hd] at hc
  have := card_le_card hpu
  omega

end Erdos272.Intervals
