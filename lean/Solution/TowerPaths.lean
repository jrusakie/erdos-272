import Solution.TowerRank
import Solution.TwoCovers

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def Witness (G : Family) (S T U : Row) (k : ℕ) : Prop :=
  S ∈ G ∧ T ∈ G ∧ U ∈ G ∧ S ≠ T ∧ T ≠ U ∧ S ≠ U ∧
  (k = 6 ∨ 8 ≤ k) ∧ k ≤ #(S ∩ T) ∧ k ≤ #(T ∩ U) ∧ #(S ∩ U) < k

theorem path (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F)
    (ht : ∀ S ∈ G, #S ≠ 2)
    (hcost : #(F \ G) + #(shadow G) ≤ (n-1)/4 + n.choose 2) :
    ∃ S T U k, Witness G S T U k := by
  by_contra! h
  apply hst.not_ge
  refine any_cut hn hf hG ht hcost ?_
  intro k hk S hs T hv U hu h1 h2
  by_contra! he
  refine h S T U k ⟨hs,hv,hu,?_,?_,?_,rate_pos.mp hk,h1,h2,he⟩
  · rintro rfl; omega
  · rintro rfl; omega
  rintro rfl
  rw [inter_self] at he
  have hh : #(S ∩ T) ≤ #S := card_le_card inter_subset_left
  omega

theorem survives (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F)
    (hd : #(F \ G) + 1 ≤ (n-1)/4) :
    ∃ S T U k, Witness G S T U k := by
  let A := F.filter fun S ↦ #S = 2
  have ha : #A ≤ 1 := pairs_le_one hf hst
  have hi : G \ A ⊆ F := Subset.trans sdiff_subset hG
  have hj : F \ (G \ A) ⊆ (F \ G) ∪ A := by
    intro S hs
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    by_cases h : S ∈ A
    · exact mem_union.mpr (.inr h)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hs,fun hu ↦ hn (mem_sdiff.mpr ⟨hu,h⟩)⟩))
  have hc := (card_le_card hj).trans (card_union_le _ _)
  have hv := shadow_card (Subset.trans hi hf.1)
  have hh : ∀ S ∈ G \ A, #S ≠ 2 :=
    fun S hs he ↦ (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨hi hs,he⟩)
  obtain ⟨S,T,U,k,hs,ht,hu,hr⟩ := path hn hf hst hi hh (by omega)
  exact ⟨S,T,U,k,(mem_sdiff.mp hs).1,(mem_sdiff.mp ht).1,(mem_sdiff.mp hu).1,hr⟩

end Tower
end Erdos272.Diagram
