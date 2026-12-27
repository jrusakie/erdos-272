import Solution.Small
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose

namespace Erdos272
open Finset

def edges (s : Row) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun p ↦ p.1 < p.2

def shadow (F : Family) : Finset (ℕ × ℕ) := F.biUnion edges

@[simp]
lemma mem_edges {s : Row} {x y : ℕ} : (x,y) ∈ edges s ↔ x ∈ s ∧ y ∈ s ∧ x < y := by
  simp only [edges,mem_filter,mem_product,and_assoc]

lemma edge_card (s : Row) : #(edges s) ≤ (#s).choose 2 := by
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun p ↦ ({p.1,p.2} : Row)) ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp h
    exact mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),
      by simp [hxy.ne]⟩
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu e
    change ({x,y} : Row) = {u,v} at e
    have h1 := (mem_edges.mp hx).2.2
    have h2 := (mem_edges.mp hu).2.2
    have h3 : x ∈ ({u,v} : Row) := e ▸ mem_insert_self _ _
    have h4 : y ∈ ({u,v} : Row) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at h3 h4
    exact Prod.ext (by change x = u; omega) (by change y = v; omega)

lemma shadow_card {n : ℕ} {F : Family} (hf : F ⊆ (Icc 1 n).powerset) :
    #(shadow F) ≤ n.choose 2 := by
  have sub : shadow F ⊆ edges (Icc 1 n) := by
    rintro ⟨x,y⟩ h
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp h
    obtain ⟨hx,hy,hlt⟩ := mem_edges.mp hp
    have hs := mem_powerset.mp (hf hS)
    exact mem_edges.mpr ⟨hs hx,hs hy,hlt⟩
  simpa [Nat.card_Icc] using (card_le_card sub).trans (edge_card (Icc 1 n))

/-- The subfamily whose members have no private edge in F. -/
def core (F : Family) : Family :=
  F.filter fun S ↦ ∀ p ∈ edges S, ∃ T ∈ F, S ≠ T ∧ p ∈ edges T

lemma core_sub (F : Family) : core F ⊆ F := filter_subset _ _

lemma shadow_mono {F G : Family} (h : G ⊆ F) : shadow G ⊆ shadow F := by
  intro p hp
  obtain ⟨s,hs,he⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨s,h hs,he⟩

lemma peel (F : Family) : #F + #(shadow (core F)) ≤ #(core F) + #(shadow F) := by
  have h : ∀ S ∈ F \ core F, ∃ p ∈ edges S, ∀ T ∈ F, p ∈ edges T → S = T := by
    intro S hs
    obtain ⟨hsf,hsn⟩ := mem_sdiff.mp hs
    rw [core,mem_filter] at hsn
    have ht := not_and.mp hsn hsf
    push Not at ht
    obtain ⟨p,hp,hu⟩ := ht
    exact ⟨p,hp,fun T hT he ↦ by_contra fun hn ↦ hu T hT hn he⟩
  choose! f hf huniq using h
  have he : #(F \ core F) ≤ #(shadow F \ shadow (core F)) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hs
      have hsf := (mem_sdiff.mp hs).1
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hsf,hf S hs⟩,?_⟩
      intro hi
      obtain ⟨T,ht,hp⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hs).2 ((huniq S hs T (core_sub F ht) hp).symm ▸ ht)
    · intro S hs T ht eq
      exact huniq S hs T (mem_sdiff.mp ht).1 (eq.symm ▸ hf T ht)
  rw [card_sdiff_of_subset (core_sub F),card_sdiff_of_subset (shadow_mono (core_sub F))] at he
  have := card_le_card (core_sub F)
  have := card_le_card (shadow_mono (core_sub F))
  omega

lemma other_row {F : Family} {S : Row} {x y : ℕ} (hs : S ∈ core F)
    (hx : x ∈ S) (hy : y ∈ S) (hn : x ≠ y) : ∃ T ∈ F, S ≠ T ∧ x ∈ T ∧ y ∈ T := by
  have he := (mem_filter.mp hs).2
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨T,ht,hn,hp⟩ := he (x,y) (mem_edges.mpr ⟨hx,hy,h⟩)
    exact ⟨T,ht,hn,(mem_edges.mp hp).1,(mem_edges.mp hp).2.1⟩
  · obtain ⟨T,ht,hn,hp⟩ := he (y,x) (mem_edges.mpr ⟨hy,hx,h⟩)
    exact ⟨T,ht,hn,(mem_edges.mp hp).2.1,(mem_edges.mp hp).1⟩

end Erdos272
