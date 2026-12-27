import Solution.TowerPaths
import Solution.CoreBlock

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

def Filled (p : Cord) (S : Row) : Prop :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ z ∈ S, p.1 < z ∧ z < p.2

lemma Filled.edge (h : Filled p S) : p ∈ edges S := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy,_,_,hl,hu⟩ := h
  exact mem_edges.mpr ⟨hx,hy,hl.trans hu⟩

lemma Filled.mono (h : Filled p S) (ht : S ⊆ T) : Filled p T := by
  obtain ⟨hx,hy,z,hz,hl,hu⟩ := h
  exact ⟨ht hx,ht hy,z,ht hz,hl,hu⟩

lemma vacant (h : (x,y) ∈ edges S) :
    ¬ Filled (x,y) S ↔ ∀ z ∈ S, x < z → y ≤ z := by
  obtain ⟨hx,hy,_⟩ := mem_edges.mp h
  simp [Filled,hx,hy]

lemma immediate_count (hn : S.Nonempty) :
    #((edges S).filter fun p ↦ ¬ Filled p S) = #S-1 := by
  rw [← card_erase_of_mem (last_mem hn)]
  apply card_bij (fun p _ ↦ p.1)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hl⟩ := mem_edges.mp (mem_filter.mp h).1
    exact mem_erase.mpr ⟨(hl.trans_le (site_bounds hy).2).ne,hx⟩
  · rintro ⟨x,y⟩ h ⟨z,u⟩ k he
    change x=z at he
    subst z
    obtain ⟨he,hv⟩ := mem_filter.mp h
    obtain ⟨ke,kv⟩ := mem_filter.mp k
    have hu := mem_edges.mp ke
    have hy := mem_edges.mp he
    exact Prod.ext rfl (le_antisymm ((vacant he).mp hv _ hu.2.1 hu.2.2)
      ((vacant ke).mp kv _ hy.2.1 hy.2.2))
  · intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have he : (S.filter fun z ↦ x < z).Nonempty :=
      ⟨_,mem_filter.mpr ⟨last_mem hn,lt_of_le_of_ne (site_bounds hx).2 hne⟩⟩
    obtain ⟨hy,hl⟩ := mem_filter.mp (first_mem he)
    have hm := mem_edges.mpr ⟨hx,hy,hl⟩
    exact ⟨_,mem_filter.mpr ⟨hm,(vacant hm).mpr fun z hz h ↦
      (site_bounds (mem_filter.mpr ⟨hz,h⟩ : z ∈ S.filter fun k ↦ x < k)).1⟩,rfl⟩

lemma filled_count (hn : S.Nonempty) (hu : S ⊆ U) :
    (1 + (#(edges S) : ℚ)) - #S = ∑ p ∈ edges U, if Filled p S then 1 else 0 := by
  have he : (edges U).filter (fun p ↦ Filled p S) =
      (edges S).filter (fun p ↦ Filled p S) := by
    ext p
    rw [mem_filter,mem_filter]
    exact ⟨fun h ↦ ⟨h.2.edge,h.2⟩,fun h ↦ ⟨(h.2.mono hu).edge,h.2⟩⟩
  rw [sum_boole,he,sub_eq_iff_eq_add]
  have hp := card_pos.mpr hn
  have h := card_filter_add_card_filter_not (s:=edges S) (fun p ↦ Filled p S)
  rw [immediate_count hn] at h
  have hr : 1 + #(edges S) = #((edges S).filter fun p ↦ Filled p S) + #S := by
    rw [← h, Nat.add_comm 1, Nat.add_assoc, Nat.sub_add_cancel hp]
  exact_mod_cast hr

end Interior
end Erdos272.Diagram
