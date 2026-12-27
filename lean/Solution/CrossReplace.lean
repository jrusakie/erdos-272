import Solution.CrossDone

namespace Erdos272
open Finset
open scoped Classical
variable {F H : Family} {h n x y : ℕ} {S : Row}

lemma insert_pair (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n)
    (hf : IsArithInterSet n F) (hc : Covers F {h,x}) :
    IsArithInterSet n (insert ({h,x} : Row) F) := by
  constructor
  · intro S hs
    rcases mem_insert.mp hs with rfl|hs
    · exact mem_powerset.mpr (insert_subset hh (singleton_subset_iff.mpr hx))
    exact hf.1 hs
  intro S hs T ht hne
  rcases mem_insert.mp hs with rfl|hs <;> rcases mem_insert.mp ht with rfl|ht
  · exact (hne rfl).elim
  · rw [inter_comm]
    exact good_small (hc T ht) ((card_le_card inter_subset_right).trans card_le_two)
  · exact good_small (hc S hs) ((card_le_card inter_subset_right).trans card_le_two)
  exact hf.2 hs ht hne

def straddlers (h x y : ℕ) : Family := {{h,x},{h,y}}
def blockers (F : Family) (h x y : ℕ) :=
  F.filter fun S ↦ h ∉ S ∧ ¬ (x ∈ S ∧ y ∈ S)

lemma add_both (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hf : IsArithInterSet n F) (hc : Covers F {h,x}) (he : Covers F {h,y}) :
    IsArithInterSet n (straddlers h x y ∪ F) := by
  rw [straddlers,insert_union,singleton_union]
  apply insert_pair hh hx (insert_pair hh hy hf he)
  intro S hs
  rcases mem_insert.mp hs with rfl|hs
  · exact ⟨h,by simp⟩
  exact hc S hs

theorem crossing_exchange (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hl : x < h) (hr : h < y) (hf : IsArithInterSet n F) :
    #F + #(straddlers h x y \ F) ≤ erdos_272.answer n + #(blockers F h x y) := by
  let G := F \ blockers F h x y
  have hc : ∀ S ∈ G, h ∈ S ∨ (x ∈ S ∧ y ∈ S) := by
    intro S hS
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hS
    exact or_iff_not_imp_left.mpr fun ht ↦ by_contra (fun he ↦ hn (mem_filter.mpr ⟨hs,ht,he⟩))
  have hg := add_both hh hx hy (legal_sub hf (show G ⊆ F from sdiff_subset))
    (fun S hs ↦ (hc S hs).elim (fun h1 ↦ ⟨h,by simp [h1]⟩) (fun h1 ↦ ⟨x,by simp [h1.1]⟩))
    (fun S hs ↦ (hc S hs).elim (fun h1 ↦ ⟨h,by simp [h1]⟩) (fun h1 ↦ ⟨y,by simp [h1.2]⟩))
  have ht := crossing_pairs_upper hh hg
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hl.ne,hx⟩,mem_union_left _ (mem_insert_self _ _)⟩)
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hr.ne',hy⟩,mem_union_left _ (by simp [straddlers])⟩) hl hr
  have he : straddlers h x y \ F ⊆ straddlers h x y \ G :=
    sdiff_subset_sdiff (Subset.refl _) sdiff_subset
  have h1 := card_le_card he
  have h2 := card_sdiff_add_card (straddlers h x y) G
  have h3 : #G + #(blockers F h x y) = #F := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

theorem crossing_transversals (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hl : x < h) (hr : h < y) (hf : IsArithInterSet n F)
    (hc : Covers F {h,x}) (he : Covers F {h,y}) : #F ≤ erdos_272.answer n := by
  have hg := add_both hh hx hy hf hc he
  have ht := crossing_pairs_upper hh hg
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hl.ne,hx⟩,mem_union_left _ (mem_insert_self _ _)⟩)
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hr.ne',hy⟩,mem_union_left _ (by simp [straddlers])⟩) hl hr
  exact (card_le_card subset_union_right).trans ht

end Erdos272
