import Solution.TwoPairs

namespace Erdos272
open Finset
open scoped Classical
variable {F H : Family} {h n x y : ℕ} {S T : Row}

theorem two_leaf_exchange (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hl : x ≠ h) (hr : y ≠ h) (hne : x ≠ y) (hf : IsArithInterSet n F) :
    #F + #(straddlers h x y \ F) ≤ erdos_272.answer n + #(blockers F h x y) := by
  let G := F \ blockers F h x y
  have hc : ∀ S ∈ G, h ∈ S ∨ (x ∈ S ∧ y ∈ S) := by
    intro S hS
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hS
    exact or_iff_not_imp_left.mpr fun ht ↦ by_contra (fun he ↦ hn (mem_filter.mpr ⟨hs,ht,he⟩))
  have hg := add_both hh hx hy (legal_sub hf (show G ⊆ F from sdiff_subset))
    (fun S hs ↦ (hc S hs).elim (fun h1 ↦ ⟨h,by simp [h1]⟩) (fun h1 ↦ ⟨x,by simp [h1.1]⟩))
    (fun S hs ↦ (hc S hs).elim (fun h1 ↦ ⟨h,by simp [h1]⟩) (fun h1 ↦ ⟨y,by simp [h1.2]⟩))
  have ht := two_pairs_upper hh hg
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hl,hx⟩,mem_union_left _ (mem_insert_self _ _)⟩)
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hr,hy⟩,mem_union_left _ (by simp [straddlers])⟩) hne
  have he : straddlers h x y \ F ⊆ straddlers h x y \ G :=
    sdiff_subset_sdiff (Subset.refl _) sdiff_subset
  have h1 := card_le_card he
  have h2 := card_sdiff_add_card (straddlers h x y) G
  have h3 : #G + #(blockers F h x y) = #F := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

theorem two_leaf_covers (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (hl : x ≠ h) (hr : y ≠ h) (hne : x ≠ y) (hf : IsArithInterSet n F)
    (hc : Covers F {h,x}) (he : Covers F {h,y}) : #F ≤ erdos_272.answer n := by
  have hg := add_both hh hx hy hf hc he
  have ht := two_pairs_upper hh hg
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hl,hx⟩,mem_union_left _ (mem_insert_self _ _)⟩)
    (mem_filter.mpr ⟨mem_erase.mpr ⟨hr,hy⟩,mem_union_left _ (by simp [straddlers])⟩) hne
  exact (card_le_card subset_union_right).trans ht


lemma pair_at (hs : #S=2) (hh : h ∈ S) : ∃ x ∈ S, x ≠ h ∧ S={h,x} := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show #(S.erase h)=1 by rw [card_erase_of_mem hh,hs])
  have ha := mem_erase.mp (hx.ge (mem_singleton_self _))
  exact ⟨x,ha.2,ha.1,by rw [← hx,insert_erase hh]⟩

theorem two_covers_upper (hf : IsArithInterSet n F)
    (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n) (h2 : #S=2) (h2' : #T=2)
    (hne : S ≠ T) (hi : (S ∩ T).Nonempty) (hc : Covers F S) (hc' : Covers F T) :
    #F ≤ erdos_272.answer n := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨hh,hj⟩ := mem_inter.mp hi
  obtain ⟨x,hx,hx',ha⟩ := pair_at h2 hh
  obtain ⟨y,hy,hy',hb⟩ := pair_at h2' hj
  have he : x ≠ y := by rintro rfl;exact hne (ha.trans hb.symm)
  exact two_leaf_covers (hs hh) (hs hx) (ht hy) hx' hy' he hf (ha ▸ hc) (hb ▸ hc')

theorem two_members_upper (hf : IsArithInterSet n F)
    (hs : S ∈ F) (ht : T ∈ F) (h2 : #S=2) (h2' : #T=2) (hne : S ≠ T) :
    #F ≤ erdos_272.answer n := by
  by_contra! hst
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
  have he := mem_Icc.mp (board_sub hf _ hs hi)
  have hm := strict_meets (he.1.trans he.2) hf hst
  exact hst.not_ge (two_covers_upper hf (board_sub hf _ hs) (board_sub hf _ ht) h2 h2'
    hne (hm _ hs _ ht) (fun A hA ↦ hm _ hA _ hs) (fun A hA ↦ hm _ hA _ ht))

theorem pairs_le_one (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F) :
    #(F.filter (fun S ↦ #S=2)) ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨hs,h2⟩ := mem_filter.mp hs
  obtain ⟨ht,h2'⟩ := mem_filter.mp ht
  exact by_contra fun hne ↦ hst.not_ge (two_members_upper hf hs ht h2 h2' hne)

end Erdos272
