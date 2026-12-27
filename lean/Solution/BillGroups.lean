import Solution.BillShape

namespace Erdos272.Balance
open Finset Intervals Erdos272.Star Scale Claims
open scoped Classical
variable {F H : Family} {n h x y z d c : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}
variable {P Q : ℕ → Prop}

noncomputable def centerAP (F : Family) (h : ℕ) := (longRows F h).filter Good
noncomputable def crookedTri (n h : ℕ) (F : Family) := actual n h F \ shadow (centerAP F h)
noncomputable def supportFund (F : Family) (h : ℕ) (P Q : ℕ → Prop) :=
  (Claims.allowance (centerAP F h) h P Q) \ reserved (Omits F h)

lemma cap_sub (F : Family) (h : ℕ) : centerAP F h ⊆ longRows F h := filter_subset _ _

lemma missing_triple (hf : IsArithInterSet n F)
    (hs : S ∈ longRows F h) (hne : S ∉ centerAP F h) (hs3 : #S ≤ 3) :
    ∃ p ∈ crookedTri n h F, ({h,p.1,p.2} : Row) = S := by
  have hh := long_center _ _ _ hs
  have hl := long_size _ _ _ hs
  have h3 : #(S.erase h)=2 := by rw [card_erase_of_mem hh];omega
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp h3
  have hsF := long_sub _ _ hs
  have ht := erase_subset_erase h (board_sub hf _ hsF)
  rw [he] at ht
  have hu : arc x y ∈ edges (outside n h) :=
    arc_mem (ht (mem_insert_self _ _)) (ht (mem_insert_of_mem (mem_singleton_self _))) hxy
  have heq : ({h,(arc x y).1,(arc x y).2} : Row) = S := by
    have ha : ({(arc x y).1,(arc x y).2} : Row)={x,y} := by
      rcases le_total x y with hl|hl
      · rw [arc_eq hl]
      · rw [arc_comm,arc_eq hl]
        exact pair_comm _ _
    rw [ha,← he,insert_erase hh]
  refine ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,heq.symm ▸ hsF⟩,?_⟩,heq⟩
  intro hp
  obtain ⟨T,ht,hp⟩ := mem_biUnion.mp hp
  have ht' := cap_sub _ _ ht
  have hi : S ⊆ T := by
    obtain ⟨ha,hb,_⟩ := mem_edges.mp hp
    rw [← heq]
    exact insert_subset (long_center _ _ _ ht') (insert_subset ha (singleton_subset_iff.mpr hb))
  have hg : Good (S ∩ T) := hf.2 hsF (long_sub _ _ ht') (fun eq ↦ hne (eq.symm ▸ ht))
  rw [inter_eq_left.mpr hi] at hg
  exact hne (mem_filter.mpr ⟨hs,hg⟩)

lemma divide_cost (hf : IsArithInterSet n F) (h : ℕ) :
    #(longRows F h) ≤ #(crookedTri n h F) + #(centerAP F h) + #(crooked (high F h)) := by
  let X := (crookedTri n h F).image fun p ↦ ({h,p.1,p.2} : Row)
  have he : longRows F h ⊆ X ∪ centerAP F h ∪ crooked (high F h) := by
    intro S hs
    by_cases hag : S ∈ centerAP F h
    · exact mem_union_left _ (mem_union_right _ hag)
    by_cases ht : 4 ≤ #S
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,ht⟩,
        fun hg ↦ hag (mem_filter.mpr ⟨hs,hg⟩)⟩)
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr (missing_triple hf hs hag (by omega))))
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) _))

lemma disjoint_bills (hf : IsArithInterSet n F) (h : ℕ) (P Q : ℕ → Prop) :
    Disjoint (bill F h) (supportFund F h P Q) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨S,hs,hp⟩ := mem_biUnion.mp hp
  obtain ⟨T,ht,hp'⟩ := mem_biUnion.mp
    (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hq).1).1).1
  have he := exclusive hf (high_sub _ _ (crooked_sub _ hs)) (cap_sub _ _ ht) hp hp'
  exact (mem_filter.mp hs).2 (he.symm ▸ (mem_filter.mp ht).2)

lemma funding (hf : IsArithInterSet n F) (h : ℕ) (P Q : ℕ → Prop) :
    bill F h ∪ supportFund F h P Q ⊆
      (edges (outside n h) \ (crookedTri n h F ∪ reserved (Omits F h))) := by
  intro p hp
  rcases mem_union.mp hp with he|he
  · have hu := bill_sub hf he
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨hb,fun ht ↦ hn (union_subset_union
      (show crookedTri n h F ⊆ actual n h F from sdiff_subset) (Subset.refl _) ht)⟩
  obtain ⟨ha,hn⟩ := mem_sdiff.mp he
  have hv := (mem_filter.mp ha).1
  exact mem_sdiff.mpr ⟨view_subset hf (cap_sub _ _) hv,fun hu ↦
    (mem_sdiff.mp ((mem_union.mp hu).resolve_right hn)).2 (mem_filter.mp hv).1⟩

end Erdos272.Balance
