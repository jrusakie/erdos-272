import Solution.FaultCount
namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F : Family} {n h x y e : ℕ} {S T : Row} {p : Pair}

lemma bills_disjoint (hf : IsArithInterSet n F) (h e : ℕ) :
    Disjoint (bill F h) (usable F h e) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨S,hs,hp⟩ := mem_biUnion.mp hp
  obtain ⟨T,ht,hp'⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have he := exclusive hf (high_sub _ _ (crooked_sub _ hs))
    (high_sub _ _ (straight_sub _ _ ht)) hp hp'
  exact (mem_filter.mp hs).2 (he.symm ▸ straight_good ht)

lemma usable_sub (hf : IsArithInterSet n F) (h e : ℕ) :
    usable F h e ⊆ freePairs h e (unused n h F) ∪ rare n h := by
  rintro ⟨x,y⟩ hp
  obtain ⟨hp',hb⟩ := mem_filter.mp hp
  obtain ⟨hp'',hx0,hy0,hr⟩ := mem_filter.mp hp'
  obtain ⟨S,hs,he⟩ := mem_biUnion.mp hp''
  have hs' := straight_sub _ _ hs
  have ht := high_sub _ _ hs'
  have hu := board_sub hf _ (long_sub _ _ ht)
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  by_cases ha : (x,y) ∈ actual n h F
  · exact mem_union_right _ (shadow_rare hf ht (high_size hs') he ha)
  · refine mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,hb⟩)
    · exact mem_edges.mpr ⟨mem_erase.mpr ⟨hx0,hu hx⟩,mem_erase.mpr ⟨hy0,hu hy⟩,hxy⟩
    · rw [mem_union]
      exact not_or.mpr ⟨ha,hr⟩

lemma account_all (hf : IsArithInterSet n F) (h e : ℕ) :
    #(bill F h) + #(usable F h e) ≤ #(unused n h F) + #(rare n h) := by
  have hu : bill F h ∪ usable F h e ⊆ unused n h F ∪ rare n h :=
    union_subset ((bill_sub hf).trans subset_union_left)
      ((usable_sub hf h e).trans (union_subset ((filter_subset _ _).trans subset_union_left) subset_union_right))
  rw [← card_union_of_disjoint (bills_disjoint hf h e)]
  exact (card_le_card hu).trans (card_union_le _ _)

lemma account_free (hf : IsArithInterSet n F) (h e : ℕ) :
    #(freePairs h e (bill F h)) + #(usable F h e) + #(barred n h e F) ≤
      #(unused n h F) + #(rare n h) := by
  have h1 : freePairs h e (bill F h) ⊆ freePairs h e (unused n h F) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨bill_sub hf hp,he⟩
  have h2 : freePairs h e (bill F h) ∪ usable F h e ⊆ freePairs h e (unused n h F) ∪ rare n h :=
    union_subset (h1.trans subset_union_left) (usable_sub hf h e)
  have hd : Disjoint (freePairs h e (bill F h)) (usable F h e) :=
    Disjoint.mono_left (filter_subset _ _) (bills_disjoint hf h e)
  have he : #(barred n h e F) + #(freePairs h e (unused n h F)) = #(unused n h F) :=
    card_filter_add_card_filter_not (s:=unused n h F) (blocked h e)
  have hu := (card_le_card h2).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd] at hu
  omega

theorem irregular_cost (hf : IsArithInterSet n F) (hm : Meets F)
    (he : Branch F h e) (ho : Oriented F h) :
    6*#(crooked (high F h)) + 5*#(usable F h e) + 4*#(barred n h e F) ≤
      5*#(unused n h F) + 6*#(rare n h) := by
  have := account_all hf h e
  have := account_free hf h e
  have := bill_cost hf hm he ho
  omega

lemma high_split (F : Family) (h : ℕ) :
    #(straight F h) + #(crooked (high F h)) = #(high F h) :=
  card_filter_add_card_filter_not (s:=high F h) Good

lemma rooted_size (F : Family) (hn : IsArithInterSet n F) (h : ℕ) :
    #(longRows F h) ≤ #(actual n h F) + #(high F h) := by
  have hs : longRows F h ⊆ ((actual n h F).image (fun p ↦ ({h,p.1,p.2} : Row))) ∪ high F h := by
    intro S hS
    by_cases h4 : 4 ≤ #S
    · exact mem_union_right _ (mem_filter.mpr ⟨hS,h4⟩)
    have h3 := long_size _ _ _ hS
    have hh := long_center _ _ _ hS
    have he : #(S.erase h)=2 := by rw [card_erase_of_mem hh];omega
    obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp he
    have hb := board_sub hn _ (long_sub _ _ hS)
    have hu : S.erase h ⊆ outside n h := erase_subset_erase h hb
    have hw : arc x y ∈ edges (outside n h) := by
      rw [hxy] at hu
      exact arc_mem (hu (mem_insert_self _ _)) (hu (mem_insert_of_mem (mem_singleton_self _))) hne
    have hr : ({h,(arc x y).1,(arc x y).2} : Row)=S := by
      have ha : ({(arc x y).1,(arc x y).2} : Row)={x,y} := by
        rcases le_total x y with hl|hl
        · rw [arc_eq hl]
        · rw [arc_comm,arc_eq hl]
          exact pair_comm _ _
      rw [ha,← hxy,insert_erase hh]
    exact mem_union_left _ (mem_image.mpr ⟨_,mem_filter.mpr
      ⟨hw,hr.symm ▸ long_sub _ _ hS⟩,hr⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

end Erdos272.Scale
