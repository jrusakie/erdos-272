import Solution.LeftTest

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F : Family} {n h x y e : ℕ} {S T : Row} {p : Pair}

def actual (n h : ℕ) (F : Family) :=
  (edges (outside n h)).filter fun p ↦ ({h,p.1,p.2} : Row) ∈ F
noncomputable def unused (n h : ℕ) (F : Family) :=
  edges (outside n h) \ (actual n h F ∪ reserved (Omits F h))
def blocked (h e : ℕ) (p : Pair) : Prop :=
  p.1 % e = h % e ∧ p.2 % e = h % e
noncomputable def barred (n h e : ℕ) (F : Family) :=
  (unused n h F).filter (blocked h e)
noncomputable def ordinaryRows (F : Family) := F.filter Ordinary

lemma edges_exact (S : Row) : #(edges S) = (#S).choose 2 := by
  apply le_antisymm (edge_card _)
  rw [← card_powersetCard]
  have hu : powersetCard 2 S ⊆ (edges S).image (fun p ↦ ({p.1,p.2} : Row)) := by
    intro T ht
    obtain ⟨hb,h2⟩ := mem_powersetCard.mp ht
    obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp h2
    have hx := hb (mem_insert_self _ _)
    have hy := hb (mem_insert_of_mem (mem_singleton_self _))
    rcases lt_or_gt_of_ne hne with h|h
    · exact mem_image.mpr ⟨(x,y),mem_edges.mpr ⟨hx,hy,h⟩,rfl⟩
    · exact mem_image.mpr ⟨(y,x),mem_edges.mpr ⟨hy,hx,h⟩,pair_comm _ _⟩
  exact (card_le_card hu).trans card_image_le

lemma real_contact (hm : Meets F) (hp : (x,y) ∈ actual n h F)
    (hs : S ∈ Omits F h) : x ∈ S ∨ y ∈ S := by
  obtain ⟨z,hz⟩ := hm S (omit_sub _ _ hs) _ (mem_filter.mp hp).2
  obtain ⟨h1,h2⟩ := mem_inter.mp hz
  change z ∈ ({h,x,y} : Row) at h2
  simp only [mem_insert,mem_singleton] at h2
  rcases h2 with rfl|rfl|rfl
  · exact ((mem_filter.mp hs).2 h1).elim
  · exact Or.inl h1
  · exact Or.inr h1

lemma reserve_clean (hm : Meets F) (n h : ℕ) :
    Disjoint (actual n h F) (reserved (Omits F h)) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hq
  obtain ⟨_,T,ht,_,_,hl,hr⟩ := mem_filter.mp hs
  rcases real_contact hm hp ht with h|h
  · exact hl.not_ge (site_bounds h).1
  · exact hr.not_ge (site_bounds h).2

lemma unused_size (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n) :
    #(unused n h F) + #(actual n h F) + #(reserved (Omits F h)) = (n-1).choose 2 := by
  have hs : actual n h F ∪ reserved (Omits F h) ⊆ edges (outside n h) :=
    union_subset (filter_subset _ _) (reserved_edges hf)
  rw [unused,add_assoc,← card_union_of_disjoint (reserve_clean hm n h),
    card_sdiff_add_card_eq_card hs,edges_exact,outside_card hh]

lemma ordinary_inter (hs : Ordinary S) (ht : Ordinary T) (hme : (S ∩ T).Nonempty) :
    Ordinary (S ∩ T) := by
  obtain ⟨a,b,_,rfl⟩ := hs
  obtain ⟨c,d,_,rfl⟩ := ht
  obtain ⟨x,hx⟩ := hme
  simp only [mem_inter,mem_Icc] at hx
  refine ⟨max a c,min b d,by omega,?_⟩
  ext i
  simp only [mem_inter,mem_Icc]
  omega

lemma ordinary_price (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n) :
    #(ordinaryRows (Omits F h)) ≤ n + #(reserved (Omits F h)) := by
  let I := ordinaryRows (Omits F h)
  have hs : I ⊆ Omits F h := filter_subset _ _
  have hm' := meets_sub hm (hs.trans (omit_sub _ _))
  have hi : IntervalMeets I := fun S hS T hT _ ↦
    ordinary_inter (mem_filter.mp hS).2 (mem_filter.mp hT).2 (hm' S hS T hT)
  have ht := omitter_rank hm' hi (fun _ hS ↦ omit_outside hf (hs hS))
    (P:=∅) (fun _ _ ↦ empty_subset _) (empty_subset _)
  have hu : drop I ⊆ drop (Omits F h) := by
    intro S hS
    obtain ⟨h1,T,h2,he⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hs h1,T,hs h2,he⟩
  rw [card_empty,add_zero,outside_card hh,Nat.sub_add_cancel ((mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2)] at ht
  rw [reserved_size]
  exact ht.trans (Nat.add_le_add_left (card_le_card hu) _)

lemma shortest_gap (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (hs : S ∈ Omits F h) :
    (n-1-#S).choose 2 ≤ #(unused n h F) + #(reserved (Omits F h)) := by
  have hu : edges (outside n h \ S) ⊆ unused n h F ∪ reserved (Omits F h) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp
    obtain ⟨hx',hxS⟩ := mem_sdiff.mp hx
    obtain ⟨hy',hyS⟩ := mem_sdiff.mp hy
    by_cases hq : (x,y) ∈ reserved (Omits F h)
    · exact mem_union_right _ hq
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_edges.mpr ⟨hx',hy',hxy⟩,?_⟩)
    intro hr
    exact hyS ((real_contact hm ((mem_union.mp hr).resolve_right hq) hs).resolve_left hxS)
  have hv := (card_le_card hu).trans (card_union_le _ _)
  rwa [edges_exact,card_sdiff_of_subset (omit_outside hf hs),outside_card hh] at hv

end Erdos272.Scale
