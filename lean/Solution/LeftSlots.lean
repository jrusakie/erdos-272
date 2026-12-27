import Solution.Width

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p x y a b : ℕ}

lemma partners (ht : (tri S).image (triCode p) = triBox S p)
    (hp : p ∈ S) (he : #(left S p) = #(right S p)) :
    ∀ y ∈ right S p, ∃ a ∈ left S p, a+y = 2*p := by
  let f := fun a ↦ 2*p-a
  have hh : (left S p).image f ⊆ right S p := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact reflect_lower ht hp hz
  have hi : Set.InjOn f (↑(left S p) : Set ℕ) := by
    intro z hz t ht he
    have := (mem_filter.mp hz).2
    have := (mem_filter.mp ht).2
    unfold f at he
    omega
  have heq := eq_of_subset_of_card_le hh (by rw [card_image_iff.mpr hi,he])
  intro y hy
  rw [← heq] at hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact ⟨z,hz,by have := (mem_filter.mp hz).2;unfold f;omega⟩

lemma before_pair (ht : (tri S).image (triCode p) = triBox S p)
    (hx : x ∈ right S p) (hy : y ∈ right S p) (he : x < y) :
    ∃ z ∈ S, z+y = 2*x := by
  have hh : (x,y) ∈ triBox S p := mem_union.mpr (.inr (mem_edges.mpr ⟨hx,hy,he⟩))
  rw [← ht] at hh
  obtain ⟨⟨z,t⟩,hz,eq⟩ := mem_image.mp hh
  obtain ⟨hz,_,hlt,_⟩ := tri_mem.mp hz
  have := (mem_filter.mp hx).2
  simp only [triCode] at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
  · omega
  exact ⟨z,hz,by omega⟩

lemma left_used (hx : x ∈ right S p) (hm : ∀ a ∈ right S p, x ≤ a)
    (hr : #(right S p) = 3) (hu : #(unfilled S p) ≤ 1)
    (ha : a ∈ left S p) (hb : b ∈ left S p) (hab : a < b) :
    3*b-2*a ∈ S := by
  have hsub : ¬ right S p ⊆ ({x,2*x-p} : Row) := fun h ↦
    (by have := (card_le_card h).trans card_le_two;omega)
  obtain ⟨y,hy,hny⟩ := not_subset.mp hsub
  simp only [mem_insert,mem_singleton,not_or] at hny
  have hmiss : (x,y) ∈ unfilled S p := by
    by_contra hn
    have := charge_nearest hx hm hy hny.1 hn
    omega
  have hfull : (a,b) ∈ (quad S).image (quadCode p) := by
    by_contra hn
    have hh : (a,b) ∈ unfilled S p := mem_sdiff.mpr
      ⟨mem_union.mpr (.inl (mem_edges.mpr ⟨ha,hb,hab⟩)),hn⟩
    have he := card_le_one.mp hu _ hh _ hmiss
    have hax : a=x := congrArg Prod.fst he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hx).2
    omega
  obtain ⟨⟨c,d⟩,hcd,eq⟩ := mem_image.mp hfull
  obtain ⟨_,_,hlt,_,hd⟩ := quad_mem.mp hcd
  have := (mem_filter.mp ha).2
  simp only [quadCode] at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
  · rwa [eq.1,eq.2] at hd
  omega

end Erdos272.Diagram
