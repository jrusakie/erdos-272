import Solution.ShortRank

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p x y : ℕ}

def unfilled (S : Row) (p : ℕ) := quadBox S p \ (quad S).image (quadCode p)

lemma charge_nearest (hx : x ∈ right S p) (hm : ∀ a ∈ right S p, x ≤ a)
    (hy : y ∈ right S p) (hne : y ≠ x) (hmiss : (x,y) ∉ unfilled S p) :
    p + y = 2*x := by
  have he := lt_of_le_of_ne (hm _ hy) hne.symm
  have hh : (x,y) ∈ (quad S).image (quadCode p) := by
    exact Classical.byContradiction fun h ↦ hmiss (mem_sdiff.mpr
      ⟨mem_union.mpr (.inr (mem_edges.mpr ⟨hx,hy,he⟩)),h⟩)
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp hh
  obtain ⟨_,hb,hlt,_⟩ := quad_mem.mp hab
  have hpx := (mem_filter.mp hx).2
  simp only [quadCode] at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
  · omega
  by_cases hip : p < b
  · have := hm _ (mem_filter.mpr ⟨hb,hip⟩)
    omega
  omega

lemma nearest_bound (hx : x ∈ right S p) (hm : ∀ a ∈ right S p, x ≤ a) :
    #(right S p) ≤ #(unfilled S p) + 2 ∧
    (2*x-p ∉ right S p → #(right S p) ≤ #(unfilled S p) + 1) := by
  let V := insert x ((unfilled S p).image Prod.snd)
  have hc : #V ≤ #(unfilled S p) + 1 := (card_insert_le _ _).trans
    (Nat.succ_le_succ card_image_le)
  have hs : ∀ y ∈ right S p, y ∈ V ∨ y = 2*x-p := by
    intro y hy
    by_cases h : y=x
    · exact .inl (mem_insert.mpr (.inl h))
    by_cases h' : (x,y) ∈ unfilled S p
    · exact .inl (mem_insert_of_mem (mem_image.mpr ⟨_,h',rfl⟩))
    exact .inr (by have := charge_nearest hx hm hy h h';omega)
  constructor
  · have hh : right S p ⊆ insert (2*x-p) V := fun y hy ↦ mem_insert.mpr (hs y hy).symm
    exact (card_le_card hh).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hc))
  · intro hn
    have hh : right S p ⊆ V := fun y hy ↦ (hs y hy).resolve_right (fun h ↦ hn (h ▸ hy))
    exact (card_le_card hh).trans hc

lemma near_bound (hp : p ∈ S) (hl : #(left S p) ≤ #(right S p))
    (hr : #(right S p) ≤ #(left S p)+1) :
    #S + #(tri S) + #(quad S) + #(unfilled S p) ≤ 1 + #(edges S) ∧
    (#(triBox S p) = #(tri S) → (tri S).image (triCode p) = triBox S p) := by
  have hb := box_bound hp hl hr
  have h1 := card_le_card (tri_maps p S)
  have h2 := card_sdiff_add_card_eq_card (quad_maps p S)
  rw [tri_size] at h1
  rw [quad_size] at h2
  unfold unfilled
  exact ⟨by omega,fun he ↦ eq_of_subset_of_card_le (tri_maps p S) (by rw [tri_size,he])⟩

lemma defect_width (hn : S.Nonempty) :
    #S / 2 + #S + #(tri S) + #(quad S) ≤ 3 + #(edges S) := by
  obtain ⟨p,hp,hl,hr⟩ := median hn
  have hh : #(right S p) ≤ #(unfilled S p) + 2 := by
    rcases (right S p).eq_empty_or_nonempty with h|h
    · simp [h]
    · exact (nearest_bound (min'_mem _ h) (fun _ hx ↦ min'_le _ _ hx)).1
  have := size_split hp
  have := (near_bound hp hl hr).1
  omega

lemma seven_shape (hn : S.Nonempty) (hs : 7 ≤ #S)
    (he : #(edges S) ≤ #S + #(tri S) + #(quad S)) :
    ∃ p x, p ∈ S ∧ x ∈ S ∧ p < x ∧ 2*x-p ∈ S ∧
      (∀ a ∈ right S p, x ≤ a) ∧ #(unfilled S p) ≤ 1 ∧
      #(left S p) = 3 ∧ #(right S p) = 3 ∧
      (tri S).image (triCode p) = triBox S p := by
  obtain ⟨p,hp,hl,hr⟩ := median hn
  have hs' := size_split hp
  have ⟨h0,h1⟩ := near_bound hp hl hr
  have hr' : (right S p).Nonempty := card_pos.mp (by omega)
  let x := (right S p).min' hr'
  have hx : x ∈ right S p := min'_mem _ _
  have ⟨hu,hv⟩ := nearest_bound hx (fun _ h ↦ min'_le _ _ h)
  have h2 : 2*x-p ∈ right S p := Classical.byContradiction fun h ↦ by have := hv h;omega
  have hh := box_bound hp hl hr
  have ht := card_le_card (tri_maps p S)
  have hq := card_sdiff_add_card_eq_card (quad_maps p S)
  rw [tri_size] at ht
  rw [quad_size] at hq
  unfold unfilled at hu
  exact ⟨p,x,hp,(mem_filter.mp hx).1,(mem_filter.mp hx).2,(mem_filter.mp h2).1,
    (fun _ h ↦ min'_le _ _ h),(by unfold unfilled; omega),by omega,by omega,h1 (by omega)⟩

end Erdos272.Diagram
