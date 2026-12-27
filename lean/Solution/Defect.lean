import Solution.Median

/- A median proof for the short part of the AP incidence form of Bie.
   Triangles are charged at an outer edge, quadrangles at the first
   edge on the left or the last edge on the right. -/
namespace Erdos272.Diagram
open Finset
variable {S : Row} {p : ℕ}

def Tight (S : Row) : Prop := #S + #(tri S) + #(quad S) = 1 + #(edges S)

lemma balance {a b : ℕ} (h : a ≤ b) (h' : b ≤ a+1) :
    a+1+b + ((a+1).choose 2 + b.choose 2) + (a.choose 2 + b.choose 2) =
      1 + (a+1+b).choose 2 := by
  rcases Nat.eq_or_lt_of_le h with e|e
  · subst b
    linarith only [twice_pairs a,twice_pairs (a+1),twice_pairs (a+1+a)]
  · have he : b = a+1 := by omega
    subst b
    linarith only [twice_pairs a,twice_pairs (a+1),twice_pairs (a+1+(a+1))]

lemma box_bound (hp : p ∈ S) (hl : #(left S p) ≤ #(right S p))
    (hr : #(right S p) ≤ #(left S p)+1) :
    #S + #(triBox S p) + #(quadBox S p) ≤ 1 + #(edges S) := by
  have ht := card_union_le (edges (low S p)) (edges (right S p))
  have hq := card_union_le (edges (left S p)) (edges (right S p))
  rw [edge_exact,edge_exact,size_low hp] at ht
  rw [edge_exact,edge_exact] at hq
  have hb := balance hl hr
  rw [size_split hp] at hb
  rw [edge_exact,← hb]
  exact Nat.add_le_add (Nat.add_le_add_left ht _) hq

theorem diagram_bound (hs : S.Nonempty) :
    #S + #(tri S) + #(quad S) ≤ 1 + #(edges S) := by
  obtain ⟨p,hp,hl,hr⟩ := median hs
  rw [← tri_size p S,← quad_size p S]
  exact (Nat.add_le_add (Nat.add_le_add_left (card_le_card (tri_maps p S)) _)
    (card_le_card (quad_maps p S))).trans (box_bound hp hl hr)

lemma full_boxes (ht : Tight S) (hp : p ∈ S) (hl : #(left S p) ≤ #(right S p))
    (hr : #(right S p) ≤ #(left S p)+1) :
    (tri S).image (triCode p) = triBox S p ∧ (quad S).image (quadCode p) = quadBox S p := by
  have hb := box_bound hp hl hr
  have h1 := card_le_card (tri_maps p S)
  have h2 := card_le_card (quad_maps p S)
  unfold Tight at ht
  rw [← tri_size p S,← quad_size p S] at ht
  exact ⟨eq_of_subset_of_card_le (tri_maps p S) (by omega),
    eq_of_subset_of_card_le (quad_maps p S) (by omega)⟩

lemma reflect_lower (he : (tri S).image (triCode p) = triBox S p)
    (hp : p ∈ S) {x : ℕ} (hx : x ∈ left S p) : 2*p-x ∈ right S p := by
  obtain ⟨hx',hlt⟩ := mem_filter.mp hx
  have hm : (x,p) ∈ triBox S p := mem_union.mpr (.inl (mem_edges.mpr
    ⟨mem_filter.mpr ⟨hx',hlt.le⟩,mem_filter.mpr ⟨hp,le_rfl⟩,hlt⟩))
  rw [← he] at hm
  obtain ⟨⟨a,b⟩,hh,eq⟩ := mem_image.mp hm
  obtain ⟨_,_,hab,hc⟩ := tri_mem.mp hh
  simp only [triCode] at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
  · obtain ⟨rfl,rfl⟩ := eq
    exact mem_filter.mpr ⟨hc,by omega⟩
  · omega

lemma extend_right (he : (quad S).image (quadCode p) = quadBox S p)
    {x y : ℕ} (hx : x ∈ right S p) (hy : y ∈ right S p) (hlt : x < y) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ p ≤ b ∧ b < x ∧ a+x = 2*b ∧ b+y = 2*x := by
  have hm : (x,y) ∈ quadBox S p := mem_union.mpr (.inr (mem_edges.mpr ⟨hx,hy,hlt⟩))
  rw [← he] at hm
  obtain ⟨⟨a,b⟩,hh,eq⟩ := mem_image.mp hm
  obtain ⟨ha,hb,hab,_⟩ := quad_mem.mp hh
  have hp := (mem_filter.mp hx).2
  simp only [quadCode] at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
  · omega
  · exact ⟨a,ha,b,hb,by omega⟩

lemma right_spacing (he : (quad S).image (quadCode p) = quadBox S p)
    {x : ℕ} (hx : x ∈ right S p) (hmin : ∀ y ∈ right S p, x ≤ y)
    {y : ℕ} (hy : y ∈ right S p) (hne : y ≠ x) :
    p + y = 2*x ∧ ∃ a ∈ S, a+x = 2*p := by
  obtain ⟨a,ha,b,hb,_,hpb,hbx,h1,h2⟩ := extend_right he hx hy
    (lt_of_le_of_ne (hmin _ hy) hne.symm)
  have hb' : b = p := by
    by_contra hn
    exact hbx.not_ge (hmin _ (mem_filter.mpr ⟨hb,by omega⟩))
  exact ⟨by omega,a,ha,by omega⟩

lemma width_two (he : (quad S).image (quadCode p) = quadBox S p) :
    #(right S p) ≤ 2 := by
  rcases (right S p).eq_empty_or_nonempty with h|h
  · simp [h]
  let x := (right S p).min' h
  have hx : x ∈ right S p := min'_mem _ _
  have hmin : ∀ y ∈ right S p, x ≤ y := fun _ hy ↦ min'_le _ _ hy
  have hsub : right S p ⊆ ({x,2*x-p} : Row) := by
    intro y hy
    by_cases hn : y=x
    · exact mem_insert.mpr (.inl hn)
    · have hxy := (right_spacing he hx hmin hy hn).1
      exact mem_insert_of_mem (mem_singleton.mpr (by omega))
  exact (card_le_card hsub).trans card_le_two

end Erdos272.Diagram
