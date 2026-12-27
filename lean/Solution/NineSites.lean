import Solution.LeftFree

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p a b c d e u v x y : ℕ}

lemma no_four_right (hp : p ∈ S) (ht : (tri S).image (triCode p) = triBox S p)
    (hs : SymmetricAt S p) (hh : #(right S p) = 4)
    (hk : #(unfilled S p \ doubles S p) ≤ 1) : False := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hbc,hcd,_⟩ := four_positions hh.ge
  have he : ({a,b,c,d} : Row) = right S p := by
    refine eq_of_subset_of_card_le (insert_subset ha (insert_subset hb
      (insert_subset hc (singleton_subset_iff.mpr hd)))) ?_
    rw [hh]
    simp (disch := simp only [mem_insert,mem_singleton];omega) only
      [card_insert_of_notMem,card_singleton,le_refl]
  have hf : ∀ i ∈ right S p, i=a ∨ i=b ∨ i=c ∨ i=d := by
    intro i hi
    simpa only [← he,mem_insert,mem_singleton] using hi
  have hm : ∀ i ∈ right S p, a ≤ i := fun i hi ↦ by have := hf i hi;omega
  have h0 := (mem_filter.mp ha).2
  have h1 : p+b=2*a ∨ a+2*a=b+2*p := by
    rcases reflected_gaps hp ht ha hb hab hm with h|⟨i,hi,_,_⟩
    · exact .inl h
    have := hf i hi
    omega
  have h2 : a+2*a=c+2*p ∨ b+2*a=c+2*p := by
    rcases reflected_gaps hp ht ha hc (by omega) hm with h|⟨i,hi,_,_⟩
    · omega
    have := hf i hi
    omega
  have h3 : b+2*a=d+2*p ∨ c+2*a=d+2*p := by
    rcases reflected_gaps hp ht ha hd (by omega) hm with h|⟨i,hi,_,_⟩
    · omega
    have := hf i hi
    omega
  have h4 : a+d = 2*b ∨ a+d = 2*c := by
    rcases reflected_alternative hp ht hs hh.ge hk ha hd (by omega) with ⟨i,hi,_⟩|⟨i,hi,_⟩
    · have := hf i hi;omega
    have := hf i (mem_filter.mpr ⟨hi,by omega⟩)
    omega
  have h5 : p+b=2*a ∧ c+2*p=3*a ∧ d+4*p=5*a := by omega
  rcases reflected_alternative hp ht hs hh.ge hk hb hd (by omega) with ⟨i,hi,_⟩|⟨i,hi,_⟩
  · have := hf i hi;omega
  have := hf i (mem_filter.mpr ⟨hi,by omega⟩)
  omega

lemma nine_score (hn : S.Nonempty) (hs : 9 ≤ #S) : 2 ≤ corrected S := by
  by_cases hh : 10 ≤ #S
  · exact ten_score hn hh
  obtain ⟨p,hp,hl,hr⟩ := median hn
  have hs' := size_split hp
  have h1 := card_le_card (tri_maps p S)
  have h2 := card_sdiff_add_card_eq_card (quad_maps p S)
  rw [tri_size] at h1
  rw [quad_size] at h2
  have hw := doubles_bound p S
  have hb := box_bound hp hl hr
  have hd := right_four (S:=S) (p:=p) (by omega)
  have hq : #(unfilled S p)+#(quad S)=#(quadBox S p) := h2
  have he : #S + #(tri S) + #(quad S) + #(windows S) + 2 ≤ 1 + #(edges S) + #(sept S) := by
    by_contra! h
    have ht := (near_bound hp hl hr).2 (by omega)
    have hk := card_sdiff_add_card_eq_card (show doubles S p ⊆ unfilled S p from filter_subset _ _)
    exact no_four_right hp ht (symmetry_at hp ht (by omega)) (by omega) (by omega)
  have hz : (#S : ℚ) + #(tri S) + #(quad S) + #(windows S) + 2 ≤ 1 + #(edges S) + #(sept S) :=
    by exact_mod_cast he
  unfold corrected score defect
  linarith

end Erdos272.Diagram
