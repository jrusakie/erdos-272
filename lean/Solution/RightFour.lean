import Solution.MedianDoubles
namespace Erdos272.Diagram
open Finset
variable {S : Row} {p x y z u v w i j : ℕ}

lemma four_positions (h : 4 ≤ #S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, x < y ∧ y < z ∧ z < w ∧
      ∀ a ∈ S, a=x ∨ a=y ∨ a=z ∨ w ≤ a := by
  let A := S
  let x := A.min' (card_pos.mp (by unfold A;omega))
  have hx : x ∈ S := min'_mem _ _
  let B := S.erase x
  have hb : 3 ≤ #B := by unfold B;rw [card_erase_of_mem hx];omega
  let y := B.min' (card_pos.mp (by omega))
  have hy : y ∈ B := min'_mem _ _
  let C := B.erase y
  have hc : 2 ≤ #C := by unfold C;rw [card_erase_of_mem hy];omega
  let z := C.min' (card_pos.mp (by omega))
  have hz : z ∈ C := min'_mem _ _
  let U := C.erase z
  have hu : 1 ≤ #U := by unfold U;rw [card_erase_of_mem hz];omega
  let w := U.min' (card_pos.mp hu)
  have hw : w ∈ U := min'_mem _ _
  have hx' : x < y := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  have hy' : y < z := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hz).2) (mem_erase.mp hz).1.symm
  have hz' : z < w := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hw).2) (mem_erase.mp hw).1.symm
  have hs : C ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨_,hx,_,(mem_erase.mp hy).2,_,hs hz,_,hs (mem_erase.mp hw).2,hx',hy',hz',?_⟩
  intro a ha
  refine or_iff_not_imp_left.mpr fun h1 ↦ or_iff_not_imp_left.mpr fun h2 ↦
    or_iff_not_imp_left.mpr fun h3 ↦ ?_
  exact min'_le _ _ (mem_erase.mpr ⟨h3,mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,ha⟩⟩⟩)

lemma split_right (hd : unfilled S p ⊆ doubles S p) (hu : u ∈ right S p)
    (hv : v ∈ right S p) (hlt : u < v) :
    (∃ i ∈ right S p, u < i ∧ i < v ∧ u+v=2*i) ∨ (∃ i ∈ S, p ≤ i ∧ i < u ∧ v+i=2*u) := by
  have he := (mem_filter.mp hu).2
  by_cases hh : (u,v) ∈ (quad S).image (quadCode p)
  · obtain ⟨⟨a,b⟩,hb,hc⟩ := mem_image.mp hh
    obtain ⟨_,hb,h1,_⟩ := quad_mem.mp hb
    right
    refine ⟨b,hb,?_⟩
    simp only [quadCode] at hc
    split_ifs at hc <;> simp only [Prod.mk.injEq] at hc <;> omega
  have hn := hd (mem_sdiff.mpr ⟨mem_union.mpr (.inr (mem_edges.mpr ⟨hu,hv,hlt⟩)),hh⟩)
  obtain ⟨_,i,hi,hx⟩ := mem_filter.mp hn
  change u+v=2*i at hx
  exact .inl ⟨_,mem_filter.mpr ⟨hi,by omega⟩,by omega,by omega,hx⟩

lemma right_four (hh : 4 ≤ #(right S p)) : #(doubles S p) < #(unfilled S p) := by
  by_contra! h
  have hd : unfilled S p ⊆ doubles S p := (eq_of_subset_of_card_le (filter_subset _ _) h).ge
  obtain ⟨x,hx,y,hy,z,hz,w,hw,hxy,hyz,hzw,hf⟩ := four_positions hh
  have hpx := (mem_filter.mp hx).2
  have h1 : ∀ i ∈ S, p ≤ i → i < x → i=p := by
    intro i hi hp hh
    by_contra hn
    have := hf i (mem_filter.mpr ⟨hi,by omega⟩)
    omega
  have h2 : y+p=2*x := by
    rcases split_right hd hx hy hxy with ⟨i,hi,_,_,_⟩|⟨i,hi,hu,hv,_⟩
    · have := hf i hi;omega
    have := h1 _ hi hu hv;omega
  have h3 : x+z=2*y := by
    rcases split_right hd hx hz (by omega) with ⟨i,hi,_,_,_⟩|⟨i,hi,_,_,_⟩
    · have := hf i hi;omega
    omega
  have h4 : x+w=2*z := by
    rcases split_right hd hx hw (by omega) with ⟨i,hi,_,_,_⟩|⟨i,hi,_,_,_⟩
    · have := hf i hi;omega
    omega
  rcases split_right hd hy hw (by omega) with ⟨i,hi,_,_,_⟩|⟨i,hi,_,_,_⟩
  · have := hf i hi;omega
  omega

end Erdos272.Diagram
