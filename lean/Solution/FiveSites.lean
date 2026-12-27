import Solution.FiveChart

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p a b c d e u v i j : ℕ}

lemma five_positions (h : 5 ≤ #S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S,
    a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ∀ x ∈ S, x=a ∨ x=b ∨ x=c ∨ x=d ∨ e ≤ x := by
  let a := S.min' (card_pos.mp (by omega))
  have ha : a ∈ S := min'_mem _ _
  have hb : 4 ≤ #(S.erase a) := by rw [card_erase_of_mem ha];omega
  obtain ⟨b,hb,c,hc,d,hd,e,he,hbc,hcd,hde,hf⟩ := four_positions hb
  have hh : a < b := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  exact ⟨_,ha,_,(mem_erase.mp hb).2,_,(mem_erase.mp hc).2,_,(mem_erase.mp hd).2,_,
    (mem_erase.mp he).2,hh,hbc,hcd,hde,
    fun x hx ↦ or_iff_not_imp_left.mpr fun hn ↦ hf _ (mem_erase.mpr ⟨hn,hx⟩)⟩

lemma shape_right (hd : ∀ t ∈ unfilled S p \ doubles S p, t = (i,j)) (hu : u ∈ right S p)
    (hv : v ∈ right S p) (hlt : u < v) :
    i=u ∧ j=v ∨ (∃ i ∈ right S p, u < i ∧ i < v ∧ u+v=2*i) ∨ (∃ i ∈ S, p ≤ i ∧ i < u ∧ v+i=2*u) := by
  have he := (mem_filter.mp hu).2
  by_cases hh : (u,v) ∈ (quad S).image (quadCode p)
  · obtain ⟨⟨a,b⟩,hb,hc⟩ := mem_image.mp hh
    obtain ⟨_,hb,h1,_⟩ := quad_mem.mp hb
    right;right
    refine ⟨b,hb,?_⟩
    simp only [quadCode] at hc
    split_ifs at hc <;> simp only [Prod.mk.injEq] at hc <;> omega
  by_cases hn : (u,v) ∈ doubles S p
  case neg =>
    have he := hd (u,v) (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_union.mpr (.inr (mem_edges.mpr ⟨hu,hv,hlt⟩)),hh⟩,hn⟩)
    exact .inl (Prod.mk.inj he.symm)
  right
  obtain ⟨_,i,hi,hx⟩ := mem_filter.mp hn
  change u+v=2*i at hx
  exact .inl ⟨_,mem_filter.mpr ⟨hi,by omega⟩,by omega,by omega,hx⟩

lemma charts (hd : ∀ t ∈ unfilled S p \ doubles S p, t = (i,j))
    (hf : ∀ x ∈ right S p, x=a ∨ x=b ∨ x=c ∨ x=d ∨ e ≤ x)
    (hu : u ∈ right S p) (hv : v ∈ right S p) (hlt : u < v) (hle : v ≤ e) :
    i=u ∧ j=v ∨
    (∃ t, (t=a ∨ t=b ∨ t=c ∨ t=d) ∧ u<t ∧ t<v ∧ u+v=2*t) ∨
    (∃ t, (t=p ∨ t=a ∨ t=b ∨ t=c ∨ t=d) ∧ t<u ∧ v+t=2*u) := by
  rcases shape_right hd hu hv hlt with h|⟨t,ht,ht'⟩|⟨t,ht,h1,h2,h3⟩
  · exact .inl h
  · have := hf t ht
    exact .inr (.inl ⟨t,by omega,ht'⟩)
  · refine .inr (.inr ⟨t,?_,h2,h3⟩)
    by_cases h : p<t
    · have := hf t (mem_filter.mpr ⟨ht,h⟩)
      omega
    omega

end Erdos272.Diagram
