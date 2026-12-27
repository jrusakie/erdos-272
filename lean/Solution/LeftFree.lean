import Solution.MirrorSites

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p a b c d e u v x y : ℕ}

lemma left_free (hh : 4 ≤ #(right S p))
    (hk : #(unfilled S p \ doubles S p) ≤ 1) (ha : a < p)
    (hu : (a,b) ∈ unfilled S p) : (a,b) ∈ doubles S p := by
  by_contra hn
  have hd : ∀ t ∈ unfilled S p \ doubles S p, t = (a,b) :=
    fun t ht ↦ card_le_one.mp hk t ht _ (mem_sdiff.mpr ⟨hu,hn⟩)
  have good {u v : ℕ} (h1 : u ∈ right S p) (h2 : v ∈ right S p) (h : u < v) :
      (∃ i ∈ right S p, u < i ∧ i < v ∧ u+v=2*i) ∨ (∃ i ∈ S, p ≤ i ∧ i < u ∧ v+i=2*u) :=
    (shape_right hd h1 h2 h).resolve_left (by have := (mem_filter.mp h1).2;omega)
  obtain ⟨x,hx,y,hy,z,hz,w,hw,hxy,hyz,hzw,hf⟩ := four_positions hh
  have hpx := (mem_filter.mp hx).2
  have h1 : ∀ i ∈ S, p ≤ i → i < x → i=p := by
    intro i hi hp hh
    by_contra hn
    have := hf i (mem_filter.mpr ⟨hi,by omega⟩)
    omega
  have h2 : y+p=2*x := by
    rcases good hx hy hxy with ⟨i,hi,_,_,_⟩|⟨i,hi,hu,hv,_⟩
    · have := hf i hi;omega
    have := h1 _ hi hu hv;omega
  have h3 : x+z=2*y := by
    rcases good hx hz (by omega) with ⟨i,hi,_,_,_⟩|⟨i,hi,_,_,_⟩
    · have := hf i hi;omega
    omega
  have h4 : x+w=2*z := by
    rcases good hx hw (by omega) with ⟨i,hi,_,_,_⟩|⟨i,hi,_,_,_⟩
    · have := hf i hi;omega
    omega
  rcases good hy hw (by omega) with ⟨i,hi,_,_,_⟩|⟨i,hi,_,_,_⟩
  · have := hf i hi;omega
  omega

lemma reflected_alternative (hp : p ∈ S) (ht : (tri S).image (triCode p) = triBox S p)
    (hs : SymmetricAt S p) (hh : 4 ≤ #(right S p))
    (hk : #(unfilled S p \ doubles S p) ≤ 1)
    (hu : u ∈ right S p) (hv : v ∈ right S p) (h : u<v) :
    (∃ i ∈ right S p, u+v=2*i) ∨ (∃ i ∈ S, i+3*u=2*v+2*p) := by
  obtain ⟨a,ha,ha'⟩ := hs v hv
  obtain ⟨b,hb,hb'⟩ := hs u hu
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp hb).2
  by_cases he : (a,b) ∈ (quad S).image (quadCode p)
  · obtain ⟨⟨c,d⟩,hd,hcd⟩ := mem_image.mp he
    obtain ⟨_,_,hlt,_,hz⟩ := quad_mem.mp hd
    refine .inr ⟨_,hz,?_⟩
    simp only [quadCode] at hcd
    split_ifs at hcd <;> simp only [Prod.mk.injEq] at hcd <;> omega
  have hf := left_free hh hk h1 (mem_sdiff.mpr
    ⟨mem_union.mpr (.inl (mem_edges.mpr ⟨ha,hb,by omega⟩)),he⟩)
  obtain ⟨_,i,hi,hx⟩ := mem_filter.mp hf
  change a+b=2*i at hx
  exact .inl ⟨_,mirror_forward hp ht (mem_filter.mpr ⟨hi,by omega⟩),by omega⟩

end Erdos272.Diagram
