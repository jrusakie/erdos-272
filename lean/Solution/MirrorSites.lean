import Solution.RightFive

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p a b c d e u v x y : ℕ}

def SymmetricAt (S : Row) (p : ℕ) :=
  ∀ i ∈ right S p, ∃ t ∈ left S p, t+i=2*p

lemma mirror_forward (hp : p ∈ S) (ht : (tri S).image (triCode p) = triBox S p)
    (hu : u ∈ left S p) : 2*p-u ∈ right S p := by
  obtain ⟨hu,hl⟩ := mem_filter.mp hu
  have he : (u,p) ∈ (tri S).image (triCode p) :=
    ht.symm ▸ (mem_union.mpr (.inl (mem_edges.mpr ⟨mem_filter.mpr ⟨hu,hl.le⟩,
      mem_filter.mpr ⟨hp,le_rfl⟩,hl⟩)) : (u,p) ∈ triBox S p)
  obtain ⟨⟨a,b⟩,hh,hi⟩ := mem_image.mp he
  obtain ⟨_,_,_,hz⟩ := tri_mem.mp hh
  have : a=u ∧ b=p := by
    simp only [triCode] at hi
    split_ifs at hi <;> simp only [Prod.mk.injEq] at hi <;> omega
  rw [this.1,this.2] at hz
  exact mem_filter.mpr ⟨hz,by omega⟩

lemma symmetry_at (hp : p ∈ S) (ht : (tri S).image (triCode p) = triBox S p)
    (he : #(left S p) = #(right S p)) : SymmetricAt S p := by
  let f (i : ℕ) := 2*p-i
  have hm : (left S p).image f ⊆ right S p := image_subset_iff.mpr fun _ h ↦ mirror_forward hp ht h
  have hh : #((left S p).image f) = #(left S p) := by
    apply card_image_iff.mpr
    intro x hx y hy h
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    unfold f at h
    omega
  intro i hi
  obtain ⟨j,hj,hij⟩ := mem_image.mp ((eq_of_subset_of_card_le hm (by omega)).ge hi)
  have := (mem_filter.mp hj).2
  unfold f at hij
  exact ⟨_,hj,by omega⟩

lemma reflected_gaps (hp : p ∈ S) (ht : (tri S).image (triCode p) = triBox S p)
    (hu : u ∈ right S p) (hv : v ∈ right S p) (h : u<v)
    (hh : ∀ i ∈ right S p, u ≤ i) :
    p+v=2*u ∨ ∃ i ∈ right S p, i < v ∧ i+2*u = v+2*p := by
  have he : (u,v) ∈ (tri S).image (triCode p) :=
    ht.symm ▸ (mem_union.mpr (.inr (mem_edges.mpr ⟨hu,hv,h⟩)) : (u,v) ∈ triBox S p)
  obtain ⟨⟨a,b⟩,hh',hi⟩ := mem_image.mp he
  obtain ⟨ha,_,hab,_⟩ := tri_mem.mp hh'
  have := (mem_filter.mp hu).2
  have h1 : b=u ∧ v+a=2*u := by
    simp only [triCode] at hi
    split_ifs at hi <;> simp only [Prod.mk.injEq] at hi <;> omega
  by_cases h2 : a < p
  · exact .inr ⟨_,mirror_forward hp ht (mem_filter.mpr ⟨ha,h2⟩),by omega,by omega⟩
  by_cases h3 : a=p
  · left; omega
  have := hh a (mem_filter.mpr ⟨ha,by omega⟩)
  omega

end Erdos272.Diagram
