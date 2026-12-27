import Solution.OctaveRank

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def triCap (m : ℕ) := (m/2).choose 2 + ((m+1)/2).choose 2
def quadCap (m : ℕ) := (m/3).choose 2 + ((m+1)/3).choose 2 + ((m+2)/3).choose 2

lemma tri_bound (hs : S.Nonempty) : #(tri S) ≤ triCap #S := by
  obtain ⟨p,hp,hl,hr⟩ := median hs
  have he := size_split hp
  have h := (card_le_card (tri_maps p S)).trans (card_union_le _ _)
  rw [tri_size,edge_exact,edge_exact,size_low hp] at h
  rw [triCap,show #S/2 = #(right S p) by omega,show (#S+1)/2 = #(left S p)+1 by omega,
      Nat.add_comm]
  exact h

lemma cut (S : Row) (i : ℕ) (h : i < #S) : ∃ p ∈ S, #(left S p) = i := by
  let j : Fin #S := ⟨i,h⟩
  let f := S.orderEmbOfFin rfl
  refine ⟨f j,orderEmbOfFin_mem S rfl j,?_⟩
  have he : left S (f j) = (Iio j).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx',hlt⟩ := mem_filter.mp hx
      have hxf : x ∈ Set.range f := by
        rw [show Set.range f = S from range_orderEmbOfFin S rfl]
        exact hx'
      obtain ⟨k,rfl⟩ := hxf
      exact mem_image.mpr ⟨k,mem_Iio.mpr (f.lt_iff_lt.mp hlt),rfl⟩
    · intro hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨orderEmbOfFin_mem S rfl k,f.lt_iff_lt.mpr (mem_Iio.mp hk)⟩
  rw [he,card_image_of_injective _ f.injective,Fin.card_Iio]

def thirds (a b : ℕ) (e : Cord) : Cord :=
  if e.2 < a then e else if 2*e.2-e.1 < b then (e.2,2*e.2-e.1)
  else (2*e.2-e.1,3*e.2-2*e.1)
def mid (S : Row) (a b : ℕ) := S.filter fun x ↦ a ≤ x ∧ x < b
def high (S : Row) (b : ℕ) := S.filter fun x ↦ b ≤ x

lemma tri_part (S : Row) (hab : a ≤ b) :
    #(left S a) + #(mid S a b) = #(left S b) ∧ #(left S b) + #(high S b) = #S := by
  constructor
  · have hh : left S a ∪ mid S a b = left S b := by
      ext x
      simp only [left,mid,mem_filter,mem_union]
      exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1,lt_of_lt_of_le h.2 hab⟩)
          (fun h ↦ ⟨h.1,h.2.2⟩),fun h ↦ (lt_or_ge x a).imp
          (fun h' ↦ ⟨h.1,h'⟩) (fun h' ↦ ⟨h.1,h',h.2⟩)⟩
    rw [← hh,card_union_of_disjoint]
    exact disjoint_left.mpr fun _ hl hm ↦ (mem_filter.mp hl).2.not_ge (mem_filter.mp hm).2.1
  simpa [left,high] using card_filter_add_card_filter_not (s:=S) (fun x ↦ x < b)

end Tower
end Erdos272.Diagram
