import Solution.Omitted
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace Erdos272.Diagram
open Finset

def left (S : Row) (p : ℕ) := S.filter fun x ↦ x < p
def right (S : Row) (p : ℕ) := S.filter fun x ↦ p < x
def low (S : Row) (p : ℕ) := S.filter fun x ↦ x ≤ p

variable {S : Row} {p : ℕ}

lemma edge_exact (S : Row) : #(edges S) = (#S).choose 2 := by
  apply le_antisymm (edge_card S)
  rw [← card_powersetCard]
  refine le_trans (b := #((edges S).image fun t ↦ ({t.1,t.2} : Row)))
    (card_le_card ?_) card_image_le
  intro T ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc
  have hx := hs (mem_insert_self _ _)
  have hy := hs (mem_insert_of_mem (mem_singleton_self _))
  rcases lt_or_gt_of_ne hne with h|h
  · exact mem_image.mpr ⟨(x,y),mem_edges.mpr ⟨hx,hy,h⟩,rfl⟩
  · exact mem_image.mpr ⟨(y,x),mem_edges.mpr ⟨hy,hx,h⟩,Finset.pair_comm _ _⟩

lemma low_split (hp : p ∈ S) : low S p = insert p (left S p) := by
  ext x
  simp only [low,left,mem_filter,mem_insert]
  constructor
  · intro h
    rcases lt_or_eq_of_le h.2 with he|he
    · exact .inr ⟨h.1,he⟩
    · exact .inl he
  · rintro (rfl|⟨hs,hlt⟩)
    · exact ⟨hp,le_rfl⟩
    exact ⟨hs,hlt.le⟩

lemma size_low (hp : p ∈ S) : #(low S p) = #(left S p)+1 := by
  rw [low_split hp,card_insert_of_notMem]
  simp [left]

lemma size_split (hp : p ∈ S) : #(left S p)+1+#(right S p) = #S := by
  rw [← size_low hp]
  simpa [left,right,low] using card_filter_add_card_filter_not (s:=S) (fun x ↦ x ≤ p)

lemma median (hs : S.Nonempty) :
    ∃ p ∈ S, #(left S p) ≤ #(right S p) ∧ #(right S p) ≤ #(left S p)+1 := by
  have hn := card_pos.mpr hs
  let i : Fin #S := ⟨(#S-1)/2,by omega⟩
  let f := S.orderEmbOfFin rfl
  have hp := orderEmbOfFin_mem S rfl i
  have he : left S (f i) = (Iio i).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx',hlt⟩ := mem_filter.mp hx
      have hxf : x ∈ Set.range f := by
        rw [show Set.range f = S from range_orderEmbOfFin S rfl]
        exact hx'
      obtain ⟨j,rfl⟩ := hxf
      exact mem_image.mpr ⟨j,mem_Iio.mpr (f.lt_iff_lt.mp hlt),rfl⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨orderEmbOfFin_mem S rfl j,f.lt_iff_lt.mpr (mem_Iio.mp hj)⟩
  have hx : #(left S (f i)) = (#S-1)/2 := by
    rw [he,card_image_of_injective _ f.injective,Fin.card_Iio]
  have hw : #(left S (f i))+1+#(right S (f i)) = #S := size_split hp
  exact ⟨f i,hp,by omega⟩

def tri (S : Row) := (edges S).filter fun t ↦ 2*t.2-t.1 ∈ S
def quad (S : Row) := (tri S).filter fun t ↦ 3*t.2-2*t.1 ∈ S

def triCode (p : ℕ) (t : ℕ × ℕ) :=
  if t.2 ≤ p then t else (t.2,2*t.2-t.1)
def quadCode (p : ℕ) (t : ℕ × ℕ) :=
  if t.2 < p then t else (2*t.2-t.1,3*t.2-2*t.1)

def triBox (S : Row) (p : ℕ) := edges (low S p) ∪ edges (right S p)
def quadBox (S : Row) (p : ℕ) := edges (left S p) ∪ edges (right S p)

lemma tri_mem {a b : ℕ} : (a,b) ∈ tri S ↔ a ∈ S ∧ b ∈ S ∧ a < b ∧ 2*b-a ∈ S := by
  simp only [tri,mem_filter,mem_edges,and_assoc]
lemma quad_mem {a b : ℕ} : (a,b) ∈ quad S ↔ a ∈ S ∧ b ∈ S ∧ a < b ∧ 2*b-a ∈ S ∧ 3*b-2*a ∈ S := by
  simp only [quad,mem_filter,tri_mem,and_assoc]

lemma tri_maps (p : ℕ) (S : Row) : (tri S).image (triCode p) ⊆ triBox S p := by
  intro t ht
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb,hab,hc⟩ := tri_mem.mp hm
  by_cases h : b ≤ p
  · rw [triCode,ite_eq_left (show (a,b).2 ≤ p from h)]
    exact mem_union.mpr (.inl (mem_edges.mpr ⟨mem_filter.mpr ⟨ha,hab.le.trans h⟩,
      mem_filter.mpr ⟨hb,h⟩,hab⟩))
  · rw [triCode,ite_eq_right (show ¬ (a,b).2 ≤ p from h)]
    exact mem_union.mpr (.inr (mem_edges.mpr ⟨mem_filter.mpr ⟨hb,by omega⟩,
      mem_filter.mpr ⟨hc,by omega⟩,by omega⟩))

lemma quad_maps (p : ℕ) (S : Row) : (quad S).image (quadCode p) ⊆ quadBox S p := by
  intro t ht
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb,hab,hc,hd⟩ := quad_mem.mp hm
  by_cases h : b < p
  · rw [quadCode,ite_eq_left (show (a,b).2 < p from h)]
    exact mem_union.mpr (.inl (mem_edges.mpr ⟨mem_filter.mpr ⟨ha,hab.trans h⟩,
      mem_filter.mpr ⟨hb,h⟩,hab⟩))
  · rw [quadCode,ite_eq_right (show ¬ (a,b).2 < p from h)]
    exact mem_union.mpr (.inr (mem_edges.mpr ⟨mem_filter.mpr ⟨hc,by omega⟩,
      mem_filter.mpr ⟨hd,by omega⟩,by omega⟩))

lemma tri_size (p : ℕ) (S : Row) : #((tri S).image (triCode p)) = #(tri S) := by
  apply card_image_iff.mpr
  rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
  have h1 := (tri_mem.mp hx).2.2.1
  have h2 := (tri_mem.mp hy).2.2.1
  simp only [triCode] at he
  simp only [Prod.mk.injEq]
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

lemma quad_size (p : ℕ) (S : Row) : #((quad S).image (quadCode p)) = #(quad S) := by
  apply card_image_iff.mpr
  rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
  have h1 := (quad_mem.mp hx).2.2.1
  have h2 := (quad_mem.mp hy).2.2.1
  simp only [quadCode] at he
  simp only [Prod.mk.injEq]
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

end Erdos272.Diagram
