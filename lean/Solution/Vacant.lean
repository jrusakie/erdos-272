import Solution.TollWitness
namespace Erdos272.Vacant
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Scale
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q D : ℕ} {S T P Q U : Row}

def emptySpans (n : ℕ) (I : Family) := edges (Icc 1 n) \ shadow I

lemma regular_on (hs : Ordinary S) (hx : x ∈ S) (hy : y ∈ S) (ha : x ≤ z) (hb : z ≤ y) :
    z ∈ S := by
  have he := (site_bounds hx).1.trans ha
  have hu := hb.trans (site_bounds hy).2
  exact (regular hs).ge (mem_Icc.mpr ⟨he,hu⟩)

lemma common (hm : Meets I) (ho : ∀ S ∈ I, Ordinary S) (hi : I.Nonempty) :
    ∃ c, Centered I c := by
  obtain ⟨T,ht,hmax⟩ := exists_max_image I first hi
  refine ⟨first T,fun S hs ↦ ?_⟩
  obtain ⟨x,hx⟩ := hm S hs T ht
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  exact regular_on (ho S hs) (first_mem ⟨_,hx⟩) hx (hmax _ hs) (site_bounds hx').1

def left (I : Family) (c : ℕ) := (I.image first).erase c
def right (I : Family) (c : ℕ) := (I.image last).erase c

lemma on_left (hc : Centered I c) (hx : x ∈ left I c) :
    x < c ∧ ∃ S ∈ I, first S = x := by
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  exact ⟨lt_of_le_of_ne (site_bounds (hc _ hs)).1 hne,_,hs,rfl⟩

lemma on_right (hc : Centered I c) (hx : x ∈ right I c) :
    c < x ∧ ∃ S ∈ I, last S = x := by
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  exact ⟨lt_of_le_of_ne (site_bounds (hc _ hs)).2 hne.symm,_,hs,rfl⟩

lemma sides (hf : IsArithInterSet n I) (hc : Centered I c) (hi : I.Nonempty) :
    #(left I c)+#(right I c)+1 ≤ n := by
  have hd : Disjoint (left I c) (right I c) := disjoint_left.mpr fun _ hl hr ↦
    (on_left hc hl).1.not_ge (on_right hc hr).1.le
  have he : left I c ∪ right I c ⊆ outside n c := by
    intro x hx
    rcases mem_union.mp hx with hl|hr
    · obtain ⟨h,S,hs,rfl⟩ := on_left hc hl
      exact mem_erase.mpr ⟨h.ne,board_sub hf _ hs (first_mem ⟨_,hc _ hs⟩)⟩
    obtain ⟨h,S,hs,rfl⟩ := on_right hc hr
    exact mem_erase.mpr ⟨h.ne.symm,board_sub hf _ hs (last_mem ⟨_,hc _ hs⟩)⟩
  obtain ⟨S,hs⟩ := hi
  have h := board_sub hf _ hs (hc _ hs)
  have := mem_Icc.mp h
  have hh := card_le_card he
  rw [card_union_of_disjoint hd,outside_card h] at hh
  omega

lemma left_pairs (hc : Centered I c) (ho : ∀ S ∈ I, Ordinary S) :
    edges (left I c) ⊆ shadow I := by
  rintro ⟨x,y⟩ he
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  obtain ⟨_,S,hs,rfl⟩ := on_left hc hx
  have hm := first_mem (show S.Nonempty from ⟨_,hc _ hs⟩)
  have hy' := regular_on (ho S hs) hm (hc S hs) hxy.le (on_left hc hy).1.le
  exact mem_biUnion.mpr ⟨S,hs,mem_edges.mpr ⟨hm,hy',hxy⟩⟩

lemma right_pairs (hc : Centered I c) (ho : ∀ S ∈ I, Ordinary S) :
    edges (right I c) ⊆ shadow I := by
  rintro ⟨x,y⟩ he
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  obtain ⟨_,S,hs,rfl⟩ := on_right hc hy
  have hm := last_mem (show S.Nonempty from ⟨_,hc _ hs⟩)
  have hx' := regular_on (ho S hs) (hc S hs) hm (on_right hc hx).1.le hxy.le
  exact mem_biUnion.mpr ⟨S,hs,mem_edges.mpr ⟨hx',hm,hxy⟩⟩

end Erdos272.Vacant

