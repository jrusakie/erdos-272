import Solution.ParityStrip

namespace Erdos272.Cross
open Finset Intervals Lanes
open scoped Classical
variable {F H : Family} {h n x g t d z : ℕ} {S T : Row}

def spine (H : Family) (x g : ℕ) (L : Row) := L ∪ (H.biUnion id ∩ Icc x (x+g))

structure RailSet (n h x g d t : ℕ) (F H : Family) : Prop where
  c : Dual n h x (x+g) F
  consecutive : ∀ z, x < z → z < x+g → z ∉ leaves n h F
  positive : 0 < d
  span : g=d*t
  aligned : h%d=x%d
  sub : H ⊆ goodRows F h
  bands : ∀ S ∈ H, Band d S
  exists_row : H.Nonempty

namespace RailSet
variable (a : RailSet n h x g d t F H)
include a

lemma gap : 0 < g := by have := a.c.order;omega

lemma start : 0 < t := Nat.pos_of_mul_pos_left (a.span ▸ a.gap : 0 < d*t)

lemma avoids (hs : S ∈ H) : S ∈ Omits F h := (mem_filter.mp (a.sub hs)).1

lemma on_board (hs : S ∈ H) : S ⊆ Icc 1 n := board_sub a.c.legal _ (omit_sub _ _ (a.avoids hs))

lemma low (hs : S ∈ H) : x ∈ S := all_leaves a.c.meet (a.avoids hs) a.c.left

lemma high (hs : S ∈ H) : x+g ∈ S := all_leaves a.c.meet (a.avoids hs) a.c.right

lemma grid (hs : S ∈ H) : Wu.Layer x g S t :=
  Wu.band_layer a.positive a.span (a.bands _ hs) (a.low hs) (a.high hs)

lemma core (hs : S ∈ H) : spine H x g (leaves n h F) ⊆ S := by
  intro i hi
  rcases mem_union.mp hi with hl|hr
  · exact all_leaves a.c.meet (a.avoids hs) hl
  obtain ⟨hu,hh⟩ := mem_inter.mp hr
  obtain ⟨T,ht,hi⟩ := mem_biUnion.mp hu
  obtain ⟨hl,hr⟩ := mem_Icc.mp hh
  exact (a.bands _ hs).2.2 _ (a.low hs) _ (a.high hs) i hl hr ((a.bands _ ht).2.1 _ hi _ (a.low ht))

lemma contained : spine H x g (leaves n h F) ⊆ H.biUnion id := by
  obtain ⟨S,hs⟩ := a.exists_row
  exact (a.core hs).trans (subset_biUnion_of_mem id hs)

lemma leftroom : t+1 ≤ #(spine H x g (leaves n h F)) := by
  obtain ⟨S,hs⟩ := a.exists_row
  rw [← card_range (t+1)]
  refine card_le_card_of_injOn (fun i ↦ x+d*i) ?_ ?_
  · intro i hi
    have hu := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have ht := Nat.mul_le_mul_left d hu
    have he := (a.grid hs).2 i hu
    rw [a.span,Nat.mul_div_cancel _ a.start] at he
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨S,hs,he⟩,
      mem_Icc.mpr ⟨Nat.le_add_right _ _,Nat.add_le_add_left (ht.trans_eq a.span.symm) _⟩⟩)
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left a.positive (Nat.add_left_cancel hij)

lemma union_out : H.biUnion id ⊆ outside n h := by
  intro z hz
  obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
  exact omit_outside a.c.legal (a.avoids hs) hz

lemma union_size : #(H.biUnion id) ≤ (n-1)/d := by
  have hh : insert h (H.biUnion id) ⊆ Icc 1 n := insert_subset a.c.board (a.union_out.trans (outside_sub _ _))
  have hz : h ∉ H.biUnion id := fun ht ↦ notMem_erase h _ (a.union_out ht)
  let A := insert h (H.biUnion id)
  have he : ∀ i ∈ A, (i-1)%d=(h-1)%d := by
    intro i hi
    have h1 := (mem_Icc.mp (hh hi)).1
    have h2 := (mem_Icc.mp a.c.board).1
    have he : i%d=h%d := by
      rcases mem_insert.mp hi with rfl|hi
      · rfl
      obtain ⟨S,hs,hi⟩ := mem_biUnion.mp hi
      exact ((a.bands _ hs).2.1 _ hi _ (a.low hs)).trans a.aligned.symm
    exact (show Nat.ModEq d (i-1) (h-1) by
      rcases le_total i h with hl|hl
      · rw [Nat.modEq_iff_dvd' (show i-1 ≤ h-1 by omega),show h-1-(i-1)=h-i by omega]
        exact (Nat.modEq_iff_dvd' hl).mp he
      symm
      rw [Nat.modEq_iff_dvd' (show h-1 ≤ i-1 by omega),show i-1-(h-1)=i-h by omega]
      exact (Nat.modEq_iff_dvd' hl).mp he.symm)
  have hu : #A ≤ #(range ((n-1)/d+1)) := by
    refine card_le_card_of_injOn (fun i ↦ (i-1)/d) ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right
        (Nat.sub_le_sub_right (mem_Icc.mp (hh hi)).2 1)))
    · intro i hi j hj hij
      have ha := Nat.mod_add_div (i-1) d
      rw [he i hi,← he j hj,show (i-1)/d=(j-1)/d from hij,Nat.mod_add_div] at ha
      have := (mem_Icc.mp (hh hi)).1
      have := (mem_Icc.mp (hh hj)).1
      omega
  unfold A at hu
  rw [card_insert_of_notMem hz,card_range] at hu
  omega

end RailSet
end Erdos272.Cross
