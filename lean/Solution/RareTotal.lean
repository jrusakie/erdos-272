import Solution.RareShape

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {H : Family} {n h x y d : ℕ} {S : Row} {D : Finset Pair}

def tips (n h r : ℕ) :=
  ((segment ((h-1)/r)).image fun d ↦ arc (h-d) (h-r*d)) ∪
  ((segment ((n-h)/r)).image fun d ↦ arc (h+d) (h+r*d))

def limited (n h : ℕ) :=
  let v := min (h-1) (n-h)/2
  (((segment v).image fun d ↦ arc (h-d) (h+2*d)) ∪
    ((segment v).image fun d ↦ arc (h+d) (h-2*d))) ∪ (tips n h 4 ∪ tips n h 6)

def exceptionCount (a b : ℕ) :=
  2*(min a b/2) + (a/4+b/4 + (a/6+b/6))

lemma two_images (f g : ℕ → Pair) (a b : ℕ) :
    #((segment a).image f ∪ (segment b).image g) ≤ a+b := by
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (segment_card _).le) (card_image_le.trans (segment_card _).le)

lemma limited_size (n h : ℕ) : #(limited n h) ≤ exceptionCount (h-1) (n-h) := by
  unfold limited exceptionCount tips
  rw [two_mul]
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (two_images _ _ _ _)
    ((card_union_le _ _).trans (Nat.add_le_add (two_images _ _ _ _) (two_images _ _ _ _)))

lemma limited_member (hb : S ⊆ Icc 1 n) (a : Lone h x y d S) : arc x y ∈ limited n h := by
  have hp := a.pos
  have hx := a.value
  have hy := mem_Icc.mp (hb a.hy)
  unfold Nat.dist at hx
  obtain he|he := a.shape hb
  · obtain ⟨he,h,h1,h2⟩ := he
    unfold Nat.dist at he
    apply mem_union_left
    rcases h with hl|hr
    · exact mem_union_left _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hp,by omega⟩,
        congrArg₂ arc (by omega) (by omega)⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hp,by omega⟩,
        congrArg₂ arc (by omega) (by omega)⟩)
  · obtain ⟨he,h⟩ := he
    unfold Nat.dist at he
    apply mem_union_right
    rcases he with he|he
    · apply mem_union_left
      rcases h with hl|hr
      · exact mem_union_left _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hp,by omega⟩,
          congrArg₂ arc (by omega) (by omega)⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hp,by omega⟩,
          congrArg₂ arc (by omega) (by omega)⟩)
    · apply mem_union_right
      rcases h with hl|hr
      · exact mem_union_left _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hp,by omega⟩,
          congrArg₂ arc (by omega) (by omega)⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hp,by omega⟩,
          congrArg₂ arc (by omega) (by omega)⟩)

theorem sole_limited (hc : protectedCut H D h) (hs : S ∈ H) (hb : S ⊆ Icc 1 n)
    (hh : h ∈ S) (hg : ¬ Good S) (hl : 4 ≤ #S) (hn : #(faults S h D) ≤ 1) :
    ∃ p ∈ faults S h D, p ∈ limited n h := by
  obtain ⟨x,y,d,he,ha⟩ := lone_of_small hc hs hb hh hg hl hn
  exact ⟨_,he,limited_member hb ha⟩

end Erdos272.Scale
