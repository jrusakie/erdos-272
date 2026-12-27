import Solution.Vacant
namespace Erdos272.Vacant
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Scale
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q D : ℕ} {S T P Q U : Row}

lemma image_ends (ho : ∀ S ∈ I, Ordinary S) : #(I.image ends) = #I :=
  card_image_of_injOn fun S hs T ht he ↦ equal_of_ends (ho S hs) (ho T ht) he

lemma rectangle_card (ho : ∀ S ∈ I, Ordinary S) (c : ℕ) :
    #I ≤ (#(left I c)+1)*(#(right I c)+1) := by
  have hh : I.image ends ⊆ insert c (left I c) ×ˢ insert c (right I c) := by
    intro p hp
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    have mem (f : Row → ℕ) : f S ∈ insert c ((I.image f).erase c) := by
      by_cases he : f S = c
      · exact mem_insert.mpr (.inl he)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,mem_image_of_mem f hs⟩))
    exact mem_product.mpr ⟨mem first,mem last⟩
  rw [← image_ends ho]
  apply (card_le_card hh).trans
  rw [card_product]
  exact Nat.mul_le_mul (card_insert_le _ _) (card_insert_le _ _)

lemma ordinary_shadow (hc : Centered I c) (ho : ∀ S ∈ I, Ordinary S)
    (hl : ∀ S ∈ I, 2 ≤ #S) :
    (#(left I c)).choose 2 + (#(right I c)).choose 2 + #I ≤ #(shadow I) := by
  have hd : Disjoint (edges (left I c)) (edges (right I c)) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ h1 h2
    exact (on_left hc (mem_edges.mp h1).1).1.not_ge (on_right hc (mem_edges.mp h2).1).1.le
  have he : Disjoint (edges (left I c) ∪ edges (right I c)) (I.image ends) := by
    refine disjoint_left.mpr ?_
    intro p hp ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    have hh := site_bounds (hc _ hs)
    rcases mem_union.mp hp with h|h
    · exact (on_left hc (mem_edges.mp h).2.1).1.not_ge hh.2
    · exact (on_right hc (mem_edges.mp h).1).1.not_ge hh.1
  have hs : I.image ends ⊆ shadow I := by
    intro p hp
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    have hh := site_bounds (hc _ hs)
    have hm : S.Nonempty := ⟨_,hc _ hs⟩
    have hu := hl _ hs
    have hu' := congrArg card (regular (ho S hs))
    rw [Nat.card_Icc] at hu'
    exact mem_biUnion.mpr ⟨S,hs,mem_edges.mpr ⟨first_mem hm,last_mem hm,by omega⟩⟩
  rw [← edges_exact,← edges_exact,← image_ends ho,← card_union_of_disjoint hd,
    ← card_union_of_disjoint he]
  exact card_le_card (union_subset (union_subset (left_pairs hc ho) (right_pairs hc ho)) hs)

lemma budget_arith (hh : a+b+1 ≤ n) (hr : k ≤ (a+1)*(b+1))
    (hs : a.choose 2+b.choose 2+k ≤ l) : 4*k ≤ 2*l+3*n := by
  linarith only [hh,hr,hs,twice_pairs a,twice_pairs b,Scale.product_sq a b]

lemma uncovered (hf : IsArithInterSet n I) (hm : Meets I) (ho : ∀ S ∈ I, Ordinary S)
    (hl : ∀ S ∈ I, 2 ≤ #S) :
    2*#(emptySpans n I) + 4*#I ≤ n^2+2*n := by
  have hs : 4*#I ≤ 2*#(shadow I) + 3*n := by
    rcases I.eq_empty_or_nonempty with h|hi
    · simp [h]
    obtain ⟨c,hc⟩ := common hm ho hi
    exact budget_arith (sides hf hc hi) (rectangle_card ho c) (ordinary_shadow hc ho hl)
  have he : shadow I ⊆ edges (Icc 1 n) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp
    exact mem_edges.mpr ⟨board_sub hf _ hS hx,board_sub hf _ hS hy,hxy⟩
  have hu := card_sdiff_add_card_eq_card he
  rw [edges_exact,Nat.card_Icc,Nat.add_sub_cancel] at hu
  unfold emptySpans
  linarith only [hu,hs,twice_pairs n]

end Erdos272.Vacant

