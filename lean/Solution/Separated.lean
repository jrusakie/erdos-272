import Solution.TwoGaps

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F : Family} {n h c v : ℕ} {S T K : Row}

def Separated (T : Row) : Prop := ∀ x ∈ T, x+1 ∉ T

lemma separable (hg : Good T) (hn : ¬ Ordinary T) : Separated T :=
  fun _ hx hy ↦ hn (ordinary_of_adjacent hg hx hy)

lemma avoid_count (hs : Separated T) (c v : ℕ) :
    2*#T ≤ #(Icc c v)+1+2*#(T \ Icc c v) := by
  let K := T ∩ Icc c v
  let K' := K.image (·+1)
  have he : K ∪ K' ⊆ Icc c (v+1) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have := mem_Icc.mp (mem_inter.mp hx).2
      exact mem_Icc.mpr (by omega)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have := mem_Icc.mp (mem_inter.mp hy).2
      exact mem_Icc.mpr (by omega)
  have hd : Disjoint K K' := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact hs y (mem_inter.mp hy).1 (mem_inter.mp hx).1
  have hh : #K' = #K := card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)
  have h1 := card_le_card he
  rw [card_union_of_disjoint hd,hh,Nat.card_Icc] at h1
  have h2 : #(T \ Icc c v) + #K = #T := card_sdiff_add_card_inter _ _
  rw [Nat.card_Icc]
  omega

/-- In addition to pairs outside an omitting row T, count pairs missing
    the common interval of the ordinary omitters. A separated T improves
    the square from width b-s to b+1-2s. -/
theorem separated_gap (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (ho : Oriented F h) (ht : T ∈ Omits F h) (hs : Separated T) :
    (n-1-#T).choose 2 ≤ #(unused n h F) + (n-h+1-2*#T)^2/4 := by
  rcases ho with hR|h0
  · obtain ⟨c,v,hw⟩ := wing_exists hf hm hR
    have hu := combined_size hf hm hh hw ht
    have hl := hw.left
    have hv := hw.right
    have hc := hw.mid
    have hn := mem_Icc.mp hh
    have hk : Icc c v ⊆ outside n h := by
      intro x hx
      have := mem_Icc.mp hx
      exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
    have h1 := avoid_count hs c v
    have h2 := card_le_card (sdiff_subset_sdiff (omit_outside hf ht) (Subset.refl (Icc c v)))
    rw [card_sdiff_of_subset hk,outside_card hh] at h2
    have h3 := Nat.card_Icc c v
    have h4 := shrink_product (i:=c-h-1) (j:=n-v) (r:=n-h+1-2*#T) (by omega) h2 (by omega)
    omega
  · have := shortest_gap hf hm hh ht
    rw [no_reserve h0,card_empty] at this
    omega

end Erdos272.Scale
