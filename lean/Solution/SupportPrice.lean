import Solution.Supports

namespace Erdos272.Cross.RailSet
open Finset Intervals Lanes
open scoped Classical
variable {F H : Family} {h n x g t d z : ℕ} {S T : Row}
variable (a : RailSet n h x g d t F H)
include a

lemma same : SameStep H d := by
  intro S hs T ht _
  have hb := a.bands S hs
  have hc := a.bands T ht
  refine ⟨⟨x,mem_inter.mpr ⟨a.low hs,a.low ht⟩⟩,
    fun _ hi _ hj ↦ hb.2.1 _ (mem_inter.mp hi).1 _ (mem_inter.mp hj).1,?_⟩
  intro i hi j hj k hu hv he
  obtain ⟨hi,hi'⟩ := mem_inter.mp hi
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  exact mem_inter.mpr ⟨hb.2.2 i hi j hj k hu hv he,hc.2.2 i hi' j hj' k hu hv he⟩

lemma strips : #H + #(spine H x g (leaves n h F)) ≤
    #(H.biUnion id) + 1 + #(shells (Omits F h) d) := by
  let A := H.image (pack n d)
  let U := pack n d (H.biUnion id)
  let K := spine H x g (leaves n h F)
  let P := pack n d K
  have hd := a.positive
  have hg : Meets H := meets_sub a.c.meet (fun _ hs ↦ omit_sub _ _ (a.avoids hs))
  have hu : ∀ S ∈ H, S ⊆ Icc 1 n := fun _ hS ↦ a.on_board hS
  have ha : Meets A := by
    intro S hS T hT
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hT
    rw [packed_inter hd (hu _ hR) (hu _ hW)]
    exact (hg R hR W hW).image _
  have hb : IntervalMeets A := by
    intro S hS T hT hne
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hT
    rw [packed_inter hd (hu _ hR) (hu _ hW)]
    exact pack_ordinary n hd (a.same hR hW (fun he ↦ hne (he ▸ rfl)))
  have hc : ∀ S ∈ A, S ⊆ U := by
    intro S hS
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
    exact image_mono (code n d) (subset_biUnion_of_mem id hR)
  have hp : ∀ S ∈ A, P ⊆ S := by
    intro S hS
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
    exact image_mono (code n d) (a.core hR)
  have hrank := omitter_rank ha hb hc hp (image_mono (code n d) a.contained)
  have he : #(drop A) ≤ #(shells H d) := (card_le_card (drop_sub hd hu hg)).trans card_image_le
  have ht : shells H d ⊆ shells (Omits F h) d := by
    intro S hs
    obtain ⟨hs,hb,T,ht,hc,h1,h2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨a.avoids hs,hb,T,a.avoids ht,hc,h1,h2⟩
  have h1 : #A = #H := card_image_iff.mpr (fun _ hx _ hy ↦ pack_inj hd (hu _ hx) (hu _ hy))
  have h2 : #U ≤ #(H.biUnion id) := card_image_le
  have h3 : #P = #K := card_image_iff.mpr (fun _ hx _ hy ↦ code_inj hd
    (outside_sub n _ (a.union_out (a.contained hx))) (outside_sub n _ (a.union_out (a.contained hy))))
  rw [h1,h3] at hrank
  exact hrank.trans (Nat.add_le_add (Nat.add_le_add_right h2 _) (he.trans (card_le_card ht)))

def fringe (H : Family) (x g : ℕ) (L : Row) := H.biUnion id \ spine H x g L

lemma shorter : #(fringe H x g (leaves n h F))+t+1 ≤ (n-1)/d := by
  have := a.leftroom
  have := a.union_size
  have := card_le_card a.contained
  rw [fringe,card_sdiff_of_subset a.contained]
  omega

lemma rooted :
    #H + #(longRows F h) ≤ (n-1).choose 2 + 1 + #(fringe H x g (leaves n h F)) := by
  obtain ⟨S,hs⟩ := a.exists_row
  have hb := a.bands S hs
  have he := pay_shells a.c.board a.c.legal a.c.meet (a.avoids hs) hb
    (a.aligned.trans (hb.2.1 _ (a.low hs) _ (first_mem hb.1)))
  have := a.strips
  rw [fringe,card_sdiff_of_subset a.contained]
  omega

lemma pressure :
    (n-1) + (n-1)/4 < #(crooked (Omits F h)) + #(leaves n h F) +
      #(fringe H x g (leaves n h F)) + #(goodRows F h \ H) := by
  have he := a.rooted
  rw [card_sdiff_of_subset a.sub]
  have h1 := card_le_card a.sub
  have h2 := root_partition a.c.legal a.c.meet
    (show (Omits F h).Nonempty from card_pos.mp ((by decide : 0 < 2).trans_le a.c.multi))
  have h3 : #(goodRows F h) + #(crooked (Omits F h)) = #(Omits F h) :=
    card_filter_add_card_filter_not (s:=Omits F h) Good
  have h4 := a.c.strict
  have hp := a.c.npos
  rw [positive_rounding n hp] at h4
  have h5 := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at h5
  omega

end Erdos272.Cross.RailSet
