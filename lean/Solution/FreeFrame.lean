import Solution.FreePitch

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d c e : ℕ} {S T : Row} {D : Finset Pair}

def separated (n h e : ℕ) := (outside n h).filter fun x ↦ x % e ≠ h % e

lemma lift_spokes (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hs : H ⊆ longRows F h) (hg : ∀ S ∈ H, Good S) (ho : Across H h e)
    (hb : ∀ p ∈ D, blocked h e p) :
    #H ≤ #(budget H h D) + (n-1)/4 := by
  let V := separated n h e
  let A := spokes V h
  let G := H ∪ A
  have ha : ∀ S ∈ A, h ∈ S ∧ Good S ∧ S ⊆ Icc 1 n ∧ ∃ x ∈ S, x % e ≠ h % e := by
    intro S hS
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    refine ⟨mem_insert_self _ _,good_small ⟨_,mem_insert_self _ _⟩ (spoke_mem
      (show ({h,x} : Row) ∈ A from mem_image_of_mem _ hx)).2,?_,x,by simp,he⟩
    exact insert_subset hh (singleton_subset_iff.mpr (outside_sub _ _ hx'))
  have hc : Centered G h := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · exact long_center _ _ _ (hs h1)
    · exact (ha _ h1).1
  have hu : ∀ S ∈ G, S ⊆ Icc 1 n := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · exact board_sub hf _ (long_sub _ _ (hs h1))
    · exact (ha _ h1).2.2.1
  have hi : ∀ S ∈ G, Good S := by
    intro S hS
    exact (mem_union.mp hS).elim (hg _) (fun h1 ↦ (ha _ h1).2.1)
  have he : Across G h e := by
    intro S hS
    exact (mem_union.mp hS).elim (ho _) (fun h1 ↦ (ha _ h1).2.2.2)
  have hd : Disjoint H A := disjoint_left.mpr fun S hS hT ↦
    (show ¬ 3 ≤ 2 by decide) ((long_size _ _ _ (hs hS)).trans (spoke_mem hT).2)
  have hcard : #A = #V := by
    apply card_image_iff.mpr
    intro x hx y _ heq
    have hn := (mem_erase.mp (mem_filter.mp hx).1).1
    change ({h,x} : Row) = {h,y} at heq
    have hm : x ∈ ({h,y} : Row) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left hn))
  have hsub : unblocked G h e ⊆ budget H h D ∪ V.image (arc h) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hw,hf'⟩ := mem_filter.mp hp
    obtain ⟨S,hS,hp'⟩ := mem_biUnion.mp hw
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp'
    by_cases h0 : x=h
    · subst x
      exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr
        ⟨mem_erase.mpr ⟨hxy.ne',hu _ hS hy⟩,fun ht ↦ hf' ⟨rfl,ht⟩⟩,arc_eq hxy.le⟩)
    by_cases h1 : y=h
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr
        ⟨mem_erase.mpr ⟨hxy.ne,hu _ hS hx⟩,fun ht ↦ hf' ⟨ht,rfl⟩⟩,
        (arc_comm _ _).trans (arc_eq hxy.le)⟩)
    have h2 : S ∈ H := by
      refine (mem_union.mp hS).resolve_right ?_
      intro hT
      obtain ⟨z,_,heq⟩ := mem_image.mp hT
      change ({h,z} : Row) = S at heq
      rw [← heq] at hx hy
      exact hxy.ne ((mem_singleton.mp ((mem_insert.mp hx).resolve_left h0)).trans
        (mem_singleton.mp ((mem_insert.mp hy).resolve_left h1)).symm)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,h2,hp'⟩,h0,h1,fun t ↦ hf' (hb _ t)⟩)
  have h1 := unblocked_cost hu hi hc he
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : #(V.image (arc h)) ≤ #V := card_image_le
  rw [show #G = #H + #A from card_union_of_disjoint hd] at h1
  omega

theorem displaced_cost (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (ho : Across (longRows F h) h e) (hb : ∀ p ∈ D, blocked h e p) :
    #(longRows F h) ≤ #(budget (longRows F h) h D) + (n-1)/4 := by
  have hu : ∀ S ∈ longRows F h, ¬ Good S → (faults S h D).Nonempty := by
    intro S hs hn
    obtain ⟨p,hp,hp'⟩ := off_fault (D:=∅) (.inl rfl) hs (board_sub hf _ (long_sub _ _ hs))
      (long_center _ _ _ hs) hn (ho _ hs)
    obtain ⟨he,⟨hx,hy,_⟩,hw⟩ := mem_filter.mp hp
    exact ⟨p,mem_filter.mpr ⟨he,⟨hx,hy,fun ht ↦ hp' (hb _ ht)⟩,hw⟩⟩
  have ha := lift_spokes hh hf (frame_sub _ _ D)
    (fun _ hs ↦ frame_all hf hu hs) (fun _ hs ↦ ho _ (frame_sub _ _ _ hs)) hb
  have := peel_cut (longRows F h) h D
  omega

end Erdos272.Lanes
