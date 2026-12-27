import Solution.RefinedGrid
import Solution.Primitive

namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims
open scoped Classical

variable {F H K : Family} {h n d : ℕ} {S T : Row}

lemma window_card (hf : IsArithInterSet n F)
    (hd : 0 < d) (hu : grid h d 2 2 ∈ F) : #(grid h d 2 2) = 5 := by
  rw [window_eq]
  exact Diagram.all_size hd (window_lim hf hu).1.le

lemma exterior_window (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n H)
    (hc : Centered H h) (hl : ∀ S ∈ H, 3 ≤ #S) :
    #H ≤ #(visible H h) + #(windows n h H) := by
  let V := outside n h
  let A := spokes V h
  let G := H ∪ A
  have hg : IsArithInterSet n G := legal_plus hh hf hc
  have he : Centered G h := by
    intro S hs
    rcases mem_union.mp hs with hs|hs
    · exact hc _ hs
    · exact (spoke_mem hs).1
  have hn : ({h} : Row) ∉ G := by
    intro hs
    rcases mem_union.mp hs with hs|hs
    · have h' := hl _ hs
      simp at h'
    obtain ⟨x,hx,he⟩ := mem_image.mp hs
    have hxh := (mem_erase.mp hx).1
    have hm : x ∈ ({h} : Row) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    exact hxh (mem_singleton.mp hm)
  have hd : Disjoint H A := disjoint_left.mpr fun S hS hT ↦
    (show ¬ 3 ≤ 2 by decide) ((hl _ hS).trans (spoke_mem hT).2)
  have hw : windows n h G ⊆ windows n h H := by
    intro d hd
    obtain ⟨hd,hS⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨hd,(mem_union.mp hS).resolve_right ?_⟩
    intro hT
    have := (spoke_mem hT).2
    have := window_card hg (mem_Icc.mp hd).1 hS
    omega
  have hsub : shadow G ⊆ visible H h ∪ V.image (arc h) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨S,hS,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp'
    have hu := board_sub hg _ hS
    by_cases h0 : x=h
    · subst x
      exact mem_union_right _ (mem_image.mpr ⟨y,mem_erase.mpr
        ⟨hxy.ne',hu hy⟩,arc_eq hxy.le⟩)
    by_cases h1 : y=h
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_erase.mpr
        ⟨hxy.ne,hu hx⟩,(arc_comm _ _).trans (arc_eq hxy.le)⟩)
    have h2 : S ∈ H := by
      refine (mem_union.mp hS).resolve_right ?_
      intro hT
      obtain ⟨z,_,heq⟩ := mem_image.mp hT
      change ({h,z} : Row) = S at heq
      rw [← heq] at hx hy
      exact hxy.ne ((mem_singleton.mp ((mem_insert.mp hx).resolve_left h0)).trans
        (mem_singleton.mp ((mem_insert.mp hy).resolve_left h1)).symm)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,h2,hp'⟩,h0,h1⟩)
  have h1 := window_shadow hg he hn
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : #(V.image (arc h)) ≤ #V := card_image_le
  have h4 : #V = n-1 := outside_card hh
  have h5 : #A = n-1 := spokes_card hh
  have h6 := card_le_card hw
  rw [show #G = #H + #A from card_union_of_disjoint hd] at h1
  omega

lemma vacancy_size (hf : IsArithInterSet n F) (hd : 0 < d) (hu : grid h d 2 2 ∈ F) :
    #(vacancy F h d) = 3 := by
  have hh := (window_lim hf hu).1
  rcases vacancy_kind F h d hu with h1|h1|⟨_,h1⟩|⟨_,_,h1⟩ <;> rw [h1] <;>
    simp (disch := simp only [mem_insert,mem_singleton]; omega) only
      [left_eq,right_eq,middle_eq,card_insert_of_notMem,card_singleton]

lemma meet_triple (hg : Good S) (hl : #S ≤ 3) (hn : (S ∩ T).Nonempty) : Good (S ∩ T) := by
  by_cases hu : # (S ∩ T) ≤ 2
  · exact good_small hn hu
  rw [eq_of_subset_of_card_le inter_subset_left (by omega : #S ≤ #(S ∩ T))]
  exact hg

end Erdos272.Forks

