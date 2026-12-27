import Solution.Band

namespace Erdos272.Lanes
open Finset Intervals
open scoped Classical

noncomputable def shells (F : Family) (d : ℕ) :=
  F.filter fun S ↦ Band d S ∧ ∃ T ∈ F, Band d T ∧ first S < first T ∧ last T < last S

variable {n h x y z d : ℕ} {S T : Row} {F : Family}

lemma compare (hm : Meets F) (hs : S ∈ F) (ht : T ∈ F)
    (hb : Band d S) (hc : Band d T) (hx : x ∈ S) (hy : y ∈ T) : x%d=y%d := by
  obtain ⟨z,hz⟩ := hm S hs T ht
  exact (hb.2.1 _ hx _ (mem_inter.mp hz).1).trans (hc.2.1 _ (mem_inter.mp hz).2 _ hy)

lemma into (hm : Meets F) (hs : S ∈ F) (ht : T ∈ F)
    (hb : Band d S) (hc : Band d T) (hl : first S ≤ first T) (hr : last T ≤ last S) :
    T ⊆ S := by
  intro x hx
  exact hb.2.2 _ (first_mem hb.1) _ (last_mem hb.1) _
    (hl.trans (site_bounds hx).1) ((site_bounds hx).2.trans hr)
    (compare hm ht hs hc hb hx (first_mem hb.1))

lemma drop_sub (hd : 0 < d) (hu : ∀ S ∈ F, S ⊆ Icc 1 n) (hm : Meets F) :
    drop (F.image (pack n d)) ⊆ (shells F d).image (pack n d) := by
  intro A hA
  obtain ⟨h1,B,h2,h3,h4,h5,h6⟩ := mem_filter.mp hA
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h1
  obtain ⟨T,ht,rfl⟩ := mem_image.mp h2
  have hb := band_pack hd (hu _ hs) h3
  have hc := band_pack hd (hu _ ht) h4
  obtain ⟨h7,h8⟩ := pack_ends hd hb n
  obtain ⟨h9,h10⟩ := pack_ends hd hc n
  rw [h7,h9] at h5
  rw [h8,h10] at h6
  refine mem_image_of_mem _ (mem_filter.mpr ⟨hs,hb,T,ht,hc,?_,?_⟩)
  · exact lt_of_not_ge (fun h ↦ h5.not_ge ((ordered hd
      (compare hm ht hs hc hb (first_mem hc.1) (first_mem hb.1))).mpr h))
  · exact lt_of_not_ge (fun h ↦ h6.not_ge ((ordered hd
      (compare hm hs ht hb hc (last_mem hb.1) (last_mem hc.1))).mpr h))

theorem band_rank (hh : h ∈ Icc 1 n) (hd : 0 < d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hi : SameStep (Omits F h) d) :
    #(Omits F h) + #(leaves n h F) ≤ n + #(shells (Omits F h) d) := by
  let G := Omits F h
  let A := G.image (pack n d)
  let U := pack n d (outside n h)
  let P := pack n d (leaves n h F)
  have hg : Meets G := meets_sub hm (omit_sub F h)
  have hu : ∀ S ∈ G, S ⊆ Icc 1 n := fun _ hS ↦ (omit_outside hf hS).trans (outside_sub _ _)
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
    exact pack_ordinary n hd (hi hR hW (fun he ↦ hne (he ▸ rfl)))
  have hc : ∀ S ∈ A, S ⊆ U := by
    intro S hS
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
    exact image_mono (code n d) (omit_outside hf hR)
  have hp : ∀ S ∈ A, P ⊆ S := by
    intro S hS
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hS
    exact image_mono (code n d) (all_leaves (n:=n) hm hR)
  have hs : leaves n h F ⊆ outside n h := filter_subset _ _
  have hrank := omitter_rank ha hb hc hp (image_mono (code n d) hs)
  have he : #(drop A) ≤ #(shells G d) := (card_le_card (drop_sub hd hu hg)).trans card_image_le
  have h1 : #A = #G := card_image_iff.mpr (fun _ hx _ hy ↦ pack_inj hd (hu _ hx) (hu _ hy))
  have h2 : #U = n-1 := (card_image_iff.mpr
    (fun _ hx _ hy ↦ code_inj hd (outside_sub n _ hx) (outside_sub n _ hy))).trans (outside_card hh)
  have h3 : #P = #(leaves n h F) := card_image_iff.mpr
    (fun _ hx _ hy ↦ code_inj hd (outside_sub n _ (hs hx)) (outside_sub n _ (hs hy)))
  have := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  rw [h1,h2,h3] at hrank
  change #G + #(leaves n h F) ≤ n + #(shells G d)
  omega

end Erdos272.Lanes
