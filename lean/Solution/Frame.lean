import Solution.Cut

namespace Erdos272.Star
open Finset

def frame (H : Family) (h : ℕ) (D : Finset Pair) :=
  H.filter fun S ↦ ∀ p ∈ edges S, allowed h D p → ∃ T ∈ H, S ≠ T ∧ p ∈ edges T

def budget (H : Family) (h : ℕ) (D : Finset Pair) :=
  (shadow H).filter (allowed h D)

variable {S : Row} {H : Family} {n h c x y : ℕ} {D : Finset Pair}

lemma frame_sub (H : Family) (h : ℕ) (D : Finset Pair) : frame H h D ⊆ H :=
  filter_subset _ _

lemma peel_cut (H : Family) (h : ℕ) (D : Finset Pair) :
    #H + #(budget (frame H h D) h D) ≤ #(frame H h D) + #(budget H h D) := by
  let G := frame H h D
  have sub : G ⊆ H := frame_sub _ _ _
  have sub' : budget G h D ⊆ budget H h D :=
    filter_subset_filter _ (shadow_mono sub)
  have he : ∀ S ∈ H \ G, ∃ p ∈ edges S, allowed h D p ∧ ∀ T ∈ H, p ∈ edges T → S = T := by
    intro S hs
    obtain ⟨hsf,hsn⟩ := mem_sdiff.mp hs
    rw [show G = frame H h D from rfl,frame,mem_filter] at hsn
    have ht := not_and.mp hsn hsf
    push Not at ht
    obtain ⟨p,hp,ha,hu⟩ := ht
    exact ⟨p,hp,ha,fun T hT hh ↦ by_contra fun hn ↦ hu T hT hn hh⟩
  choose! f hf ha huniq using he
  have hcard : #(H \ G) ≤ #(budget H h D \ budget G h D) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hs
      have hsf := (mem_sdiff.mp hs).1
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hsf,hf S hs⟩,ha S hs⟩,?_⟩
      intro hi
      obtain ⟨T,ht,hp⟩ := mem_biUnion.mp (mem_filter.mp hi).1
      exact (mem_sdiff.mp hs).2 ((huniq S hs T (sub ht) hp).symm ▸ ht)
    · intro S hs T ht eq
      exact huniq S hs T (mem_sdiff.mp ht).1 (eq.symm ▸ hf T ht)
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset sub'] at hcard
  have := card_le_card sub
  have := card_le_card sub'
  change #H + #(budget G h D) ≤ #G + #(budget H h D)
  omega

lemma to_frame_grid (hf : IsArithInterSet n H) (hr : Centered H h)
    (hc : Cut H D h c) (hs : S ∈ frame H h D) (hs3 : 3 ≤ #S) :
    ∃ d ∈ segment n, ∃ l r, (l,r) ∈ cells n h (frame H h D) d ∧ S = grid h d l r := by
  have ht := frame_sub H h D hs
  have hh := hr _ ht
  have he : ∀ p ∈ edges S, allowed h D p → witnessed h S p.1 p.2 := by
    rintro ⟨i,j⟩ hp hq
    obtain ⟨T,ht',hn,hp'⟩ := (mem_filter.mp hs).2 _ hp hq
    obtain ⟨hi,hj,_⟩ := mem_edges.mp hp
    obtain ⟨hi',hj',_⟩ := mem_edges.mp hp'
    exact ⟨S ∩ T,inter_subset_left,hf.2 ht ht' hn,mem_inter.mpr ⟨hh,hr _ ht'⟩,
      mem_inter.mpr ⟨hi,hi'⟩,mem_inter.mpr ⟨hj,hj'⟩⟩
  have hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ h → j ≠ h → i ≠ j → witnessed h S i j := by
    intro i hi j hj hi0 hj0 hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact restore hc ht he hi hj hlt hi0 hj0
    · obtain ⟨A,hA,hg,hm,hj',hi'⟩ := restore hc ht he hj hi hlt hj0 hi0
      exact ⟨A,hA,hg,hm,hi',hj'⟩
  have hse : 2 ≤ #(S.erase h) := by rw [card_erase_of_mem hh]; omega
  obtain ⟨x,hx,hm⟩ := exists_min_image (S.erase h) (Nat.dist h) (card_pos.mp (by omega))
  obtain ⟨hxh,hxs⟩ := mem_erase.mp hx
  have hmin : ∀ z ∈ S, z ≠ h → Nat.dist h x ≤ Nat.dist h z :=
    fun z hz hn ↦ hm z (mem_erase.mpr ⟨hn,hz⟩)
  have hxz : ((S.erase h).erase x).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨z,hz⟩ := hxz
  obtain ⟨hzx,hzt⟩ := mem_erase.mp hz
  obtain ⟨hzh,hzs⟩ := mem_erase.mp hzt
  have hd := Nat.dist_pos_of_ne hxh.symm
  have hp : ∀ y ∈ S, path h (Nat.dist h x) S y := by
    intro y hy
    have hu : witnessed h S x y := by
      by_cases h0 : y=h ∨ y=x
      · obtain ⟨A,hA,hg,hh',hx',_⟩ := hw _ hxs _ hzs hxh hzh hzx.symm
        exact ⟨A,hA,hg,hh',hx',h0.elim (fun e ↦ e.symm ▸ hh') (fun e ↦ e.symm ▸ hx')⟩
      · exact hw _ hxs _ hy hxh (fun e ↦ h0 (.inl e)) (fun e ↦ h0 (.inr e.symm))
    obtain ⟨A,ha,hg,hh',hx',hy'⟩ := hu
    obtain ⟨d,hp⟩ := good_paths hg ha hh'
    rw [← nearest hxh hmin (hp x hx')]
    exact hp y hy'
  obtain ⟨l,r,hl,hr',hp',heq⟩ := paths_grid (mem_powerset.mp (hf.1 ht)) hh hxs hxh hd hp
  have hdn : Nat.dist h x ≤ n := by
    have u := Nat.mul_le_mul_left (Nat.dist h x) (show 1 ≤ l+r from hp')
    rw [Nat.mul_one,Nat.mul_add] at u
    omega
  exact ⟨_,mem_Icc.mpr ⟨hd,hdn⟩,l,r,(mem_cells hd).mpr
    ⟨hl,hr',hp',heq ▸ hs⟩,heq⟩

lemma frames_cover (hf : IsArithInterSet n H) (hr : Centered H h)
    (hc : Cut H D h c) (hs3 : ∀ S ∈ H, 3 ≤ #S) :
    #(frame H h D) ≤ ∑ d ∈ segment n, #(cells n h (frame H h D) d) := by
  let rows := fun d ↦ (cells n h (frame H h D) d).image (fun p ↦ grid h d p.1 p.2)
  have sub : frame H h D ⊆ (segment n).biUnion rows := by
    intro S hs
    obtain ⟨d,hd,l,r,ht,he⟩ := to_frame_grid hf hr hc hs (hs3 _ (frame_sub _ _ _ hs))
    exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨(l,r),ht,he.symm⟩⟩
  exact (card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))

end Erdos272.Star
