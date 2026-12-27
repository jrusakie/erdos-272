import Solution.SupportPrice

namespace Erdos272.Cross.RailSet
open Finset Intervals Lanes Wu
open scoped Classical
variable {F H : Family} {h n x g t d z : ℕ} {S T : Row} {f : Row → ℕ}
variable (a : RailSet n h x g d t F H)

noncomputable def collisions (n h x g : ℕ) (F H : Family) (f : Row → ℕ) :=
  (crooked (Omits F h)).filter fun S ↦ f S ∈ fringe H x g (leaves n h F)

def Picks (n h x g : ℕ) (F : Family) (f : Row → ℕ) :=
  ∀ S ∈ crooked (Omits F h), Claim (Omits F h) (leaves n h F) x g S (f S)

include a

lemma select : ∃ f, Picks n h x g F f := by
  have hh : ∀ S ∈ Omits F h, leaves n h F ⊆ S := fun _ hs ↦ all_leaves a.c.meet hs
  have hc : ∀ S ∈ Omits F h, Layer x g S 1 :=
    fun S hs ↦ layer_one (hh S hs a.c.left) (hh S hs a.c.right)
  have he : ∀ S ∈ crooked (Omits F h), ∃ z, Claim (Omits F h) (leaves n h F) x g S z := by
    intro S hs
    obtain ⟨hs,hn⟩ := mem_filter.mp hs
    refine exists_claim (legal_sub a.c.legal (omit_sub _ _)) a.gap a.consecutive hh hc hs ?_ hn
    intro eq
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < #((Omits F h).erase S) by
      rw [card_erase_of_mem hs]
      have := a.c.multi
      omega)
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    have hg : Good (S ∩ T) := a.c.legal.2 (omit_sub _ _ hs) (omit_sub _ _ ht) hne.symm
    rw [inter_eq_left.mpr (show S ⊆ T by rw [eq]; exact hh T ht)] at hg
    exact hn hg
  choose! f hf using he
  exact ⟨f,hf⟩

lemma spare (hf : Picks n h x g F f) :
    #(crooked (Omits F h)) + #(leaves n h F) + #(fringe H x g (leaves n h F)) ≤
      n-1 + #(collisions n h x g F H f) := by
  let L := leaves n h F
  let Z := fringe H x g L
  let B := collisions n h x g F H f
  let G := crooked (Omits F h)
  have hb : B ⊆ G := filter_subset _ _
  have hs : Z ⊆ outside n h \ L := by
    intro z hz
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨a.union_out hu,fun ht ↦ hn (mem_union_left _ ht)⟩
  have hL : L ⊆ outside n h := filter_subset _ _
  have hu : #(G \ B) ≤ #((outside n h \ L) \ Z) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hs
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
      have hh := hf S hs
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨omit_outside a.c.legal (crooked_sub _ hs) hh.1,hh.2.1⟩,
        fun h ↦ hn (mem_filter.mpr ⟨hs,h⟩)⟩
    · intro S hs T ht he
      have hs := (mem_sdiff.mp hs).1
      have ht := (mem_sdiff.mp ht).1
      exact claim_unique (legal_sub a.c.legal (omit_sub _ _)) a.gap
        (crooked_sub _ hs) (crooked_sub _ ht) (hf _ hs) (he.symm ▸ hf _ ht)
  have := card_le_card hb
  have := card_le_card hL
  have := card_le_card hs
  rw [card_sdiff_of_subset hs,card_sdiff_of_subset hb,card_sdiff_of_subset hL,outside_card a.c.board] at hu
  have hc := card_le_card hs
  rw [card_sdiff_of_subset hL,outside_card a.c.board] at hc
  have := outside_card a.c.board
  change #G + #L + #Z ≤ n-1 + #B
  omega

lemma free (hf : Picks n h x g F f) (hs : S ∈ collisions n h x g F H f) :
    S ∈ Omits F h ∧ Free (Omits F h) x g S (f S) ∧ ∃ T ∈ H, S ≠ T ∧ f S ∈ T := by
  obtain ⟨hs,hz⟩ := mem_filter.mp hs
  obtain ⟨hu,hz⟩ := mem_sdiff.mp hz
  obtain ⟨T,ht,hT⟩ := mem_biUnion.mp hu
  have hn : S ≠ T := fun eq ↦ (mem_filter.mp hs).2 (eq.symm ▸ (mem_filter.mp (a.sub ht)).2)
  refine ⟨crooked_sub _ hs,?_,T,ht,hn,hT⟩
  rcases (hf _ hs).2.2 with he|he|⟨hl,hr,_⟩
  · exact (he T (a.avoids ht) hn hT).elim
  · exact he
  exact (hz (mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨T,ht,hT⟩,mem_Icc.mpr
    ⟨hl.le,hr.le⟩⟩))).elim

lemma odd (hd : ¬2 ∣ d) : (n-1)/4 < #(goodRows F h \ H) := by
  obtain ⟨f,hf⟩ := a.select
  have he : collisions n h x g F H f = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨_,hu,T,ht,hn,hz⟩ := a.free hf hs
    exact hu.odd a.gap a.span hd (a.grid ht) (a.avoids ht) hn hz
  have h1 := a.spare hf
  rw [he,card_empty] at h1
  have := a.pressure
  omega

end Erdos272.Cross.RailSet
