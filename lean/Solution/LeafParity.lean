import Solution.LeafToll

namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance Wu
open scoped Classical
variable {F H : Family} {h n x y g m k s d w t z : ℕ} {S T : Row}

lemma no_store (hg : g=2 ∨ g=4) : ¬ Stored F x g S z := by
  rintro ⟨_,_,b,p,i,hc,_⟩
  rcases hc with ⟨_,c,j,_,ha⟩|⟨u,v,_,_,ha⟩
  · have hh := ha.three
    have hu := Nat.le_of_dvd (show 0 < g by omega) ha.grid.1
    have he := ha.hsmall
    have hl := ha.hp.two_le
    have hne : c ≠ 3 := by
      intro eq
      have hd := ha.grid.1
      rw [eq] at hd
      rcases hg with rfl|rfl <;> norm_num at hd
    rw [show c=4 by omega,show Nat.minFac 4 = 2 by decide] at he
    omega
  · have h1 := (mem_erase.mp ha.hp).1
    have h2 := Nat.prime_of_mem_primeFactors (mem_erase.mp ha.hp).2
    have h3 := (dvd_mul_left p u).trans ha.complete.1
    have h4 : p ∣ 2*2 := h3.trans (by rcases hg with rfl|rfl <;> decide)
    have h5 : p ∣ 2 := (h2.dvd_mul.mp h4).elim id id
    exact h1 (le_antisymm (Nat.le_of_dvd (by decide) h5) h2.two_le)

lemma RailSet.parity (a : RailSet n h x g 1 t F H) (hg : g=2 ∨ g=4) :
    #(crooked (Omits F h)) + #(leaves n h F) + #H ≤ n-1 + #(reserved (Omits F h)) := by
  obtain ⟨f,hf⟩ := a.select
  let U := H.biUnion id
  let C := crooked (Omits F h)
  have he : #C ≤ #(outside n h \ U) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hs
      have hh := hf S hs
      refine mem_sdiff.mpr ⟨omit_outside a.c.legal (crooked_sub _ hs) hh.1,?_⟩
      intro hu
      obtain ⟨T,ht,hT⟩ := mem_biUnion.mp hu
      have hn : S ≠ T := fun eq ↦ (mem_filter.mp hs).2 (eq.symm ▸ (mem_filter.mp (a.sub ht)).2)
      rcases hh.2.2 with hh|hh|hh
      · exact hh _ (a.avoids ht) hn hT
      · exact hh.odd a.gap a.span (by decide) (a.grid ht) (a.avoids ht) hn hT
      exact no_store hg hh
    · intro S hs T ht he
      exact claim_unique (legal_sub a.c.legal (omit_sub _ _)) a.gap
        (crooked_sub _ hs) (crooked_sub _ ht) (hf _ hs) (he.symm ▸ hf _ ht)
  have hL : #(leaves n h F) + 1 ≤ #(spine H x g (leaves n h F)) := by
    rw [← card_insert_of_notMem (a.consecutive (x+1) (by omega) (by omega))]
    apply card_le_card
    refine insert_subset ?_ subset_union_left
    obtain ⟨T,ht⟩ := a.exists_row
    have ht' : x+1 ∈ T := (a.bands _ ht).2.2 _ (a.low ht) _ (a.high ht) _ (by omega) (by omega) (by omega)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨T,ht,ht'⟩,mem_Icc.mpr (by omega)⟩)
  have hb : U ⊆ outside n h := fun _ hz ↦ a.union_out hz
  have hc := card_le_card hb
  rw [card_sdiff_of_subset hb,outside_card a.c.board] at he
  rw [outside_card a.c.board] at hc
  have := a.strips
  have := unit_shell (Omits F h)
  unfold U C at *
  omega

end Erdos272.Cross
