import Solution.LocalGrid
import Solution.ThreeDebts

namespace Erdos272.Claims
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d i j : ℕ} {S T : Row} {p : Pair}

noncomputable def eligible (H : Family) (h : ℕ) :=
  H.filter fun S ↦ Good S ∨ feasible h S

noncomputable def slack (n h : ℕ) (H : Family) :=
  built n h (widened (H.filter Good) n h)

lemma grant_mono (hu : H ⊆ F) (h : ℕ) : grants H h ⊆ grants F h := by
  intro p hp
  obtain ⟨S,hs,hh⟩ := grant_iff.mp hp
  exact grant_iff.mpr ⟨S,hu hs,hh⟩

lemma eligible_bill (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hu : H ⊆ longRows F h) :
    #(eligible H h) ≤ #(grants H h) + #(slack n h H) := by
  let G := H.filter Good
  have hs : G ⊆ H := filter_subset _ _
  have hsub : G ⊆ eligible H h := by
    intro S hS
    obtain ⟨hS,hg⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hS,.inl hg⟩
  have he : ∀ S ∈ eligible H h \ G, ∃ p ∈ faults S h ∅, support h S p := by
    intro S hS
    obtain ⟨hS,hg⟩ := mem_sdiff.mp hS
    obtain ⟨hs,hg'⟩ := mem_filter.mp hS
    have hn : ¬ Good S := fun ho ↦ hg (mem_filter.mpr ⟨hs,ho⟩)
    exact supported_fault (board_sub hf _ (long_sub _ _ (hu hs))) (long_center _ _ _ (hu hs))
      hn (hg'.resolve_left hn)
  choose! f hfault he' using he
  have ht : ∀ S ∈ eligible H h \ G, S ∈ H :=
    fun _ hS ↦ (mem_filter.mp (mem_sdiff.mp hS).1).1
  have hp : #(eligible H h \ G) ≤ #(grants H h \ grants G h) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hS
      refine mem_sdiff.mpr ⟨grant_iff.mpr ⟨S,ht _ hS,he' _ hS⟩,?_⟩
      intro hg
      obtain ⟨T,hT,hp⟩ := grant_iff.mp hg
      have hst := exclusive hf (hu (ht _ hS)) (hu (hs hT)) (hfault _ hS) hp.1
      exact (mem_sdiff.mp hS).2 (hst.symm ▸ hT)
    · intro S hS T hT eq
      exact exclusive hf (hu (ht _ hS)) (hu (ht _ hT)) (hfault _ hS) (eq.symm ▸ (he' _ hT).1)
  have hc : #G ≤ #(grants G h) + #(slack n h H) :=
    genuine_bill hh hf (hs.trans hu) (fun _ hS ↦ (mem_filter.mp hS).2)
  rw [card_sdiff_of_subset hsub,card_sdiff_of_subset (grant_mono hs h)] at hp
  have := card_le_card (grant_mono hs h)
  omega

lemma residual_bill (hf : IsArithInterSet n F) (hu : H ⊆ longRows F h) :
    3 * #(H \ eligible H h) + #(grants H h) ≤ #(visible H h) := by
  let K := H \ eligible H h
  let f := fun S ↦ faults S h ∅
  have sub : K ⊆ H := sdiff_subset
  have hn : ∀ S ∈ K, ¬ feasible h S :=
    fun _ hS hp ↦ (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨sub hS,.inr hp⟩)
  have hc : ∀ S ∈ K, 3 ≤ #(f S) := by
    intro S hS
    exact debt_three (long_center _ _ _ (hu (sub hS))) (long_size _ _ _ (hu (sub hS))) (hn _ hS)
  have hd : (K : Set Row).PairwiseDisjoint f := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro S hS T hT ⟨p,hp⟩
    obtain ⟨h1,h2⟩ := mem_inter.mp hp
    exact exclusive hf (hu (sub hS)) (hu (sub hT)) h1 (mem_filter.mp h2).1
  have hsub : K.biUnion f ⊆ visible H h \ grants H h := by
    intro p hp
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
    obtain ⟨he,⟨hx,hy,_⟩,_⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,sub hS,he⟩,hx,hy⟩,?_⟩
    intro hg
    obtain ⟨T,hT,ht⟩ := grant_iff.mp hg
    have hst := exclusive hf (hu (sub hS)) (hu hT) hp ht.1
    exact hn S hS ⟨p,hst.symm ▸ ht⟩
  have h1 := sum_le_sum hc
  rw [← card_biUnion hd,sum_const,smul_eq_mul] at h1
  have h2 := h1.trans (card_le_card hsub)
  rw [card_sdiff_of_subset (grant_sub H h)] at h2
  have := card_le_card (grant_sub H h)
  change 3 * #K + #(grants H h) ≤ #(visible H h)
  omega

theorem weighted (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hu : H ⊆ longRows F h) :
    3 * #H ≤ 2 * #(grants H h) + #(visible H h) + 3 * #(slack n h H) := by
  have h1 := eligible_bill hh hf hu
  have h2 := residual_bill hf hu
  rw [card_sdiff_of_subset (show eligible H h ⊆ H from filter_subset _ _)] at h2
  omega

end Erdos272.Claims

