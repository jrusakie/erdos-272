import Solution.MiddleEdge

namespace Erdos272
open Finset
open scoped Classical

variable {F G : Family} {n h k s : ℕ}

lemma not_equal_to_core (hf : IsArithInterSet n F)
    {A : Row} (hc : ∀ S ∈ F, A ⊆ S) (hn : ∀ S ∈ F, ¬ Good S) (h2 : 2 ≤ #F) :
    ∀ S ∈ F, S ≠ A := by
  intro S hs he
  have hh : (F.erase S).Nonempty := card_pos.mp (by rw [card_erase_of_mem hs];omega)
  obtain ⟨T,ht⟩ := hh
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  have hg : Good (S ∩ T) := hf.2 hs ht hne.symm
  have he' : S ⊆ T := he.symm ▸ hc T ht
  rw [inter_eq_left.mpr he'] at hg
  exact hn S hs hg

lemma leaves_card (hh : h ∈ Icc 1 n) (F : Family) : #(leaves n h F) ≤ n-1 :=
  (card_filter_le _ _).trans_eq (outside_card hh)

/-- The sparse bound for the leaves of a star of actual two-element members. -/
theorem leaves_avoiders (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (hp : 2 ≤ #(leaves n h F)) :
    #(crooked (Omits F h)) + #(leaves n h F) ≤ n := by
  let G := crooked (Omits F h)
  let A := leaves n h F
  have h1 := leaves_card hh F
  have ha : A ⊆ outside n h := filter_subset _ _
  have hs := crooked_sub (Omits F h)
  have hc : ∀ S ∈ G, A ⊆ S := fun _ hS ↦ all_leaves hm (hs hS)
  have hg := legal_sub hf (hs.trans (omit_sub F h))
  have hn := crooked_rows (Omits F h)
  by_cases h2 : 2 ≤ #G
  · have hh' := wu_board hg hn (fun _ hS ↦ omit_outside hf (hs hS)) ha hp hc
      (not_equal_to_core hg hc hn h2)
    rw [outside_card hh] at hh'
    unfold A G at *
    omega
  · unfold G at h2
    omega

lemma no_interval_retained (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hk : n ≤ 2*k) (hs : ∀ S ∈ F, k < #S) (he : ∀ S ∈ F, S ⊆ outside n h)
    (ha : ∀ S ∈ F, k ∈ S ∧ k+1 ∈ S) (ho : ∀ S ∈ F, ¬ Ordinary S) :
    #F ≤ n-(k+1) + 1 := by
  have hx : ∀ S ∈ F, Next S k 1 :=
    fun S hS ↦ ⟨(ha S hS).1,(ha S hS).2,fun _ _ hlt ↦ hlt⟩
  have hl : ∀ S ∈ F, 1 ≤ #(loose S k 1) := by
    intro S hS
    have hu := board_sub hf S hS
    have hg := axis_good (by decide : 0 < 1) hu (ha _ hS).1 (ha _ hS).2
    by_contra! h
    have hempty := card_eq_zero.mp (show #(loose S k 1) = 0 by omega)
    have hsub : S ⊆ axis S k 1 := sdiff_eq_empty_iff_subset.mp hempty
    rw [← Subset.antisymm hsub (axis_sub _ _ _)] at hg
    have := sparse_progression hu hg (ho S hS)
    have := hs S hS
    omega
  have hb := loose_count (by decide : 0 < 1) hf hx he (s:=k+1) hs hl
  rw [outside_card hh,mul_one] at hb
  omega

end Erdos272
