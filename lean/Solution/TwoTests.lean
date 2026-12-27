import Solution.LocalBill

namespace Erdos272.Claims
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d i j : ℕ} {S T : Row} {p : Pair}
variable {P Q : ℕ → Prop}

/-- A test is hereditary under divisibility, and every row has
    at least one nonzero offset satisfying the test. -/
structure Test (H : Family) (h : ℕ) (P : ℕ → Prop) : Prop where
  down : ∀ ⦃d e⦄, d ∣ e → P e → P d
  contact : ∀ S ∈ H, ∃ x ∈ S, x ≠ h ∧ P (Nat.dist h x)

lemma test_grants (hc : Test H h P) (hp : p ∈ grants H h) : P (pitch h p) := by
  obtain ⟨S,hS,_,_,_,ha⟩ := grant_iff.mp hp
  obtain ⟨x,hx,_,he⟩ := hc.contact _ hS
  exact hc.down (ha _ hx) he

lemma test_initial (hc : Test H h P) (hs : S ∈ H) :
    ∃ x, firstOffset S h x ∧ P (Nat.dist h x) := by
  let V := S.filter fun x ↦ x ≠ h ∧ P (Nat.dist h x)
  obtain ⟨x,hx,hmin⟩ := exists_min_image V (Nat.dist h) (by
    obtain ⟨y,hy⟩ := hc.contact _ hs
    exact ⟨y,mem_filter.mpr hy⟩)
  obtain ⟨hs,hx0,hp⟩ := mem_filter.mp hx
  exact ⟨x,⟨hs,hx0,fun _ hz hz0 hd ↦ hmin _ (mem_filter.mpr ⟨hz,hz0,hc.down hd hp⟩)⟩,hp⟩

lemma test_fault (hc : Test H h P) (he : Test H h Q) (hh : h ∈ S)
    (hs : S ∈ H) (h3 : 3 ≤ #S) (hu : ¬ feasible h S) :
    ∃ p ∈ faults S h ∅, P (pitch h p) ∧ Q (pitch h p) := by
  obtain ⟨x,hx,hpx⟩ := test_initial hc hs
  have hex : ∃ y ∈ S, ¬ Nat.dist h x ∣ Nat.dist h y := by
    obtain ⟨a,ha,ha0,hxa⟩ := other_point hh hx.1 hx.2.1 h3
    by_contra! h
    exact hu (feasible_of hx.1 ha hx.2.1 ha0 hxa (fun z hz ↦ (Nat.gcd_dvd_left _ _).trans (h z hz)))
  by_cases hq : Q (Nat.dist h x)
  · obtain ⟨y,hy,hxy⟩ := hex
    refine ⟨_,unmatched hx hy hxy,?_⟩
    rw [arc_pitch]
    exact ⟨hc.down (Nat.gcd_dvd_left _ _) hpx,he.down (Nat.gcd_dvd_left _ _) hq⟩
  obtain ⟨y,hy,_,hqy⟩ := he.contact _ hs
  have hxy : ¬ Nat.dist h x ∣ Nat.dist h y := fun hd ↦ hq (he.down hd hqy)
  refine ⟨_,unmatched hx hy hxy,?_⟩
  rw [arc_pitch]
  exact ⟨hc.down (Nat.gcd_dvd_left _ _) hpx,he.down (Nat.gcd_dvd_right _ _) hqy⟩

noncomputable def allowance (H : Family) (h : ℕ) (P Q : ℕ → Prop) :=
  (visible H h).filter fun p ↦ P (pitch h p) ∧ Q (pitch h p)

theorem two_tests (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hu : H ⊆ longRows F h) (hc : Test H h P) (he : Test H h Q) :
    #H ≤ #(allowance H h P Q) + #(slack n h H) := by
  let K := H \ eligible H h
  have sub : K ⊆ H := sdiff_subset
  have hn : ∀ S ∈ K, ¬ feasible h S :=
    fun _ hS hp ↦ (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨sub hS,.inr hp⟩)
  have hc' : ∀ S ∈ K, ∃ p ∈ faults S h ∅, P (pitch h p) ∧ Q (pitch h p) := by
    intro S hS
    exact test_fault hc he (long_center _ _ _ (hu (sub hS))) (sub hS)
      (long_size _ _ _ (hu (sub hS))) (hn _ hS)
  choose! f hfault hpq using hc'
  have hg : grants H h ⊆ allowance H h P Q :=
    fun _ hp ↦ mem_filter.mpr ⟨grant_sub _ _ hp,test_grants hc hp,test_grants he hp⟩
  have h1 : #K ≤ #(allowance H h P Q \ grants H h) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hS
      obtain ⟨ht,⟨hx,hy,_⟩,_⟩ := mem_filter.mp (hfault _ hS)
      have hv : f S ∈ visible H h :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,sub hS,ht⟩,hx,hy⟩
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,hpq _ hS⟩,?_⟩
      intro hq
      obtain ⟨T,hT,ht'⟩ := grant_iff.mp hq
      have hst := exclusive hf (hu (sub hS)) (hu hT) (hfault _ hS) ht'.1
      exact hn S hS ⟨_,hst.symm ▸ ht'⟩
    · intro S hS T hT eq
      exact exclusive hf (hu (sub hS)) (hu (sub hT)) (hfault _ hS)
        (eq.symm ▸ (mem_filter.mp (hfault _ hT)).1)
  have h2 := eligible_bill hh hf hu
  unfold K at h1
  rw [card_sdiff_of_subset (show eligible H h ⊆ H from filter_subset _ _),
    card_sdiff_of_subset hg] at h1
  have := card_le_card hg
  omega

end Erdos272.Claims

