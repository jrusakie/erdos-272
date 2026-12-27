import Solution.Small

open Finset
namespace Erdos272.Construction

def base (n h : ℕ) : Family :=
  insert {h} (((Icc 1 n).powersetCard 2).image fun t ↦ insert h t)

theorem base_card (n h : ℕ) : #(base n h) = n.choose 2 + 1 := by
  let S := (Icc 1 n).powersetCard 2
  have inj : Set.InjOn (fun t : Row ↦ insert h t) (↑S : Set Row) := by
    intro x hx y hy eq
    have cx := (mem_powersetCard.mp hx).2
    have cy := (mem_powersetCard.mp hy).2
    change insert h x = insert h y at eq
    by_cases h₁ : h ∈ x
    · rw [insert_eq_of_mem h₁] at eq
      exact (eq_of_subset_of_card_le (show y ⊆ x from eq.symm ▸ subset_insert h y) (by omega)).symm
    · by_cases h₂ : h ∈ y
      · rw [insert_eq_of_mem h₂] at eq
        exact eq_of_subset_of_card_le (show x ⊆ y from eq ▸ subset_insert h x) (by omega)
      · have u := congrArg (fun t : Row ↦ t.erase h) eq
        simpa [h₁,h₂] using u
  have notin : {h} ∉ S.image (fun t ↦ insert h t) := by
    intro hv
    obtain ⟨t,ht,eq⟩ := mem_image.mp hv
    have ct := (mem_powersetCard.mp ht).2
    have le := card_le_card (subset_insert h t)
    rw [eq,card_singleton] at le
    omega
  unfold base
  rw [card_insert_of_notMem notin, card_image_iff.mpr inj, card_powersetCard, Nat.card_Icc]
  simp

theorem mem_base {n h : ℕ} (hh : h ∈ Icc 1 n) {T : Row} (ht : T ∈ base n h) :
    h ∈ T ∧ T ⊆ Icc 1 n ∧ #T ≤ 3 := by
  rcases mem_insert.mp ht with rfl|ht
  · exact ⟨mem_singleton_self _,singleton_subset_iff.mpr hh,by simp⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hsub,heq⟩ := mem_powersetCard.mp hx
    refine ⟨mem_insert_self _ _,insert_subset hh hsub,?_⟩
    exact (card_insert_le _ _).trans (by omega)

theorem small_meet {h : ℕ} {S T : Row} (hs : h ∈ S) (ht : h ∈ T)
    (cs : #S ≤ 3) (ct : #T ≤ 3) (hne : S ≠ T) : Good (S ∩ T) := by
  refine good_small ⟨h,mem_inter.mpr ⟨hs,ht⟩⟩ ?_
  by_contra! hbig
  have u := eq_of_subset_of_card_le (inter_subset_left (s₁:=S) (s₂:=T)) (by omega)
  have v := eq_of_subset_of_card_le (inter_subset_right (s₁:=S) (s₂:=T)) (by omega)
  exact hne (u.symm.trans v)
end Erdos272.Construction
