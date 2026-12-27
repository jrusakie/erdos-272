import Explora.RejaEnunciado

/- The pruning of lem:grid of D. O'Keefe (grids.tex): rows whose charge fits in their private
   sites are removed. No sites are deleted: what remains of a row is its shared part, `core`. The weights
   `ω` are `1` at an unmarked site and `0` at a mark; other values work equally well. -/
namespace Erdos272.Reja
open Finset
open scoped Classical

variable {T C : Family} {A S U : Row} {z : ℕ}

/-- Sites of `S` outside `A` that lie in no other row of `T`. -/
noncomputable def priv (T : Family) (A S : Row) : Row :=
  S.filter fun z ↦ z ∉ A ∧ ∀ U ∈ T, U ≠ S → z ∉ U

/-- What remains of `S` after removing its private sites. -/
noncomputable def core (T : Family) (A S : Row) : Row :=
  S.filter fun z ↦ z ∈ A ∨ ∃ U ∈ T, U ≠ S ∧ z ∈ U

lemma mem_priv : z ∈ priv T A S ↔ z ∈ S ∧ z ∉ A ∧ ∀ U ∈ T, U ≠ S → z ∉ U := mem_filter

lemma mem_core : z ∈ core T A S ↔ z ∈ S ∧ (z ∈ A ∨ ∃ U ∈ T, U ≠ S ∧ z ∈ U) := mem_filter

lemma core_sub : core T A S ⊆ S := filter_subset _ _

lemma priv_sub : priv T A S ⊆ S := filter_subset _ _

lemma sdiff_priv : S \ priv T A S = core T A S := by
  ext z
  rw [mem_sdiff,mem_priv,mem_core]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    by_contra! h3
    exact h2 ⟨h1,h3.1,h3.2⟩
  · rintro ⟨h1,h2⟩
    refine ⟨h1,fun h3 ↦ ?_⟩
    rcases h2 with h2|⟨U,hU,hn,hz⟩
    · exact h3.2.1 h2
    · exact h3.2.2 U hU hn hz

/-- The private parts of two rows are disjoint. -/
lemma priv_disjoint (hU : U ∈ T) (hn : S ≠ U) : Disjoint (priv T A S) (priv T A U) :=
  disjoint_left.mpr fun _ h h' ↦ (mem_priv.mp h).2.2 U hU hn.symm (mem_priv.mp h').1

/-- The pruning. There remain rows `T` whose charge exceeds their private part; what was removed is paid
    by distinct sites outside `T`. If none remains, the last row removed loses no site. -/
theorem peel (A : Row) (ω : ℕ → ℕ) (c : Row → ℕ) (C : Family) : ∃ T ⊆ C,
    (∀ S ∈ T, ∑ z ∈ priv T A S, ω z < c S) ∧
    ∑ S ∈ C \ T, c S ≤ ∑ z ∈ (C.biUnion id \ T.biUnion id) \ A, ω z ∧
    (T = ∅ → C.Nonempty → ∃ S₀ ∈ C, ∑ S ∈ C.erase S₀, c S ≤ ∑ z ∈ (C.biUnion id \ S₀) \ A, ω z) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
  by_cases h : ∀ S ∈ C, ∑ z ∈ priv C A S, ω z < c S
  · refine ⟨C,Subset.refl _,h,by simp,fun h1 h2 ↦ ?_⟩
    rw [h1] at h2
    exact (not_nonempty_empty h2).elim
  push Not at h
  obtain ⟨S,hS,hc⟩ := h
  obtain ⟨T,hT,h1,h2,h3⟩ := ih _ (erase_ssubset hS)
  have hST : S ∉ T := fun h ↦ (mem_erase.mp (hT h)).1 rfl
  have hout : ∀ z ∈ priv C A S, z ∉ (C.erase S).biUnion id := fun z hz h ↦ by
    obtain ⟨U,hU,hz'⟩ := mem_biUnion.mp h
    obtain ⟨hn,hU⟩ := mem_erase.mp hU
    exact (mem_priv.mp hz).2.2 U hU hn hz'
  have hsub : (C.erase S).biUnion id ⊆ C.biUnion id := biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  refine ⟨T,hT.trans (erase_subset _ _),h1,?_,fun h4 _ ↦ ?_⟩
  · have h5 : C \ T = insert S (C.erase S \ T) := by
      ext U
      simp only [mem_sdiff,mem_insert,mem_erase]
      by_cases hU : U = S
      · subst hU; simp [hS,hST]
      · simp [hU]
    rw [h5,sum_insert (fun h ↦ (mem_erase.mp (mem_sdiff.mp h).1).1 rfl)]
    refine (Nat.add_le_add hc h2).trans ?_
    rw [← sum_union (disjoint_left.mpr fun z hz h ↦ hout z hz (mem_sdiff.mp (mem_sdiff.mp h).1).1)]
    refine sum_le_sum_of_subset fun z hz ↦ ?_
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨h6,h7,h8⟩ := mem_priv.mp hz
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hS,h6⟩,fun h ↦ ?_⟩,h7⟩
      obtain ⟨U,hU,hz'⟩ := mem_biUnion.mp h
      exact hout z hz (mem_biUnion.mpr ⟨U,hT hU,hz'⟩)
    · exact sdiff_subset_sdiff (sdiff_subset_sdiff hsub (Subset.refl _)) (Subset.refl _) hz
  · rcases (C.erase S).eq_empty_or_nonempty with h5|h5
    · exact ⟨S,hS,by rw [h5,sum_empty]; exact Nat.zero_le _⟩
    obtain ⟨S₀,hS₀,h6⟩ := h3 h4 h5
    obtain ⟨hn,hS₀'⟩ := mem_erase.mp hS₀
    refine ⟨S₀,hS₀',?_⟩
    rw [← insert_erase (mem_erase.mpr ⟨hn.symm,hS⟩ : S ∈ C.erase S₀),
      sum_insert (fun h ↦ (mem_erase.mp h).1 rfl),erase_right_comm]
    refine (Nat.add_le_add hc h6).trans ?_
    rw [← sum_union (disjoint_left.mpr fun z hz h ↦ hout z hz (mem_sdiff.mp (mem_sdiff.mp h).1).1)]
    refine sum_le_sum_of_subset fun z hz ↦ ?_
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨h7,h8,h9⟩ := mem_priv.mp hz
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hS,h7⟩,h9 S₀ hS₀' hn⟩,h8⟩
    · exact sdiff_subset_sdiff (sdiff_subset_sdiff hsub (Subset.refl _)) (Subset.refl _) hz

/-- With enough capacity, exactly `m` units are chosen. -/
lemma spread (ω : ℕ → ℕ) (E : Row) : ∀ m ≤ ∑ z ∈ E, ω z, ∃ σ : ℕ → ℕ,
    (∀ z, σ z ≤ ω z) ∧ (∀ z, σ z ≠ 0 → z ∈ E) ∧ ∑ z ∈ E, σ z = m := by
  induction E using Finset.induction_on with
  | empty => exact fun m hm ↦ ⟨fun _ ↦ 0,by simp,by simp,by simpa using (Nat.le_zero.mp hm).symm⟩
  | insert a E ha ih =>
    intro m hm
    rw [sum_insert ha] at hm
    obtain ⟨σ,h1,h2,h3⟩ := ih (m-min m (ω a)) (by omega)
    refine ⟨Function.update σ a (min m (ω a)),fun z ↦ ?_,fun z hz ↦ ?_,?_⟩
    · by_cases hz : z = a
      · subst hz; simp
      · rw [Function.update_of_ne hz]; exact h1 z
    · by_cases hz' : z = a
      · subst hz'; exact mem_insert_self _ _
      · rw [Function.update_of_ne hz'] at hz
        exact mem_insert_of_mem (h2 z hz)
    · have h4 : ∑ z ∈ E, Function.update σ a (min m (ω a)) z = ∑ z ∈ E, σ z :=
        sum_congr rfl fun z hz ↦ Function.update_of_ne (fun h : z = a ↦ ha (h ▸ hz)) _ σ
      rw [sum_insert ha,Function.update_self,h4,h3]
      omega

end Erdos272.Reja
