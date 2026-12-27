import Explora.RejaRejilla

/- lem:support of D. O'Keefe (grids.tex) for every weight, with its constant `R_q(g)`. The crooked rows
   choose sites outside the run extending their trace on the intervals; those sites are not in the union
   of the intervals, and lem:selections is applied to them with all the divisors of `g`. -/
namespace Erdos272.Reja
open Finset Erdos272.Star Erdos272.Plano Intervals
open scoped Classical

variable {n x g q : ℕ} {C P : Family}

/-- Version with the crooked rows separated, for any payment `c` bounded by `q` and by what is left over
    from the principal run. -/
theorem support_all (hf : IsArithInterSet n (C ∪ P)) (hg : 0 < g)
    (hr : ∀ S ∈ C ∪ P, x ∈ S ∧ x+g ∈ S) (hC : ∀ S ∈ C, ¬ Good S) (hP : ∀ S ∈ P, Ordinary S)
    (hne : P.Nonempty) {c : Row → ℕ} (hc : ∀ S ∈ C, c S ≤ q)
    (hl : ∀ S ∈ C, ∀ r, Wu.Principal x g S r → c S ≤ #(loose S x (g/r))) :
    ∑ S ∈ C, c S ≤ #(C.biUnion id \ P.biUnion id) + Rq n q g := by
  have htr : ∀ S ∈ C, ∀ I ∈ P, ∃ r, Wu.Principal x g S r ∧ ∀ z ∈ S ∩ I, path x (g/r) S z := by
    intro S hS I hI
    have h1 := hr S (mem_union_left _ hS)
    have h2 := hr I (mem_union_right _ hI)
    refine unit_trace (hP I hI) h2.1 h2.2 hg h1.1 h1.2
      (hf.2 (mem_union_left _ hS) (mem_union_right _ hI) ?_)
    rintro rfl
    exact hC S hS (unit_good (hP S hI))
  obtain ⟨I₀,hI₀⟩ := hne
  have hpr : ∀ S ∈ C, ∃ r, Wu.Principal x g S r := fun S hS ↦ by
    obtain ⟨r,h,_⟩ := htr S hS I₀ hI₀
    exact ⟨r,h⟩
  choose! r hr' using hpr
  have h1 : ∀ S ∈ C, ∃ σ : ℕ → ℕ, (∀ z, σ z ≤ 1) ∧ (∀ z, σ z ≠ 0 → z ∈ loose S x (g/r S)) ∧
      ∑ z ∈ S, σ z = c S := by
    intro S hS
    obtain ⟨σ,h2,h3,h4⟩ := spread (fun _ ↦ 1) (loose S x (g/r S)) (c S)
      (by rw [← card_eq_sum_ones]; exact hl S hS _ (hr' S hS))
    refine ⟨σ,h2,h3,?_⟩
    rw [← h4]
    refine (sum_subset sdiff_subset fun z _ hz ↦ ?_).symm
    by_contra h5
    exact hz (h3 z h5)
  choose! σ h2 h3 h4 using h1
  have hout : ∀ S ∈ C, ∀ z ∈ S, σ S z ≠ 0 → ¬ path x (g/r S) S z := fun S hS z hz h0 hp ↦
    (mem_sdiff.mp (h3 S hS z h0)).2 (mem_filter.mpr ⟨hz,hp⟩)
  have hoff : ∀ S ∈ C, ∀ z ∈ S, σ S z ≠ 0 → ∀ I ∈ P, z ∉ I := fun S hS z hz h0 I hI hzI ↦ by
    obtain ⟨t,h5,h6⟩ := htr S hS I hI
    exact hout S hS z hz h0 ((hr' S hS).unique h5 ▸ h6 z (mem_inter.mpr ⟨hz,hzI⟩))
  have hch : Choice x g 1 q g.divisors C id r σ (fun _ ↦ 1) := by
    refine ⟨fun b hb a ha ↦ Nat.mem_divisors.mpr ⟨ha.trans (Nat.dvd_of_mem_divisors hb),hg.ne'⟩,
      fun b hb ↦ Nat.pos_of_mem_divisors hb,
      fun S hS ↦ Nat.mem_divisors.mpr ⟨(hr' S hS).1.1,hg.ne'⟩,
      fun S hS T hT hn z hz ↦ Wu.two_orders hg (hf.2 (mem_union_left _ hS) (mem_union_left _ hT) hn)
        (hr' S hS) (hr' T hT) z hz,fun S hS z hz h0 ↦ ⟨?_,hout S hS z hz h0⟩,
      fun S hS z _ ↦ h2 S hS z,fun S hS ↦ (h4 S hS).le.trans (hc S hS)⟩
    by_contra! hh
    refine hoff S hS z hz h0 I₀ hI₀ ?_
    obtain ⟨a,b,_,rfl⟩ := hP I₀ hI₀
    obtain ⟨h5,h6⟩ := hr _ (mem_union_right _ hI₀)
    have h7 := mem_Icc.mp h5
    have h8 := mem_Icc.mp h6
    exact mem_Icc.mpr (by omega)
  have hE : ∀ S ∈ C, ∀ z ∈ id S, σ S z ≠ 0 → z ∈ C.biUnion id \ P.biUnion id := fun S hS z hz h0 ↦
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hS,hz⟩,fun h ↦ by
      obtain ⟨I,hI,hz'⟩ := mem_biUnion.mp h
      exact hoff S hS z hz h0 I hI hz'⟩
  have hEn : C.biUnion id \ P.biUnion id ⊆ Icc 1 n := sdiff_subset.trans (biUnion_subset.mpr
    fun S hS ↦ board_sub hf S (mem_union_left _ hS))
  have hw : ∀ u ∈ g.divisors, load x g 1 q (C.biUnion id \ P.biUnion id) (fun _ ↦ 1) u ≤ room n g 1 q u := by
    intro u hu
    have h5 := board_sub hf I₀ (mem_union_right _ hI₀)
    have h6 := hr I₀ (mem_union_right _ hI₀)
    exact load_room (fun _ ↦ le_refl 1) hg hEn (mem_Icc.mp (h5 h6.1)).1
      (by rw [Nat.one_mul]; exact (mem_Icc.mp (h5 h6.2)).2) (Nat.dvd_of_mem_divisors hu)
  rw [← sum_congr rfl h4,card_eq_sum_ones]
  rcases loss_spec n g 1 q g.divisors with h5|⟨π,_,_,h5⟩
  · have h6 := choice_cover hch (R₀:=∅) (y:=0)
      (fun S _ z hz ↦ (notMem_empty z (mem_inter.mp hz).2).elim) hE
    rw [sdiff_empty] at h6
    rw [Rq,h5]
    exact h6.trans (Nat.add_le_add_left (sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hw u hu)) _)
  · rw [Rq,h5]
    exact (choice_prime hch π hE).trans (Nat.add_le_add_left
      (sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hw u hu)) _)

/-- **lem:support** for every `q`. -/
theorem soporte : Soporte := by
  intro n x y q C P hxy hf hr hP hne
  obtain ⟨g,rfl⟩ : ∃ g, y = x+g := ⟨y-x,by omega⟩
  have hg : 0 < g := by omega
  have hsub : C.filter (¬ Good ·) ∪ P ⊆ C ∪ P := union_subset_union_left (filter_subset _ _)
  have h1 := support_all (C:=C.filter (¬ Good ·)) (q:=q) (c:=fun S ↦ min q (farKeep S {x,x+g}))
    (legal_sub hf hsub) hg (fun S hS ↦ hr S (hsub hS)) (fun S hS ↦ (mem_filter.mp hS).2) hP hne
    (fun S _ ↦ Nat.min_le_left _ _) (fun S hS r h ↦ (Nat.min_le_right _ _).trans
      (keep_loose (board_sub hf S (hsub (mem_union_left _ hS))) hg h))
  have h2 : ∑ S ∈ C, min q (farKeep S {x,x+g}) =
      ∑ S ∈ C.filter (¬ Good ·), min q (farKeep S {x,x+g}) := by
    refine (sum_subset (filter_subset _ _) fun S hS hn ↦ ?_).symm
    have hG : Good S := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hS,h⟩)
    have h3 : farKeep S {x,x+g} ≤ #(S \ S) := Nat.sInf_le ⟨S,Subset.refl S,insert_subset
      (hr S (mem_union_left _ hS)).1 (singleton_subset_iff.mpr (hr S (mem_union_left _ hS)).2),hG,le_refl _⟩
    rw [sdiff_self,bot_eq_empty,card_empty] at h3
    omega
  have h3 := hull_union hxy hP (fun S hS ↦ hr S (mem_union_right _ hS)) hne
  have h4 := union_parts (C:=C.filter (¬ Good ·)) (P:=P)
  have h5 := card_le_card (biUnion_subset_biUnion_of_subset_left id hsub)
  rw [Nat.add_sub_cancel_left] at h3 ⊢
  omega

end Erdos272.Reja
