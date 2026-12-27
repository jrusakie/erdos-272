import Solution.GapProduct

namespace Erdos272.Gaps
open Finset
open scoped Classical

variable {F : Family} {n x y d z u D s : ℕ} {S : Row}

noncomputable def starts (S : Row) (d : ℕ) : Row := by
  classical
  exact S.filter fun x ↦ Next S x d

lemma count_starts (hf : IsArithInterSet n F) (d : ℕ) :
    (∑ S ∈ F, #(starts S d)) = ∑ x ∈ Icc 1 n, #(group F d x) := by
  have he : ∀ S ∈ F, starts S d = (Icc 1 n).filter (fun x ↦ Next S x d) := by
    intro S hs
    ext x
    simp only [starts,mem_filter]
    exact ⟨fun h ↦ ⟨board_sub hf _ hs h.1,h.2⟩,fun h ↦ ⟨h.2.1,h.2⟩⟩
  rw [sum_congr rfl (fun S h ↦ congrArg card (he S h))]
  simp only [group,card_filter]
  exact sum_comm

lemma all_count (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S) (hd : 0 < d) :
    #(group F d x) ≤ n := by
  have hsub := group_sub F d x
  have he : ∀ S ∈ group F d x, ({x,x+d} : Row) ⊆ S := by
    intro S hs
    have hu := group_next F d x S hs
    exact insert_subset hu.1 (singleton_subset_iff.mpr hu.2.1)
  have hc : #({x,x+d} : Row) = 2 := by rw [card_insert_of_notMem (by rw [mem_singleton];omega),card_singleton]
  have hw := Wu.sparse (legal_sub hf hsub) hc.ge he
    (fun S hs h ↦ hn _ (hsub hs) (h.symm ▸ good_pair x (x+d))) (fun _ hs ↦ hn _ (hsub hs))
  have hs : ((group F d x).biUnion id \ ({x,x+d} : Row)) ⊆ Icc 1 n := by
    intro z hz
    obtain ⟨S,hs,hz⟩ := mem_biUnion.mp (mem_sdiff.mp hz).1
    exact board_sub hf S (hsub hs) hz
  simpa [Nat.card_Icc] using hw.trans (card_le_card hs)

lemma isolate (hf : IsArithInterSet n F) (hm : Meets F) (hd : 0 < d) (hu : n ≤ u*u) :
    ∃ r, ∀ x, x % d ≠ r % d → #(group F d x) ≤ n/d+1+u := by
  by_cases h : ∃ r, n/d+1+u < #(group F d r)
  · obtain ⟨r,hr⟩ := h
    refine ⟨r,?_⟩
    intro x hne
    by_contra! h
    have hc := column_size n d r
    have hc' := column_size n d x
    have hl := product hf hm hd hne
    have h1 : u < #(group F d x) - #(column n d r) := by omega
    have h2 : u < #(group F d r) - #(column n d x) := by omega
    exact (hl.trans hu).not_gt (Nat.mul_lt_mul_of_lt_of_lt h1 h2)
  · push Not at h
    exact ⟨0,fun x _ ↦ h x⟩

def toll (n u d : ℕ) := n*(2*(n/d+1)+u)

lemma pitch_bound (hf : IsArithInterSet n F) (hm : Meets F) (hn : ∀ S ∈ F, ¬ Good S)
    (hu : n ≤ u*u) (hd : 0 < d) :
    ∑ S ∈ F, #(starts S d) ≤ toll n u d := by
  obtain ⟨r,hr⟩ := isolate hf hm hd hu
  rw [count_starts hf]
  have hl : ∀ x ∈ Icc 1 n, #(group F d x) ≤ n/d+1+u + (if x % d = r % d then n else 0) := by
    intro x _
    by_cases h : x % d = r % d
    · rw [ite_eq_left h]
      exact (all_count hf hn hd).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right h,add_zero]
      exact hr _ h
  have he := sum_le_sum hl
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul,← sum_filter,
    sum_const,smul_eq_mul] at he
  apply he.trans
  have hw := Nat.mul_le_mul_right n (column_size n d r)
  unfold column at hw
  unfold toll
  linarith only [hw]

end Erdos272.Gaps
