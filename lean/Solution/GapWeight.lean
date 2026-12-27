import Solution.GapCount

namespace Erdos272.Gaps
open Finset Intervals
open scoped Classical

variable {F : Family} {n a d D s : ℕ} {S : Row}

noncomputable def weight (S : Row) (D : ℕ) :=
  ∑ i ∈ range D, (D-i)*#(starts S (i+1))

lemma monotone_starts (ha : ∀ x ∈ S, x < a) (d : ℕ) :
    starts S d ⊆ starts (insert a S) d := by
  intro x hx
  obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_insert_of_mem h1,mem_insert_of_mem h1,mem_insert_of_mem h2,?_⟩
  intro y hy hl
  rcases mem_insert.mp hy with rfl|hy
  · exact (ha _ h2).le
  exact h3 y hy hl

lemma new_start (ha : ∀ x ∈ S, x < a) (hs : S.Nonempty) :
    #(starts S (a-last S)) < #(starts (insert a S) (a-last S)) := by
  have hb := last_mem hs
  have hl := ha _ hb
  have he : last S + (a-last S) = a := by omega
  apply card_lt_card
  refine ⟨monotone_starts ha _,?_⟩
  intro h
  have hc : last S ∈ starts (insert a S) (a-last S) := by
    refine mem_filter.mpr ⟨mem_insert_of_mem hb,mem_insert_of_mem hb,by rw [he];simp,?_⟩
    intro z hz hlt
    rcases mem_insert.mp hz with rfl|hz
    · omega
    · have := (site_bounds hz).2
      omega
  have hn := (mem_filter.mp (h hc)).2.2.1
  rw [he] at hn
  exact (ha _ hn).false

lemma weight_step (ha : ∀ x ∈ S, x < a) (hs : S.Nonempty) (D : ℕ) :
    weight S D + (D+1-(a-last S)) ≤ weight (insert a S) D := by
  let k := a-last S-1
  have hl := ha _ (last_mem hs)
  have he : k+1 = a-last S := by unfold k;omega
  have hm : ∀ i ∈ range D, (D-i)*#(starts S (i+1)) + (if i=k then D-k else 0)
      ≤ (D-i)*#(starts (insert a S) (i+1)) := by
    intro i _
    by_cases h : i=k
    · subst i
      rw [ite_eq_left rfl,he,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (new_start ha hs)
    · rw [ite_eq_right h,add_zero]
      exact Nat.mul_le_mul_left _ (card_le_card (monotone_starts ha _))
  have hh := sum_le_sum hm
  rw [sum_add_distrib,sum_ite_eq'] at hh
  simp only [mem_range] at hh
  have hz : (if k<D then D-k else 0) = D+1-(a-last S) := by split_ifs <;> omega
  rw [hz] at hh
  exact hh

lemma weight_last (hs : ∀ x ∈ S, 1 ≤ x) (D : ℕ) :
    (D+1)*#S ≤ last S + D + weight S D := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hane : a ∉ S := fun h ↦ (ha a h).false
    have hu := last_mem (insert_nonempty a S)
    have hle := (site_bounds (mem_insert_self a S)).2
    have he : last (insert a S)=a := by
      rcases mem_insert.mp hu with e|h
      · exact e
      · have := ha _ h;omega
    rw [he,card_insert_of_notMem hane,Nat.mul_succ]
    rcases S.eq_empty_or_nonempty with h|h
    · have := hs a (mem_insert_self _ _)
      rw [h,card_empty,mul_zero]
      omega
    · have hi := ih (fun x hx ↦ hs x (mem_insert_of_mem hx))
      have ht := weight_step ha h D
      have := ha _ (last_mem h)
      omega

lemma weight_bound (hs : S ⊆ Icc 1 n) (D : ℕ) :
    (D+1)*#S ≤ n + D + weight S D := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  have := weight_last (fun x hx ↦ (mem_Icc.mp (hs hx)).1) D
  have := (mem_Icc.mp (hs (last_mem h))).2
  omega

lemma count_bound (hf : IsArithInterSet n F) (hl : ∀ S ∈ F, s ≤ #S) (D : ℕ) :
    #F*((D+1)*s-(n+D)) ≤
      ∑ i ∈ range D, (D-i) * ∑ S ∈ F, #(starts S (i+1)) := by
  have hu : ∀ S ∈ F, (D+1)*s-(n+D) ≤ weight S D := by
    intro S hs
    have := weight_bound (board_sub hf S hs) D
    have := Nat.mul_le_mul_left (D+1) (hl S hs)
    omega
  have hb := sum_le_sum hu
  rw [sum_const,smul_eq_mul] at hb
  apply hb.trans_eq
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm

end Erdos272.Gaps
