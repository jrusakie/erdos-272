import Solution.Vacancy
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star

variable {F H K : Family} {h n d : ℕ} {S T : Row}

lemma cell_strict (C : Finset Pair) (hp : ∀ p ∈ C, 0 < p.1+p.2) (hn : (2,2) ∉ C) :
    #C ≤ #(wing (leftSize C)) + #(wing (rightSize C)) + #(mixed C) := by
  by_cases hb : 2 ≤ leftSize C ∧ 2 ≤ rightSize C
  · let D := insert (2,2) C
    have hl : leftSize D = leftSize C := by
      simp only [D,leftSize,sup_insert]
      exact max_eq_right hb.1
    have hr : rightSize D = rightSize C := by
      simp only [D,rightSize,sup_insert]
      exact max_eq_right hb.2
    have he : mixed D = mixed C := by
      ext ⟨i,j⟩
      rw [mem_mixed,mem_mixed]
      constructor
      · rintro ⟨hi,h1,h2,hc⟩
        rcases mem_insert.mp hi with h|h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact (show ¬ Nat.Coprime 2 2 by decide) hc |>.elim
        exact ⟨h,h1,h2,hc⟩
      exact fun ⟨h,h1,h2,hc⟩ ↦ ⟨mem_insert_of_mem h,h1,h2,hc⟩
    have hh := cell_card D (fun p h ↦ by
      rcases mem_insert.mp h with rfl|h'
      · decide
      exact hp _ h')
    rw [hl,hr,he,ite_eq_left hb,show #D=#C+1 from card_insert_of_notMem hn] at hh
    omega
  have hh := cell_card C hp
  rwa [ite_eq_right hb,add_zero] at hh

lemma cell_window (n h : ℕ) (H : Family) (hd : 0 < d) :
    #(cells n h H d) ≤ #(paid H h d) + if grid h d 2 2 ∈ H then 1 else 0 := by
  have hp : ∀ p ∈ cells n h H d, 0 < p.1+p.2 :=
    fun _ h ↦ ((mem_cells hd).mp h).2.2.1
  have h1 := charge n h H hd
  split
  · have := cell_card _ hp
    split at this <;> omega
  next hn =>
    have h2 := cell_strict _ hp (fun h ↦ hn ((mem_cells hd).mp h).2.2.2)
    omega

theorem window_shadow (hf : IsArithInterSet n H) (hc : Centered H h) (he : {h} ∉ H) :
    #H ≤ #(shadow H) + #(windows n h H) := by
  have hs := sum_cells hf hc
  rw [erase_eq_of_notMem (fun hs ↦ he (core_sub H hs))] at hs
  have hd : ∀ d ∈ segment n, #(cells n h (core H) d) ≤
      #(paid (core H) h d) + if grid h d 2 2 ∈ H then 1 else 0 := by
    intro d ht
    apply (cell_window n h (core H) (mem_Icc.mp ht).1).trans
    apply Nat.add_le_add_left
    split
    next hx => rw [ite_eq_left (core_sub _ hx)]
    · exact Nat.zero_le _
  have hb := hs.trans (sum_le_sum hd)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at hb
  have h1 := all_charges n h (core H)
  have h2 := peel H
  unfold windows
  omega

end Erdos272.Forks

