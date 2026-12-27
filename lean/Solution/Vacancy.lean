import Solution.ArmClose
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star
open scoped Classical

variable {F H K : Family} {h v t x y z n b u w d e i j : ℕ} {S T : Row}

def windows (n h : ℕ) (H : Family) :=
  (segment n).filter fun d ↦ grid h d 2 2 ∈ H

def vacancy (F : Family) (h d : ℕ) : Row :=
  if grid h d 2 0 ∉ F then grid h d 2 0
  else if grid h d 0 2 ∉ F then grid h d 0 2
  else if grid h d 1 1 ∉ F then grid h d 1 1
  else grid h (2*d) 1 1

lemma vacancy_kind (F : Family) (h d : ℕ) (hd : grid h d 2 2 ∈ F) :
    vacancy F h d = grid h d 2 0 ∨ vacancy F h d = grid h d 0 2 ∨
    (Arms F h d ∧ vacancy F h d = grid h d 1 1) ∨
    (Arms F h d ∧ grid h d 1 1 ∈ F ∧ vacancy F h d = grid h (2*d) 1 1) := by
  unfold vacancy
  split
  · exact .inl rfl
  next hl =>
    split
    · exact .inr (.inl rfl)
    next hr =>
      have ha : Arms F h d := ⟨hd,not_not.mp hl,not_not.mp hr⟩
      split
      · exact .inr (.inr (.inl ⟨ha,rfl⟩))
      next hm => exact .inr (.inr (.inr ⟨ha,not_not.mp hm,rfl⟩))

lemma absent (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F)
    (hd : 0 < d) (hu : grid h d 2 2 ∈ F) : vacancy F h d ∉ F := by
  unfold vacancy
  split
  · assumption
  next hl =>
    split
    · assumption
    next hr =>
      split
      · assumption
      next hm =>
        exact fun hs ↦ no_threat hf hst hd
          ⟨⟨hu,not_not.mp hl,not_not.mp hr⟩,not_not.mp hm,.inl hs⟩

lemma grid_interval (hx : x ∈ grid h d i j) : h-d*i ≤ x ∧ x ≤ h+d*j := by
  simp only [grid,mem_union,mem_image,mem_range,Nat.lt_succ_iff] at hx
  rcases hx with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
  · have := Nat.mul_le_mul_left d hk
    omega
  · have := Nat.mul_le_mul_left d hk
    omega

lemma extents (he : grid h d i j = grid h e u w) : h-d*i=h-e*u ∧ h+d*j=h+e*w := by
  have h1 := grid_interval (show h-d*i ∈ grid h e u w from he.le (in_left le_rfl))
  have h2 := grid_interval (show h-e*u ∈ grid h d i j from he.ge (in_left le_rfl))
  have h3 := grid_interval (show h+d*j ∈ grid h e u w from he.le (in_right le_rfl))
  have h4 := grid_interval (show h+e*w ∈ grid h d i j from he.ge (in_right le_rfl))
  omega

lemma window_lim (hf : IsArithInterSet n F) (hu : grid h d 2 2 ∈ F) :
    2*d < h ∧ h+2*d ≤ n := by
  have he := board_sub hf _ hu
  have := (mem_Icc.mp (he (show h-d*2 ∈ grid h d 2 2 from in_left le_rfl))).1
  have := (mem_Icc.mp (he (show h+d*2 ∈ grid h d 2 2 from in_right le_rfl))).2
  omega

lemma vacancy_order (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F)
    (hd : 0 < d) (hl : d < e) (hu : grid h d 2 2 ∈ F) (hv : grid h e 2 2 ∈ F) :
    vacancy F h d ≠ vacancy F h e := by
  have hh := window_lim hf hv
  intro hn
  rcases vacancy_kind F h d hu with h1|h1|⟨_,h1⟩|⟨ha,hm,h1⟩ <;>
    rcases vacancy_kind F h e hv with h2|h2|⟨hb,h2⟩|⟨_,_,h2⟩ <;>
    have h3 := extents (h1.symm.trans (hn.trans h2)) <;> try omega
  have he : e = 2*d := by omega
  exact no_threat hf hst hd ⟨ha,hm,.inr (he ▸ hb)⟩

lemma vacancy_inj (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F)
    (hH : H ⊆ F) (h : ℕ) :
    Set.InjOn (vacancy F h) (↑(windows n h H) : Set ℕ) := by
  intro d hd e he eq
  obtain ⟨hd,h1⟩ := mem_filter.mp hd
  obtain ⟨he,h2⟩ := mem_filter.mp he
  rcases lt_trichotomy d e with h|h|h
  · exact (vacancy_order hf hst (mem_Icc.mp hd).1 h (hH h1) (hH h2) eq).elim
  · exact h
  · exact (vacancy_order hf hst (mem_Icc.mp he).1 h (hH h2) (hH h1) eq.symm).elim

lemma vacancy_spec (hf : IsArithInterSet n F) (hd : 0 < d) (hu : grid h d 2 2 ∈ F) :
    h ∈ vacancy F h d ∧ Good (vacancy F h d) ∧ #(vacancy F h d) ≤ 3 ∧
    vacancy F h d ⊆ grid h d 2 2 := by
  have hh := (window_lim hf hu).1
  rcases vacancy_kind F h d hu with h1|h1|⟨_,h1⟩|⟨_,_,h1⟩ <;> rw [h1] <;>
    refine ⟨?_,Wu.grid_good (by omega) (by omega),(grid_size _ _ _ _).trans (by decide),?_⟩ <;>
    simp [window_eq,left_eq,right_eq,middle_eq,Construction.allFive,subset_iff]

end Erdos272.Forks

