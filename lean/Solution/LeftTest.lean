import Solution.Budgets

namespace Erdos272.Scale
open Finset Stock Gaps
open scoped Classical
variable {F : Family} {n h t x : ℕ}

lemma allowance_large (n : ℕ) : n ≤ allowance n := Nat.le_add_left _ _

lemma allowance_small (hn : 10000000000 ≤ n) :
    100000000 * allowance n < n^2 := by
  have := allowance_bound hn
  have := allowance_large n
  omega

lemma many_gaps (hf : IsArithInterSet n F)
    (hb : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, t+3 ≤ #S)
    (hn : 0 < n) (ht : 77*n ≤ 1000*t) : #F ≤ 351*n := by
  have h1 : ∀ d, 0 < d → (∑ S ∈ F, #(starts S d)) ≤ n^2 := by
    intro d hd
    rw [count_starts hf d]
    have hu := sum_le_sum (s:=Icc 1 n) (fun x _ ↦ all_count (x:=x) hf hb hd)
    rwa [sum_const,Nat.card_Icc,show n+1-1=n by omega,smul_eq_mul,← pow_two] at hu
  have h2 := count_bound hf hl 26
  have h3 := sum_le_sum (s:=range 26) (fun i _ ↦ Nat.mul_le_mul_left (26-i) (h1 (i+1) (by omega)))
  have he : (∑ i ∈ range 26, (26-i)) = 351 := by decide +kernel
  rw [← sum_mul,he] at h3
  apply Nat.le_of_mul_le_mul_right _ hn
  have hn' : n ≤ (26+1)*(t+3)-(n+26) := by omega
  apply (Nat.mul_le_mul_left #F hn').trans
  rw [mul_assoc,← pow_two]
  exact h2.trans h3

lemma few_crooked (hf : IsArithInterSet n F) (hl : ∀ S ∈ Omits F h, t+3 ≤ #S)
    (hn : 0 < n) (ht : 77*n ≤ 1000*t) :
    #(Omits (crooked F) h) ≤ 351*n := by
  have hu := omit_sub (crooked F) h
  have hs := hu.trans (crooked_sub F)
  refine many_gaps (legal_sub hf hs) (fun _ hS ↦ crooked_rows F _ (hu hS)) ?_ hn ht
  exact fun _ hS ↦ hl _ (mem_filter.mpr ⟨hs hS,(mem_filter.mp hS).2⟩)

lemma all_payment (hn : 12 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (ht : 77*n ≤ 1000*t)
    (hm : ∃ S ∈ Omits F h, #S=t+3) :
    (n-1-(t+3)).choose 2 ≤ #(longAP F) + 352*n := by
  have hme := strict_meets (by omega) hf hst
  obtain ⟨S,hs,he⟩ := hm
  have hc := crooked_degree hf hme hh hs
  rw [he,contact] at hc
  have h1 := Nat.choose_le_choose 2 (Nat.sub_le (n-1) (t+3))
  have h2 := Nat.choose_le_choose 2 (Nat.sub_le n 1)
  have hy := few_crooked hf hl (by omega) ht
  have hp := pairs_count (by omega) hf.1 hme
  have hu : F ⊆ crooked F ∪ longAP F ∪ pairRows F := by
    intro R hr
    have := strict_minimum (by omega) hf hst R hr
    simp only [crooked,longAP,pairRows,mem_union,mem_filter,hr,true_and]
    by_cases h : Good R
    · simp [h]
      omega
    · simp [h]
  have h3 := (card_le_card hu).trans (card_union_le _ _)
  have h4 := card_union_le (crooked F) (longAP F)
  have h5 := split_card (crooked F) h
  unfold erdos_272.answer at hst
  omega

lemma lower_choose (n t : ℕ) (ht : t+4 ≤ n) :
    (n-t)^2 ≤ 2*(n-1-(t+3)).choose 2 + 9*n := by
  have he : n-t = n-1-(t+3)+4 := by omega
  rw [he]
  linarith only [twice_pairs (n-1-(t+3)),show n-1-(t+3)+4 ≤ n by omega]

theorem left_failure (hn : 10000000000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (ht : 77*n ≤ 1000*t) (ht' : 1000*t < 501*n)
    (hm : ∃ S ∈ Omits F h, #S=t+3) (hx : x=shortSide n h) :
    2000 * target n t < 2000 * supply n x t + 4*M*n^2 := by
  have hb := supply_bound (by omega) hf (strict_meets (by omega) hf hst) hh hl ht hx
  have hu := all_payment (by omega) hf hst hh hl ht hm
  have hq := lower_choose n t (by omega)
  have he := Nat.mul_lt_mul_of_pos_left (allowance_small hn) M_pos
  unfold target
  linarith only [hb,Nat.mul_le_mul_left M hu,Nat.mul_le_mul_left M hq,he,
    Nat.mul_le_mul_left M (allowance_large n),Nat.zero_le (M*allowance n)]

end Erdos272.Scale
