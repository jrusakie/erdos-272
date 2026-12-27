import Solution.SlotTotal
namespace Erdos272.Wu
open Finset
def firstFour : Finset ℕ := {3,5,7,11}

variable {p a g k b : ℕ}

lemma factors_firstFour (hg : 0 < g) (hu : g < 15015) : #(oddDivisors g) ≤ 4 := by
  let D := firstFour ∪ (oddDivisors g)
  have hs : firstFour ⊆ D := subset_union_left
  have hf : (oddDivisors g) ⊆ D := subset_union_right
  have hl (p : ℕ) (hp : p ∈ D \ firstFour) : 13 ≤ p := by
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have he := mem_erase.mp ((mem_union.mp hp).resolve_left hq)
    have hr := Nat.prime_of_mem_primeFactors he.2
    have hne := he.1
    by_contra! h
    interval_cases p <;> contradiction
  have hh (p : ℕ) (hp : p ∈ D \ (oddDivisors g)) : p ≤ 13 := by
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have hr := (mem_union.mp hp).resolve_right hq
    simp only [firstFour,mem_insert,mem_singleton] at hr
    omega
  by_contra! h
  have ht : #(D \ (oddDivisors g)) + 1 ≤ #(D \ firstFour) := by
    have := card_le_card hf
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset hf,show #firstFour = 4 by decide]
    omega
  have hs' : 13^(#(D \ firstFour)) ≤ ∏ p ∈ D \ firstFour, p := by
    rw [← prod_const]
    exact prod_le_prod hl
  have hf' : (∏ p ∈ D \ (oddDivisors g), p) ≤ 13^(#(D \ (oddDivisors g))) := by
    rw [← prod_const]
    exact prod_le_prod hh
  have h1 := Nat.pow_le_pow_right (by decide : 0 < (13:ℕ)) ht
  rw [pow_succ] at h1
  have h2 := Nat.mul_le_mul_right (∏ p ∈ firstFour, p) (h1.trans hs')
  have h3 := Nat.mul_le_mul hf' (Nat.le_of_dvd hg ((prod_dvd_prod_of_subset _ _ (fun x ↦ x) (erase_subset 2 g.primeFactors)).trans g.prod_primeFactors_dvd))
  rw [prod_sdiff hs,show (∏ p ∈ firstFour, p) = 1155 by decide] at h2
  unfold oddDivisors at hf h3
  rw [prod_sdiff hf] at h3
  have ht' := Nat.mul_lt_mul_of_pos_left hu (show 0 < (13:ℕ)^#(D \ (oddDivisors g)) by positivity)
  unfold oddDivisors at h2 ht'
  linarith only [h2,h3,ht']



variable {t x n : ℕ} {F : Family}

lemma prime_tight (hg : 0 < g) (ht : 1536*g ≤ 35*t^3) (hu : g < 15015) :
    (∑ p ∈ oddDivisors g, #(g/p).divisors) ≤ 5*t/2 := by
  have he := sum_le_sum (s:=oddDivisors g) fun p hp ↦ prime_cost hg ht hp
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    sum_ite_eq',sum_ite_eq'] at he
  have hc : #(oddDivisors g) ≤ 4 :=
    factors_firstFour hg hu
  have := Nat.mul_le_mul_right (16*t) hc
  split_ifs at he <;> omega


theorem slots_tight (hg : 0 < g) (ht : 1536*g ≤ 35*t^3) (hu : g < 15015) :
    (∑ b ∈ occupied F x g, #(valid b g)) ≤ 6*t := by
  have he := sum_le_sum (s:=occupied F x g) fun b _ ↦ count_extra b g
  rw [sum_add_distrib,← mul_sum] at he
  have h1 := (all_extra (F:=F) (x:=x) hg).trans (divisor_trans hg ht)
  have h2 := (odd_sum (F:=F) (x:=x) hg).trans (prime_tight hg ht hu)
  omega


theorem slots_eighteen (hg : 0 < g) (ht : g ≤ n) (hl : 8000 ≤ n) (hu : n < 30030) :
    (∑ b ∈ occupied F x g, #(valid b g)) ≤ n/18 := by
  by_cases hn : n < 15015
  · have hh := Nat.pow_le_pow_left (show n ≤ 110*(n/108) by omega) 3
    have he := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hl 2)
    have hv : 1536*g ≤ 35*(n/108)^3 := by
      linarith only [hh,he,ht,Nat.zero_le ((n/108)^3)]
    exact (slots_tight hg hv (ht.trans_lt hn)).trans (by omega)
  have hh := Nat.pow_le_pow_left (show n ≤ 130*(n/126) by omega) 3
  have he := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (show 15015 ≤ n by omega) 2)
  have hv : 1536*g ≤ 35*(n/126)^3 := by
    linarith only [hh,he,ht,Nat.zero_le ((n/126)^3)]
  exact (slots_scaled hg hv (ht.trans_lt hu)).trans (by omega)

end Erdos272.Wu




