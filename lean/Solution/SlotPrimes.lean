import Solution.SlotSieve
namespace Erdos272.Wu
open Finset
def five : Finset ℕ := {2,3,5,7,11}

variable {p a g k b : ℕ}

lemma factors_five (hg : 0 < g) (hu : g < 30030) : #g.primeFactors ≤ 5 := by
  let D := five ∪ g.primeFactors
  have hs : five ⊆ D := subset_union_left
  have hf : g.primeFactors ⊆ D := subset_union_right
  have hl (p : ℕ) (hp : p ∈ D \ five) : 13 ≤ p := by
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have hr := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_left hq)
    by_contra! h
    interval_cases p <;> first | exact hq (by decide) | exact (by revert hr;decide)
  have hh (p : ℕ) (hp : p ∈ D \ g.primeFactors) : p ≤ 13 := by
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have hr := (mem_union.mp hp).resolve_right hq
    simp only [five,mem_insert,mem_singleton] at hr
    omega
  by_contra! h
  have ht : #(D \ g.primeFactors) + 1 ≤ #(D \ five) := by
    have := card_le_card hf
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset hf,show #five = 5 by decide]
    omega
  have hs' : 13^(#(D \ five)) ≤ ∏ p ∈ D \ five, p := by
    rw [← prod_const]
    exact prod_le_prod hl
  have hf' : (∏ p ∈ D \ g.primeFactors, p) ≤ 13^(#(D \ g.primeFactors)) := by
    rw [← prod_const]
    exact prod_le_prod hh
  have h1 := Nat.pow_le_pow_right (by decide : 0 < (13:ℕ)) ht
  rw [pow_succ] at h1
  have h2 := Nat.mul_le_mul_right (∏ p ∈ five, p) (h1.trans hs')
  have h3 := Nat.mul_le_mul hf' (Nat.le_of_dvd hg g.prod_primeFactors_dvd)
  rw [prod_sdiff hs,show (∏ p ∈ five, p) = 2310 by decide] at h2
  rw [prod_sdiff hf] at h3
  have ht' := Nat.mul_lt_mul_of_pos_left hu (show 0 < (13:ℕ)^#(D \ g.primeFactors) by positivity)
  linarith only [h2,h3,ht']


variable {t x n : ℕ} {F : Family}

lemma divisor_trans (hg : 0 < g) (ht : 1536*g ≤ 35*t^3) :
    #g.divisors ≤ t :=
  (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (by have := divisor_cube hg;omega)

lemma prime_cost (hg : 0 < g) (ht : 1536*g ≤ 35*t^3) (hp : p ∈ oddDivisors g) :
    30*#(g/p).divisors ≤ 16*t+(if p=3 then 5*t else 0)+(if p=5 then 2*t else 0) := by
  obtain ⟨hne,hd⟩ := mem_erase.mp hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hd
  have hc := divisor_cube (pitch_pos hg hd)
  have he (k : ℕ) (hl : k ≤ p) : k*(#(g/p).divisors)^3 ≤ t^3 := by
    have hh := Nat.mul_le_mul hl hc
    have hh' := Nat.mul_div_le g p
    linarith only [hh,hh',ht]
  have hl := hp.two_le
  have h3 : 3 ≤ p := by omega
  have h6 : p ≠ 6 := by intro h;subst p;revert hp;decide
  have h4 : p ≠ 4 := by intro h;subst p;revert hp;decide
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  split_ifs with h h' h'
  · omega
  · linarith only [he 3 h3,Nat.zero_le ((#(g/p).divisors)^3)]
  · linarith only [he 5 (by omega),Nat.zero_le ((#(g/p).divisors)^3)]
  · linarith only [he 7 (by omega),Nat.zero_le ((#(g/p).divisors)^3)]

lemma prime_total (hg : 0 < g) (ht : 1536*g ≤ 35*t^3) (hu : g < 30030) :
    (∑ p ∈ oddDivisors g, #(g/p).divisors) ≤ 3*t := by
  have he := sum_le_sum (s:=oddDivisors g) fun p hp ↦ prime_cost hg ht hp
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    sum_ite_eq',sum_ite_eq'] at he
  have hc : #(oddDivisors g) ≤ 5 :=
    (card_le_card (erase_subset _ _)).trans (factors_five hg hu)
  have := Nat.mul_le_mul_right (16*t) hc
  split_ifs at he <;> omega

end Erdos272.Wu
