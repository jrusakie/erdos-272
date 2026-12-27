import Solution.WuMass
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Erdos272.Wu
open Finset

def numerator (p : ℕ) := if p=2 then 8 else if p=3 then 3 else if p=5 ∨ p=7 then 8 else 1
def denominator (p : ℕ) := if p=5 ∨ p=7 then p else 1
def exceptionalPrimes : Finset ℕ := {2,3,5,7}

variable {p a g k : ℕ}

lemma power_step (hp : 2 ≤ p) (ha : 3 ≤ a) : (a+2)^3 ≤ p*(a+1)^3 := by
  apply le_trans _ (Nat.mul_le_mul_right _ hp)
  have he := Nat.mul_le_mul_left (a^2) ha
  have hh := Nat.mul_le_mul_left a ha
  linarith only [he,hh,ha]

lemma power_bound (hp : p.Prime) (a : ℕ) :
    denominator p * (a+1)^3 ≤ numerator p * p^a := by
  have h4 : p ≠ 4 := fun e ↦ (show ¬Nat.Prime 4 by decide) (e ▸ hp)
  have h6 : p ≠ 6 := fun e ↦ (show ¬Nat.Prime 6 by decide) (e ▸ hp)
  by_cases ha : a ≤ 3
  · have h := hp.two_le
    by_cases h8 : 8 ≤ p
    · have he : denominator p = 1 := by unfold denominator;split <;> omega
      have he' : numerator p = 1 := by unfold numerator;split_ifs <;> omega
      rw [he,he',one_mul,one_mul]
      exact le_trans (b:=8^a) (by interval_cases a <;> decide) (Nat.pow_le_pow_left h8 _)
    · interval_cases p <;> try contradiction
      all_goals interval_cases a <;> decide
  · push Not at ha
    induction a,ha using Nat.le_induction with
    | base =>
      have h := hp.two_le
      by_cases h8 : 8 ≤ p
      · have he : denominator p = 1 := by unfold denominator;split <;> omega
        have he' : numerator p = 1 := by unfold numerator;split_ifs <;> omega
        rw [he,he',one_mul,one_mul]
        exact le_trans (b:=8^4) (by decide) (Nat.pow_le_pow_left h8 _)
      · interval_cases p <;> first | contradiction | decide
    | succ a ha ih =>
      rw [pow_succ p]
      apply (Nat.mul_le_mul_left _ (power_step hp.two_le (by omega : 3 ≤ a))).trans
      linarith only [Nat.mul_le_mul_left p ih]

lemma divisor_cube (hg : 0 < g) : 35*(#g.divisors)^3 ≤ 1536*g := by
  let D := exceptionalPrimes ∪ g.primeFactors
  have hs : exceptionalPrimes ⊆ D := subset_union_left
  have hf : g.primeFactors ⊆ D := subset_union_right
  have hp (p : ℕ) (h : p ∈ D) : Nat.Prime p := by
    rcases mem_union.mp h with h|h
    · simp [exceptionalPrimes] at h
      rcases h with rfl|rfl|rfl|rfl <;> decide
    · exact Nat.prime_of_mem_primeFactors h
  have he : ∏ p ∈ D, denominator p = 35 := by
    rw [← prod_subset hs (f:=denominator) (by
      intro p _ h
      simp only [exceptionalPrimes,mem_insert,mem_singleton] at h
      exact ite_eq_right (by tauto))]
    decide
  have he' : ∏ p ∈ D, numerator p = 1536 := by
    rw [← prod_subset hs (f:=numerator) (by
      intro p _ h
      simp only [exceptionalPrimes,mem_insert,mem_singleton] at h
      unfold numerator
      split_ifs <;> tauto)]
    decide
  have hn : ∀ p ∈ D, p ∉ g.primeFactors → g.factorization p = 0 := by
    intro p _ h
    rw [← Nat.support_factorization] at h
    exact Finsupp.notMem_support_iff.mp h
  have hd : (∏ p ∈ D, (g.factorization p+1)) = #g.divisors := by
    rw [Nat.card_divisors hg.ne']
    exact (prod_subset hf (fun p h h' ↦ by rw [hn p h h'];rfl)).symm
  have hu : (∏ p ∈ D, p^g.factorization p) = g := by
    exact (prod_subset hf (f:=fun p ↦ p^g.factorization p)
      (fun p h h' ↦ by rw [hn p h h',pow_zero])).symm.trans
      (Nat.prod_primeFactors_pow_factorization hg.ne').symm
  have hl := prod_le_prod (s:=D) (fun p h ↦ power_bound (hp p h) (g.factorization p))
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,he,he',hd,hu] at hl
  exact hl

end Erdos272.Wu
