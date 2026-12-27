import Solution.DivisorScale

namespace Erdos272.Wu
open Finset

def six : Finset ℕ := {2,3,5,7,11,13}

variable {p a g k b : ℕ}

lemma factors_six (hg : 0 < g) (hu : g < 510510) : #g.primeFactors ≤ 6 := by
  let D := six ∪ g.primeFactors
  have hs : six ⊆ D := subset_union_left
  have hf : g.primeFactors ⊆ D := subset_union_right
  have hl (p : ℕ) (hp : p ∈ D \ six) : 17 ≤ p := by
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have hr := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_left hq)
    by_contra! h
    interval_cases p <;> first | exact hq (by decide) | exact (by revert hr;decide)
  have hh (p : ℕ) (hp : p ∈ D \ g.primeFactors) : p ≤ 17 := by
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have hr := (mem_union.mp hp).resolve_right hq
    simp only [six,mem_insert,mem_singleton] at hr
    omega
  by_contra! h
  have ht : #(D \ g.primeFactors) + 1 ≤ #(D \ six) := by
    have := card_le_card hf
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset hf,show #six = 6 by decide]
    omega
  have hs' : 17^(#(D \ six)) ≤ ∏ p ∈ D \ six, p := by
    rw [← prod_const]
    exact prod_le_prod hl
  have hf' : (∏ p ∈ D \ g.primeFactors, p) ≤ 17^(#(D \ g.primeFactors)) := by
    rw [← prod_const]
    exact prod_le_prod hh
  have h1 := Nat.pow_le_pow_right (by decide : 0 < (17:ℕ)) ht
  rw [pow_succ] at h1
  have h2 := Nat.mul_le_mul_right (∏ p ∈ six, p) (h1.trans hs')
  have h3 := Nat.mul_le_mul hf' (Nat.le_of_dvd hg g.prod_primeFactors_dvd)
  rw [prod_sdiff hs,show (∏ p ∈ six, p) = 30030 by decide] at h2
  rw [prod_sdiff hf] at h3
  have ht' := Nat.mul_lt_mul_of_pos_left hu (show 0 < (17:ℕ)^#(D \ g.primeFactors) by positivity)
  linarith only [h2,h3,ht']

lemma valid_count (hg : 0 < g) :
    #(valid b g) ≤ 2*#g.primeFactors := by
  let f := fun u : Mark ↦ (u.1,if u.2 = 1 then 1 else 0)
  have hm (u : Mark) (hu : u ∈ valid b g) :
      u.1 ∈ g.primeFactors ∧
        ((u.1 ∈ oddDivisors b ∧ (u.2=0 ∨ u.2=1)) ∨
          (u.1 ∉ oddDivisors b ∧ u.2=2)) := by
    obtain ⟨he,hd⟩ := mem_filter.mp hu
    rcases mem_union.mp he with h|h
    · obtain ⟨hp,hi⟩ := mem_product.mp h
      exact ⟨(Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).mem_primeFactors hd hg.ne',
        Or.inl ⟨hp,by simpa using hi⟩⟩
    · obtain ⟨hp,hi⟩ := mem_product.mp h
      rw [exceptional] at hp
      split_ifs at hp with h2 h3
      · have heq : u.1 = 2 := mem_singleton.mp hp
        exact ⟨(show u.1.Prime from heq.symm ▸ Nat.prime_two).mem_primeFactors hd hg.ne',
          Or.inr ⟨fun h ↦ (mem_erase.mp h).1 heq,mem_singleton.mp hi⟩⟩
      · exact (notMem_empty _ hp).elim
      · obtain ⟨h0,hp⟩ := mem_filter.mp hp
        have h1 := mem_range.mp h0
        exact ⟨hp.mem_primeFactors hd hg.ne',Or.inr ⟨fun h ↦
          h1.not_ge (Nat.minFac_le_of_dvd hp.two_le
            (Nat.mem_primeFactors.mp (mem_erase.mp h).2).2.1),mem_singleton.mp hi⟩⟩
  have h : #(valid b g) ≤ #(g.primeFactors ×ˢ ({0,1} : Finset ℕ)) := by
    apply card_le_card_of_injOn f
    · intro u hu
      exact mem_product.mpr ⟨(hm _ hu).1,by simp [f];tauto⟩
    · intro u hu v hv he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      have h := (hm _ hu).2
      have h' := (hm _ hv).2
      change u.1 = v.1 at h1
      rw [h1] at h
      exact Prod.ext h1 (by split_ifs at h2 <;> grind)
  rwa [card_product,show #({0,1} : Finset ℕ) = 2 by simp,mul_comm] at h

end Erdos272.Wu
