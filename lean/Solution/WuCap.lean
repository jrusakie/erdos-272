import Solution.Genuine
import Mathlib.Data.Nat.Totient

/- Counting the slots in an interior layer, after Peihan Wu and
   the proof of the sparse bound in O'Keefe, Grids and their orders. -/
namespace Erdos272.Wu
open Finset

def oddDivisors (b : ℕ) := b.primeFactors.erase 2
def earlier (b : ℕ) := (range b.minFac).filter Nat.Prime
def fee (b : ℕ) :=
  if b = 2 then 1 else if b = 3 then 0 else #(earlier b)

variable {b p : ℕ}

lemma factors_low (hb : b ≠ 0) : (∏ p ∈ b.primeFactors, (p-1)) ≤ b.totient := by
  rw [Nat.totient_eq_prod_factorization hb,Finsupp.prod,Nat.support_factorization]
  apply prod_le_prod
  intro p hp
  have ht := (Nat.prime_of_mem_primeFactors hp).pos
  exact Nat.le_mul_of_pos_left _ (pow_pos ht _)

lemma small_power (j : ℕ) : 2*j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos j with h|h
    · subst j; decide
    · omega

lemma many_factors (hb : 1 < b) : 2*#(oddDivisors b) ≤ b.totient := by
  apply (small_power _).trans
  apply le_trans _ (factors_low (by omega))
  let f := fun q : ℕ ↦ if q = 2 then 1 else 2
  calc
    _ = ∏ q ∈ b.primeFactors, f q := by
      by_cases h : 2 ∈ b.primeFactors
      · rw [← mul_prod_erase _ _ h,show f 2 = 1 by simp [f],one_mul]
        have he : ∀ q ∈ oddDivisors b, f q = 2 :=
          fun _ hq ↦ ite_eq_right (mem_erase.mp hq).1
        unfold oddDivisors at he ⊢
        rw [prod_congr rfl he]
        simp
      · have he : ∀ q ∈ b.primeFactors, f q = 2 := by
          intro q hq
          simp [f,show q ≠ 2 from fun e ↦ h (e ▸ hq)]
        rw [prod_congr rfl he,oddDivisors,erase_eq_of_notMem h]
        simp
    _ ≤ _ := by
      apply prod_le_prod
      intro q hq
      have h := (Nat.prime_of_mem_primeFactors hq).two_le
      unfold f
      split_ifs <;> omega

lemma earlier_low (b : ℕ) : #(earlier b) ≤ b.minFac - 2 := by
  have he : earlier b ⊆ Ico 2 b.minFac := by
    intro x hx
    obtain ⟨hl,hp⟩ := mem_filter.mp hx
    exact mem_Ico.mpr ⟨hp.two_le,mem_range.mp hl⟩
  simpa using card_le_card he

lemma earlier_high (hb : 5 ≤ b.minFac) : #(earlier b) ≤ b.minFac - 3 := by
  have hx : 4 ∈ Ico 2 b.minFac := mem_Ico.mpr ⟨by decide,hb⟩
  have he : earlier b ⊆ (Ico 2 b.minFac).erase 4 := by
    intro x hx
    obtain ⟨hl,hp⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun h ↦ (show ¬Nat.Prime 4 by decide) (h ▸ hp),
      mem_Ico.mpr ⟨hp.two_le,mem_range.mp hl⟩⟩
  have := card_le_card he
  rw [card_erase_of_mem hx,Nat.card_Ico] at this
  omega

lemma many_odd (hb : 1 < b) (hodd : ¬ 2 ∣ b) (hj : 2 ≤ #(oddDivisors b)) :
    2*#(oddDivisors b) + #(earlier b) ≤ b.totient := by
  have hne : 2 ∉ b.primeFactors := fun h ↦ hodd (Nat.mem_primeFactors.mp h).2.1
  have he : oddDivisors b = b.primeFactors := erase_eq_of_notMem hne
  rw [he] at hj ⊢
  let m := b.minFac
  have hp := Nat.minFac_prime (show b ≠ 1 by omega)
  have hm : m ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd b,by omega⟩
  have h3 : 3 ≤ m := by have := hp.two_le; have : m ≠ 2 := fun h ↦ hne (h ▸ hm); unfold m at *; omega
  have hu : 4^(#b.primeFactors-1) ≤ ∏ p ∈ b.primeFactors.erase m, (p-1) := by
    rw [← card_erase_of_mem hm,← prod_const]
    apply prod_le_prod
    intro p h
    obtain ⟨hne',hp'⟩ := mem_erase.mp h
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp'
    have hmp : m ≤ p := Nat.minFac_le_of_dvd hprime.two_le hd
    have h4 : p ≠ 4 := fun e ↦ (show ¬Nat.Prime 4 by decide) (e ▸ hprime)
    omega
  have hy : 2*#b.primeFactors ≤ 4^(#b.primeFactors-1) := by
    have ht := small_power (#b.primeFactors-1)
    rw [show (4:ℕ)=2^2 by decide,pow_right_comm]
    have hj' : 2 ≤ 2^(#b.primeFactors-1) := by omega
    nlinarith only [ht,hj,hj',show #b.primeFactors-1+1 = #b.primeFactors by omega]
  apply le_trans _ (factors_low (by omega))
  rw [← mul_prod_erase _ _ hm]
  apply le_trans _ (Nat.mul_le_mul_left (m-1) (hy.trans hu))
  have hl : #(earlier b) ≤ m - 2 := earlier_low _
  nlinarith only [hl,hj,h3,show m-1+1=m by omega,show m-2+2=m by omega]

lemma capacity (hb : 1 < b) :
    2 * #(oddDivisors b) + fee b ≤ b.totient := by
  by_cases h2 : b = 2
  · subst b; simp [oddDivisors,Nat.prime_two.primeFactors,fee,Nat.totient_prime Nat.prime_two]
  by_cases h3 : b = 3
  · subst b; simpa [fee] using many_factors hb
  rw [fee,ite_eq_right h2,ite_eq_right h3]
  by_cases h : 2 ∣ b
  · have he := earlier_low b
    rw [(Nat.minFac_eq_two_iff b).mpr h] at he
    have := many_factors hb
    omega
  by_cases hj : 2 ≤ #(oddDivisors b)
  · exact many_odd hb h hj
  have hp := Nat.minFac_prime (show b ≠ 1 by omega)
  have he := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < b))
    (Nat.totient_dvd_of_dvd (Nat.minFac_dvd b))
  have ht := he
  rw [Nat.totient_prime hp] at he
  by_cases hm : 5 ≤ b.minFac
  · have := earlier_high hm
    omega
  have hl : b.minFac = 3 := by
    have := hp.two_le
    have hc := mt (Nat.minFac_eq_two_iff b).mp h
    have h4 : b.minFac ≠ 4 := fun e ↦ (show ¬Nat.Prime 4 by decide) (e ▸ hp)
    omega
  have hn : b.minFac.totient ≠ b.totient := by
    intro heq
    have hq := Nat.eq_or_eq_of_totient_eq_totient (Nat.minFac_dvd b) heq
    omega
  rw [Nat.totient_prime hp] at hn
  have := earlier_low b
  omega

end Erdos272.Wu
