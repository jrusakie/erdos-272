import Solution.SlotPrimes
namespace Erdos272.Wu
open Finset
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}

lemma odd_cost (hg : 0 < g) (hp : p ∈ oddDivisors g) :
    #((occupied F x g).filter (fun b ↦ p ∈ oddDivisors b)) ≤ #(g/p).divisors := by
  have hd := (Nat.mem_primeFactors.mp (mem_erase.mp hp).2).2.1
  apply card_le_card_of_injOn (· / p)
  · intro b hb
    obtain ⟨hb,hp⟩ := mem_filter.mp hb
    have hu := (Nat.mem_primeFactors.mp (mem_erase.mp hp).2).2.1
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr
      (by rw [Nat.mul_div_cancel' hu];exact occupied_dvd hb), (pitch_pos hg hd).ne'⟩
  intro b hb c hc he
  have hu := (Nat.mem_primeFactors.mp (mem_erase.mp (mem_filter.mp hb).2).2).2.1
  have hv := (Nat.mem_primeFactors.mp (mem_erase.mp (mem_filter.mp hc).2).2).2.1
  exact (Nat.div_mul_cancel hu).symm.trans ((congrArg (·*p) he).trans (Nat.div_mul_cancel hv))

lemma odd_sum (hg : 0 < g) :
    ∑ b ∈ occupied F x g, #(oddDivisors b) ≤ ∑ p ∈ oddDivisors g, #(g/p).divisors := by
  have he (b : ℕ) (hb : b ∈ occupied F x g) : #(oddDivisors b) =
      ∑ p ∈ oddDivisors g, if p ∈ oddDivisors b then 1 else 0 := by
    have hi : oddDivisors b ⊆ oddDivisors g := by
      intro p hp
      obtain ⟨hn,hb'⟩ := mem_erase.mp hp
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hb'
      exact mem_erase.mpr ⟨hn,hp.mem_primeFactors (hd.trans (occupied_dvd hb)) hg.ne'⟩
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hi]
  rw [sum_congr rfl he,sum_comm]
  exact sum_le_sum (fun p hp ↦ by rw [← card_filter]; exact odd_cost hg hp)

theorem slots_scaled (hg : 0 < g) (ht : 1536*g ≤ 35*t^3) (hu : g < 30030) :
    (∑ b ∈ occupied F x g, #(valid b g)) ≤ 7*t := by
  have he := sum_le_sum (s:=occupied F x g) fun b _ ↦ count_extra b g
  rw [sum_add_distrib,← mul_sum] at he
  have h1 := (all_extra (F:=F) (x:=x) hg).trans (divisor_trans hg ht)
  have h2 := (odd_sum (F:=F) (x:=x) hg).trans (prime_total hg ht hu)
  omega

end Erdos272.Wu
