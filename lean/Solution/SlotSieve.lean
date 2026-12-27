import Solution.TollCeiling
namespace Erdos272.Wu
open Finset
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}

def usedExtra (g b : ℕ) := (exceptional b).filter (· ∣ g)

lemma count_extra (b g : ℕ) : #(valid b g) ≤ 2*#(oddDivisors b)+#(usedExtra g b) := by
  have he : valid b g ⊆ (oddDivisors b ×ˢ ({0,1} : Finset ℕ)) ∪
      (usedExtra g b ×ˢ ({2} : Finset ℕ)) := by
    intro u hu
    obtain ⟨hu,hd⟩ := mem_filter.mp hu
    rcases mem_union.mp hu with h|h
    · exact mem_union.mpr (Or.inl h)
    obtain ⟨hh,ht⟩ := mem_product.mp h
    exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨hh,hd⟩,ht⟩))
  apply (card_le_card he).trans
  apply (card_union_le _ _).trans
  rw [card_product,card_product,show #({0,1} : Finset ℕ) = 2 by simp,
    card_singleton,mul_one,mul_comm]

lemma prime_least (hp : p.Prime) (hb : 1 < b) (hu : p < b.minFac) :
    (p*b).minFac = p := by
  have ht := hp.two_le
  have hm := Nat.mul_le_mul_right b ht
  have ha := Nat.minFac_prime (show p*b ≠ 1 by omega)
  rcases ha.dvd_mul.mp (Nat.minFac_dvd (p*b)) with h|h
  · exact (Nat.dvd_prime hp).mp h |>.resolve_left ha.ne_one
  have := Nat.minFac_le_of_dvd ha.two_le h
  have := Nat.minFac_le_of_dvd ht (dvd_mul_right p b)
  omega

def privateSlot (b p : ℕ) := if b=2 then 1 else p*b

lemma private_info (hb : 1 < b) (hd : b ∣ g) (h : p ∈ usedExtra g b) :
    privateSlot b p ∣ g ∧
    ((b=2 ∧ p=2 ∧ privateSlot b p = 1) ∨
     (p.Prime ∧ (privateSlot b p).minFac = p ∧ 1 < privateSlot b p ∧ privateSlot b p = p*b)) := by
  obtain ⟨hi,hp⟩ := mem_filter.mp h
  unfold exceptional at hi
  split_ifs at hi with h2 h3
  · exact ⟨by simp [privateSlot,h2],Or.inl ⟨h2,mem_singleton.mp hi,by simp [privateSlot,h2]⟩⟩
  · exact (notMem_empty _ hi).elim
  obtain ⟨hu,ht⟩ := mem_filter.mp hi
  have hs := mem_range.mp hu
  have hh := ht.coprime_iff_not_dvd.mpr (show ¬ p ∣ b from
    fun h ↦ hs.not_ge (Nat.minFac_le_of_dvd ht.two_le h))
  rw [privateSlot,ite_eq_right h2]
  have := Nat.mul_le_mul_right b ht.two_le
  exact ⟨hh.mul_dvd_of_dvd_of_dvd hp hd,
    Or.inr ⟨ht,prime_least ht hb hs,by omega,rfl⟩⟩

lemma all_extra (hg : 0 < g) :
    ∑ b ∈ occupied F x g, #(usedExtra g b) ≤ #g.divisors := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun u ↦ privateSlot u.1 u.2)
  · intro u hu
    obtain ⟨hh,ht⟩ := mem_sigma.mp hu
    exact Nat.mem_divisors.mpr
      ⟨(private_info (in_occupied hh).1 (occupied_dvd hh) ht).1,hg.ne'⟩
  rintro ⟨b,p⟩ hb ⟨c,r⟩ hc he
  change privateSlot b p = privateSlot c r at he
  obtain ⟨hh,ht⟩ := mem_sigma.mp hb
  obtain ⟨hi,hl⟩ := mem_sigma.mp hc
  have hu := (private_info (in_occupied hh).1 (occupied_dvd hh) ht).2
  have hv := (private_info (in_occupied hi).1 (occupied_dvd hi) hl).2
  dsimp only at hu hv
  rcases hu with ⟨rfl,rfl,hu⟩|⟨hp,hm,hu,heq⟩ <;>
    rcases hv with ⟨rfl,rfl,hv⟩|⟨hr,hn,hv,heq'⟩
  · rfl
  · omega
  · omega
  · have hh : p=r := hm.symm.trans ((congrArg Nat.minFac he).trans hn)
    subst r
    have := Nat.eq_of_mul_eq_mul_left hp.pos (heq.symm.trans (he.trans heq'))
    subst c
    rfl

end Erdos272.Wu
