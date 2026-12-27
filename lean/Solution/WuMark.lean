import Solution.WuSelect

namespace Erdos272.Wu
open Finset Erdos272.Star

variable {F : Family} {x g z w r s b c u t p i j : ℕ} {S T : Row}

def side (x z : ℕ) := if z < x then 0 else 1

lemma common_run (h : path x g S z) (h' : path x g T w)
    (hz : z ≠ x) (hw : w ≠ x) (he : side x z = side x w) : z ∈ T ∨ w ∈ S := by
  unfold side at he
  rcases h with ⟨i,hi,hu⟩|⟨i,hi,hu⟩ <;> rcases h' with ⟨j,hj,hv⟩|⟨j,hj,hv⟩
  · rcases le_total i j with hl|hl
    · exact Or.inl (by rw [show z=x-g*i by omega];exact hv i hl)
    · exact Or.inr (by rw [show w=x-g*j by omega];exact hu j hl)
  · split_ifs at he <;> omega
  · split_ifs at he <;> omega
  · rcases le_total i j with hl|hl
    · exact Or.inl (hi ▸ hv i hl)
    · exact Or.inr (hj ▸ hu j hl)

structure Repeated (F : Family) (x g : ℕ) (S : Row) (u p z : ℕ) : Prop where
  hp : p ∈ oddDivisors (u*p)
  hl : u < u*p
  hn : z ≠ x
  onGrid : path x (g/u) S z
  complete : Layer x g S (u*p)
  maximal : ∀ T ∈ F, S ≠ T → Layer x g T (u*p) → z ∉ T

lemma mk_repeated (hg : 0 < g) (ho : Principal x g S r) (hz : z ≠ x)
    (hp : p ∈ oddDivisors (u*p)) (hd : u*p ∣ r) (hu : u < u*p)
    (hv : valTwo r ≤ valTwo u) (hon : path x (g/u) S z)
    (hm : ∀ t, Bid F x g S z r t → t ≤ u) : Repeated F x g S u p z := by
  refine ⟨hp,hu,hz,hon,ho.1.down hg hd,?_⟩
  intro T ht hne hl hzt
  have he := val_le (dvd_mul_right u p) (show 0 < u*p by omega)
  exact hu.not_ge (hm _ ⟨hd,hv.trans he,T,ht,hne,hzt,hl⟩)

def bank (c : ℕ) := if c = 3 then 2 else c

lemma bank_inj (hc : 2 < c) (hb : 2 < b) (he : bank c = bank b) : c = b := by
  unfold bank at he
  split_ifs at he <;> omega

lemma Gap.three (h : Gap x g S p c j) : 2 < c :=
  lt_of_lt_of_le (lt_of_le_of_lt h.hp.two_le h.hsmall) (Nat.minFac_le (by have := h.hc;omega))

lemma Gap.pay (h : Gap x g S p c j) (hg : 0 < g) :
    1 < bank c ∧ Layer x g S (bank c) ∧ (p,2) ∈ slots (bank c) := by
  have hc := h.three
  by_cases h3 : c = 3
  · have hp := h.hp.two_le
    have hu := h.hsmall.trans_le (Nat.minFac_le (show 0 < c by omega))
    have he : p=2 := by omega
    rw [bank,ite_eq_left h3,← he]
    refine ⟨hp,h.power.down hg (dvd_pow_self _ h.hj.ne'),?_⟩
    rw [he]
    exact mem_union.mpr (.inr (by simp [exceptional]))
  · rw [bank,ite_eq_right h3]
    refine ⟨h.hc,h.grid,mem_union.mpr (.inr (mem_product.mpr ⟨?_,mem_singleton_self _⟩))⟩
    rw [exceptional,ite_eq_right (show c ≠ 2 by omega),ite_eq_right h3]
    exact mem_filter.mpr ⟨mem_range.mpr h.hsmall,h.hp⟩

def Cost (F : Family) (x g : ℕ) (S : Row) (b p i : ℕ) : Prop :=
  (i=2 ∧ ∃ c j, b=bank c ∧ Gap x g S p c j) ∨
  (∃ u z, b=u*p ∧ i=side x z ∧ Repeated F x g S u p z)

lemma Cost.pay (h : Cost F x g S b p i) (hg : 0 < g) :
    1 < b ∧ Layer x g S b ∧ (p,i) ∈ slots b := by
  rcases h with ⟨rfl,c,j,rfl,h⟩ | ⟨u,z,rfl,rfl,h⟩
  · exact h.pay hg
  · have ht := Nat.le_of_mem_primeFactors (mem_erase.mp h.hp).2
    have hp := (Nat.prime_of_mem_primeFactors (mem_erase.mp h.hp).2).two_le
    exact ⟨by omega,h.complete,mem_union.mpr (.inl
      (mem_product.mpr ⟨h.hp,by unfold side;split_ifs <;> simp⟩))⟩

lemma cost_unique (hg : 0 < g) (hs : S ∈ F) (ht : T ∈ F) (hne : S ≠ T)
    (hgood : Good (S ∩ T)) (h : Cost F x g S b p i) (h' : Cost F x g T b p i) : False := by
  rcases h with ⟨rfl,c,j,rfl,h⟩ | ⟨u,z,rfl,rfl,h⟩
  · rcases h' with ⟨_,d,k,e,h'⟩ | ⟨_,w,_,e,_⟩
    · have he := bank_inj h.three h'.three e
      subst d
      exact gap_unique h h' hg hgood
    · unfold side at e
      split_ifs at e; omega
  · rcases h' with ⟨e,_⟩ | ⟨t,w,e,he,h'⟩
    · unfold side at e
      split_ifs at e; omega
    · have hp := Nat.pos_of_mem_primeFactors (mem_erase.mp h.hp).2
      have et := Nat.eq_of_mul_eq_mul_right hp e
      subst t
      rcases common_run h.onGrid h'.onGrid h.hn h'.hn he with hz|hw
      · exact h.maximal T ht hne h'.complete hz
      · exact h'.maximal S hs hne.symm h.complete hw

end Erdos272.Wu
