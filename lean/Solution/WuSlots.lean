import Solution.WuCap
import Mathlib.Data.Fintype.EquivFin

namespace Erdos272.Wu
open Finset

abbrev Mark := ℕ × ℕ
def exceptional (b : ℕ) : Finset ℕ :=
  if b = 2 then {2} else if b = 3 then ∅ else earlier b

def slots (b : ℕ) : Finset Mark :=
  (oddDivisors b ×ˢ {0,1}) ∪ (exceptional b ×ˢ {2})

def reduced (b : ℕ) := (range b).filter b.Coprime

variable {b c g x : ℕ} {u v : Mark}

lemma slots_card (hb : 1 < b) : #(slots b) ≤ #(reduced b) := by
  have he : #(exceptional b) = fee b := by
    unfold exceptional fee
    split_ifs <;> simp
  apply (card_union_le _ _).trans
  rw [card_product,card_product,he,card_singleton,mul_one,
    show #({0,1} : Finset ℕ) = 2 by simp,mul_comm]
  exact capacity hb

noncomputable def indexMap (b : ℕ) (hb : 1 < b) : ↥(slots b) ↪ ↥(reduced b) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe]
    exact slots_card hb))

noncomputable def idx (b : ℕ) (u : Mark) :=
  if h : 1 < b ∧ u ∈ slots b then (indexMap b h.1 ⟨u,h.2⟩).val else 0

lemma idx_mem (hb : 1 < b) (hu : u ∈ slots b) :
    0 < idx b u ∧ idx b u < b ∧ b.Coprime (idx b u) := by
  have hh : idx b u ∈ reduced b := by
    rw [idx,dite_eq_left ⟨hb,hu⟩]
    exact (indexMap b hb ⟨u,hu⟩).property
  have hl := mem_range.mp (mem_filter.mp hh).1
  have hc := (mem_filter.mp hh).2
  refine ⟨?_,hl,hc⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,Nat.coprime_zero_right] at hc
  omega

lemma idx_inj (hb : 1 < b) (hu : u ∈ slots b) (hv : v ∈ slots b)
    (he : idx b u = idx b v) : u=v := by
  rw [idx,idx,dite_eq_left ⟨hb,hu⟩,dite_eq_left ⟨hb,hv⟩] at he
  exact congrArg Subtype.val ((indexMap b hb).injective (Subtype.ext he))

lemma pitch_pos (hg : 0 < g) (hd : b ∣ g) : 0 < g / b :=
  Nat.div_pos (Nat.le_of_dvd hg hd) (Nat.pos_of_dvd_of_pos hd hg)

lemma reduced_denom (hg : 0 < g) (hd : b ∣ g) (hb : 1 < b) (hu : u ∈ slots b) :
    g / Nat.gcd g (g / b * idx b u) = b := by
  have hc := (idx_mem hb hu).2.2
  have he := Nat.gcd_mul_left (g/b) b (idx b u)
  rw [Nat.div_mul_cancel hd,hc.gcd_eq_one,mul_one] at he
  rw [he,Nat.div_div_self hd hg.ne']

lemma point_inj (hg : 0 < g) (hd : b ∣ g) (hd' : c ∣ g) (hb : 1 < b) (hc : 1 < c)
    (hu : u ∈ slots b) (hv : v ∈ slots c)
    (he : x+g/b*idx b u = x+g/c*idx c v) : b=c ∧ u=v := by
  have h := Nat.add_left_cancel he
  have e : b=c := by
    have ht := reduced_denom hg hd hb hu
    rw [h,reduced_denom hg hd' hc hv] at ht
    exact ht.symm
  subst c
  exact ⟨rfl,idx_inj hb hu hv (Nat.eq_of_mul_eq_mul_left (pitch_pos hg hd) h)⟩

end Erdos272.Wu
