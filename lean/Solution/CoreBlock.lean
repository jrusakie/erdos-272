import Solution.CoreLine

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {n a b x y d e z k p i j : ℕ} {S T P Q U : Row}

def Block (P : Row) (d j a : ℕ) := ∀ i ≤ j+1, a+d*i ∈ P

lemma Block.initial (h : Block P d j a) : a ∈ P := by simpa using h 0 (Nat.zero_le _)

lemma in_gap (h : Line P d) (hx : x ∈ P) (hl : x < z) (hu : z < x+d) : z ∉ P := by
  intro hz
  obtain ⟨i,hi⟩ := Duel.displace (same_residue h hz hx) hl.le
  have he : 1 ≤ i := by
    by_contra! h
    rw [show i=0 by omega,mul_zero] at hi
    omega
  have := Nat.mul_le_mul_left d he
  rw [mul_one] at this
  omega

lemma Block.gap (h : Block P d j a) (hp : Line P d) (hs : P ⊆ S)
    (hj : #(S \ P) ≤ j) :
    ∃ i ≤ j, Next S (a+d*i) d := by
  by_contra! hn
  have he (i : ℕ) (hi : i ∈ range (j+1)) :
      ∃ z ∈ S, a+d*i < z ∧ z < a+d*i+d := by
    by_contra! h'
    have hle : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    have hne := h (i+1) (by omega)
    rw [Nat.mul_succ,← add_assoc] at hne
    exact hn i hle ⟨hs (h i (by omega)),hs hne,h'⟩
  choose! f hf using he
  have hl (i l : ℕ) (hi : i ∈ range (j+1)) (hl : l ∈ range (j+1))
      (hlt : i < l) : f i < f l := by
    have hu := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hu
    have := (hf _ hi).2.2
    have := (hf _ hl).2.1
    omega
  have hc : #(range (j+1)) ≤ #(S \ P) := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hz,h1,h2⟩ := hf i hi
      exact mem_sdiff.mpr ⟨hz,in_gap hp (h _ (mem_range.mp hi).le) h1 h2⟩
    · intro i hi l hL hu
      rcases lt_trichotomy i l with he|he|he
      · exact ((hl i l hi hL he).ne hu).elim
      · exact he
      · exact ((hl l i hL hi he).ne hu.symm).elim
  rw [card_range] at hc
  omega

lemma fixed_gap (hf : Good (S ∩ T)) (hd : 0 < d) (hs : Next S x d)
    (hx : x ∈ T) (hy : x+d ∈ T) : S ∩ T ⊆ axis S x d := by
  obtain ⟨u,ho,hp⟩ := Wu.ap_order hd hf (mem_inter.mpr ⟨hs.1,hx⟩)
    (mem_inter.mpr ⟨hs.2.1,hy⟩)
  have hc := ho.1.2 1 (Nat.pos_of_dvd_of_pos ho.1.1 hd)
  rw [mul_one] at hc
  have hu := Wu.pitch_pos hd ho.1.1
  have hl := hs.2.2 _ (mem_inter.mp hc).1 (by omega)
  rw [show d/u=d from le_antisymm (Nat.div_le_self _ _) (by omega)] at hp
  exact fun z hz ↦ mem_filter.mpr ⟨(mem_inter.mp hz).1,Wu.path_mono (hp z hz) inter_subset_left⟩

lemma Block.private_tag (h : Block P d j a) (h' : Block Q d j a) (hd : 0 < d)
    (hp : Line P d) (ht : Top S P) (hs : S ⊆ Icc 1 n) (hq : Q ⊆ T)
    (hj : #(S \ P) ≤ j) (hf : Good (S ∩ T)) : Disjoint (S \ P) T := by
  obtain ⟨i,hi,hg⟩ := h.gap hp ht.sub hj
  have hb := h (i+1) (by omega)
  have hb' := h' (i+1) (by omega)
  rw [Nat.mul_succ,← add_assoc] at hb hb'
  have hu := fixed_gap hf hd hg (hq (h' i (by omega))) (hq hb')
  rw [← ht.axis_eq hs hp hd (h i (by omega)) hb] at hu
  apply disjoint_left.mpr
  intro z hz hzt
  exact (mem_sdiff.mp hz).2 (hu (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hzt⟩))

end Erdos272.Core
