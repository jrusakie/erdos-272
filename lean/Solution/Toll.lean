import Solution.CorePeak
import Solution.FaultFloor
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}

noncomputable def toll (q : ℕ) (S : Row) :=
  1 + #((segment q).filter fun i ↦ ¬Almost S i)

lemma toll_max (q : ℕ) (S : Row) : toll q S ≤ q+1 := by
  have hh := card_le_card (show (segment q).filter (fun i ↦ ¬Almost S i) ⊆ segment q from
    filter_subset _ _)
  rw [segment_card] at hh
  unfold toll
  omega

lemma toll_min (q : ℕ) (hn : ¬ Good S) (hp : P ⊆ S) (hg : Good P) :
    toll q S ≤ #(S \ P) := by
  have hpos : 1 ≤ #(S \ P) := by
    by_contra! h
    have := eq_of_subset_of_card_le hp (by rw [card_sdiff_of_subset hp] at h;omega)
    exact hn (this ▸ hg)
  have he : (segment q).filter (fun i ↦ ¬Almost S i) ⊆ segment (#(S \ P)-1) := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_filter.mp hi
    have := (mem_Icc.mp hl).1
    have h : i < #(S \ P) := by
      by_contra! h'
      exact hu ⟨P,hp,hg,h'⟩
    exact mem_Icc.mpr ⟨this,by omega⟩
  have hc := (card_le_card he).trans (segment_card _).le
  unfold toll
  omega

lemma toll_eq (q : ℕ) (F : Family) :
    (∑ S ∈ F, toll q S) + (∑ i ∈ segment q, #(F.filter fun S ↦ Almost S i)) =
      (q+1)*#F := by
  have he (S : Row) : toll q S + #((segment q).filter fun i ↦ Almost S i) = q+1 := by
    have := card_filter_add_card_filter_not (s:=segment q) (Almost S)
    rw [segment_card] at this
    unfold toll
    rw [add_assoc,add_comm 1,add_comm _ (#((segment q).filter fun i ↦ Almost S i))]
    exact congrArg (· + 1) this
  have hv : (∑ i ∈ segment q, #(F.filter fun S ↦ Almost S i)) =
      ∑ S ∈ F, #((segment q).filter fun i ↦ Almost S i) := by
    simp only [card_filter]
    exact sum_comm
  rw [hv,← sum_add_distrib]
  simp_rw [he]
  rw [sum_const,smul_eq_mul,mul_comm]

lemma charge_gap (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hg : 0 < g) (hc : ∀ S ∈ F, x ∈ S ∧ x+g ∈ S) (hu : n < 510510) (q : ℕ) :
    ∑ S ∈ F, toll q S ≤ n+12*q*#g.divisors := by
  rcases F.eq_empty_or_nonempty with h|⟨U,hU⟩
  · simp [h]
  have hl : g ≤ n := by
    have := (mem_Icc.mp (board_sub hf _ hU (hc U hU).2)).2
    omega
  have hm : ∑ b ∈ occupied F x g, #(valid b g) ≤ 12*#g.divisors := by
    have hh (b : ℕ) : #(valid b g) ≤ 12 :=
      (valid_count hg).trans (Nat.mul_le_mul_left 2 (factors_six hg (by omega)))
    have hh' := sum_le_sum (s:=occupied F x g) (fun b _ ↦ hh b)
    rw [sum_const,smul_eq_mul,mul_comm] at hh'
    exact hh'.trans (Nat.mul_le_mul_left 12 (card_le_card (filter_subset _ _)))
  have he : ∑ b ∈ occupied F x g, #(valid b g) ≤ ∑ b ∈ occupied F x g, b.totient := by
    exact sum_le_sum (fun b hb ↦ (card_le_card (show valid b g ⊆ slots b from
      filter_subset _ _)).trans (slots_card (in_occupied hb).1))
  have hfar (S : Row) (hs : S ∈ F) (r : ℕ) (h : Principal x g S r) :
      toll q S ≤ #(loose S x (g/r)) := by
    have hpos := Nat.pos_of_dvd_of_pos h.1.1 hg
    have hnext : x+g/r ∈ S := by simpa using h.1.2 1 hpos
    have hgood := axis_good (pitch_pos hg h.1.1) (board_sub hf _ hs) (hc _ hs).1 hnext
    exact toll_min q (hn _ hs) (axis_sub _ _ _) hgood
  have hy := weighted_layers (q:=q+1) (w:=toll q) hf hg
    (fun S hs ↦ layer_one (hc _ hs).1 (hc _ hs).2) (board_sub hf)
    (fun _ _ ↦ toll_max _ _) hfar
  rw [← mul_sum] at hy
  have hv := card_le_card (show Icc 1 n \ {x,x+g} ⊆ Icc 1 n from sdiff_subset)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hv
  linarith only [hy,hv,he,Nat.mul_le_mul_left q hm]

lemma charge_pair (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hxy : x ≠ y) (hc : ∀ S ∈ F, x ∈ S ∧ y ∈ S) (hu : n < 510510) (q : ℕ) :
    ∑ S ∈ F, toll q S ≤ n+12*q*#(Nat.dist x y).divisors := by
  unfold Nat.dist
  rcases lt_or_gt_of_ne hxy with h|h
  · rw [Nat.sub_eq_zero_of_le h.le,zero_add]
    apply charge_gap hf hn (by omega : 0 < y-x) (x:=x) _ hu q
    simpa [Nat.add_sub_of_le h.le] using hc
  · rw [Nat.sub_eq_zero_of_le h.le,add_zero]
    apply charge_gap hf hn (by omega : 0 < x-y) (x:=y) _ hu q
    intro S hs
    rw [Nat.add_sub_of_le h.le]
    exact (hc S hs).symm

end Erdos272.Integral

