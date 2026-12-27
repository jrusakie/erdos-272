import Solution.SlotSharp
import Solution.NestedRich
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}

lemma scaled_gap (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hg : 0 < g) (hc : ∀ S ∈ F, x ∈ S ∧ x+g ∈ S) (hu : n < 30030) (ht : 8000 ≤ n) (q : ℕ) :
    ∑ S ∈ F, toll q S ≤ n+q*(n/18) := by
  rcases F.eq_empty_or_nonempty with h|⟨U,hU⟩
  · simp [h]
  have hl : g ≤ n := by
    have := (mem_Icc.mp (board_sub hf _ hU (hc U hU).2)).2
    omega
  have hm := slots_eighteen (F:=F) (x:=x) hg hl ht hu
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

lemma scaled_pair (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hxy : x ≠ y) (hc : ∀ S ∈ F, x ∈ S ∧ y ∈ S) (hu : n < 30030) (ht : 8000 ≤ n) (q : ℕ) :
    ∑ S ∈ F, toll q S ≤ n+q*(n/18) := by
  rcases lt_or_gt_of_ne hxy with h|h
  · apply scaled_gap hf hn (by omega : 0 < y-x) (x:=x) _ hu ht q
    simpa [Nat.add_sub_of_le h.le] using hc
  · apply scaled_gap hf hn (by omega : 0 < x-y) (x:=y) _ hu ht q
    intro S hs
    rw [Nat.add_sub_of_le h.le]
    exact (hc S hs).symm


lemma scaled_repeat (hf : IsArithInterSet n F) (hm : Meets F)
    (hA : A ⊆ F) (hn : ∀ S ∈ A, ¬ Good S)
    (hw : Witnesses F n r) (hS : S ∈ F) (hs : #S ≤ r)
    (hu : n < 30030) (ht : 8000 ≤ n) (q : ℕ) :
    paid q A ≤ r^2*(n+q*(n/18)) := by
  have he (x : ℕ) (hx : x ∈ S) : paid q (Through A x) ≤ r*(n+q*(n/18)) := by
    obtain ⟨T,hT,hl⟩ := hw _ (board_sub hf _ hS hx)
    have hc : Covers (Through A x) T := fun _ h ↦
      hm _ (hA (through_sub A x h)) _ (omit_sub F x hT)
    apply (from_cover hc q).trans
    have hh (y : ℕ) (hy : y ∈ T) : paid q (Through (Through A x) y) ≤ n+q*(n/18) := by
      let B := Through (Through A x) y
      have hb : B ⊆ A := (through_sub _ _).trans (through_sub _ _)
      have hp : ∀ U ∈ B, x ∈ U ∧ y ∈ U :=
        fun _ h ↦ ⟨(mem_filter.mp (through_sub _ _ h)).2,(mem_filter.mp h).2⟩
      have hd : x ≠ y := fun e ↦ (mem_filter.mp hT).2 (e.symm ▸ hy)
      exact scaled_pair (legal_sub hf (hb.trans hA)) (fun _ h ↦ hn _ (hb h)) hd hp hu ht _
    have hb := sum_le_sum hh
    rw [sum_const,smul_eq_mul] at hb
    exact hb.trans (Nat.mul_le_mul_right _ hl)
  have hc : Covers A S := fun _ h ↦ hm _ (hA h) _ hS
  have hh := sum_le_sum he
  rw [sum_const,smul_eq_mul] at hh
  rw [pow_two,mul_assoc]
  exact ((from_cover hc q).trans hh).trans (Nat.mul_le_mul_right _ hs)


end Erdos272.Integral

