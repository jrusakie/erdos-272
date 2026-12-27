import Solution.LeafLoss
namespace Erdos272.Cross.Solver
open Finset Balance Erdos272.Star
variable {L R D m s Z u N n e d r lo hi t l a b k : ℕ}

def savings (n l k r e lo : ℕ) :=
  if e=0 then 0 else
    pairs (max (l/e+(n-k)/e) ((n+1)/e-1)) - (r/e-(lo+e-1)/e)^2/4

lemma savings_le (h : Mode (L+R) D m s e) (hn : n ≤ L+R) (hl : l ≤ L)
    (hk : L ≤ k) (hr : R ≤ r) (hu : lo ≤ D) :
    savings n l k r e lo ≤ hold L R D m := by
  by_cases he : e=0
  · simp [savings,he]
  obtain ⟨eq,h2⟩ := h.active.resolve_left he
  subst m
  have hp := Nat.pos_of_ne_zero he
  have h1 : (n+1)/e-1 ≤ L/e+R/e := by
    have hh : (n+1)/e < L/e+R/e+2 := by
      rw [Nat.div_lt_iff_lt_mul hp,mul_comm,mul_add,mul_add,mul_two]
      have hL := Nat.lt_mul_div_succ L hp
      have hR := Nat.lt_mul_div_succ R hp
      rw [mul_add,mul_one] at hL hR
      omega
    exact Nat.sub_le_iff_le_add.mpr (Nat.le_of_lt_succ hh)
  have hb : (lo+e-1)/e ≤ D/e := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_eq_add_one,mul_comm,mul_add,mul_one,Nat.mul_div_cancel' (h.known he).2.1]
    omega
  have ha := Nat.div_le_div_right (c:=e) hr
  rw [savings,hold,ite_eq_right he,ite_eq_right h2.not_gt,pair_eq]
  exact tsub_le_tsub (Nat.choose_le_choose 2 (max_le
    (Nat.add_le_add (Nat.div_le_div_right hl) (Nat.div_le_div_right (by omega))) h1))
    (Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) _))

lemma fees_above (a e l r n : ℕ) :
    ∑ d ∈ segment n, levy a e l r d ≤ fees a e l r := by
  rcases le_total r n with h|h
  · exact (fees_eq h).le
  rw [fees,total_segment]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Nat.zero_le _)
  intro d hd
  simp only [segment,mem_Icc] at hd ⊢
  omega

lemma gain_le (h : Mode N D m s e) (hh : D ≤ hi) : dividend hi e ≤ dividend D m := by
  have ht := h.active
  unfold dividend
  split_ifs <;> omega

theorem estimate (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hn : n ≤ L+R) (hl : l ≤ L) (hk : L ≤ k) (hr : R ≤ r)
    (ht : s ≤ t) (hd : lo ≤ D) (hh : D ≤ hi) (hw : weight a) :
    60*(n/4+dividend hi e) + a*loss n l t + (60-2*a)*savings n l k r e lo <
      60*Z + a*Scale.exceptionCount k r + fees a e k r := by
  have ha := light hw
  have hz := c.price a (60-2*a) (by omega) _ (levy_charge hw hk hr h.active)
  rw [show 2*a+(60-2*a)=60 by omega] at hz
  have h1 := gain_le h hh
  have h2 := savings_le h hn hl hk hr hd
  have h3 := loss_mono hn hl ((by decide : 1 ≤ 3).trans c.triple) ht
  have h4 := loss_eq (L+R) L ((by decide : 1 ≤ 3).trans c.triple)
  rw [pair_eq,Nat.add_sub_cancel_left] at h4
  have h5 := errors_mono hk hr
  have h6 := fees_above a e k r (L+R+1)
  have he := Nat.mul_le_mul_left (60-2*a) h2
  rw [Nat.mul_add a] at hz
  rw [← h4,mul_add a] at hz
  linarith only [hz,Nat.div_le_div_right (c:=4) hn,h1,he,h6,Nat.mul_le_mul_left a h5,Nat.mul_le_mul_left a h3]

end Erdos272.Cross.Solver
