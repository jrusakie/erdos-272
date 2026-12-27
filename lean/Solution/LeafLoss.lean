import Solution.LeafMode
namespace Erdos272.Cross.Solver
open Finset Balance
variable {L R D m s Z u N n e d r lo hi t l : ℕ}

def pairs (v : ℕ) := v*(v-1)/2
def loss (n l t : ℕ) := pairs (n-t) - (n-l+1-2*t)^2/4

lemma pair_eq (v : ℕ) : pairs v = v.choose 2 := (Nat.choose_two_right v).symm

lemma pair_after (v : ℕ) : pairs (v+1) = pairs v + v := by
  rw [pair_eq,pair_eq,Nat.choose_succ_succ,Nat.choose_one_right,add_comm v]

lemma cost_center (v : ℕ) : v^2/4 ≤ pairs v := by
  cases v with
  | zero => decide
  | succ v =>
    cases v with
    | zero => decide
    | succ v =>
      have h : (v+1+1)^2 ≤ 2*((v+1+1)*(v+1)) := by
        linarith only [Nat.zero_le v,Nat.zero_le (v^2)]
      unfold pairs
      rw [Nat.add_sub_cancel]
      omega

lemma loss_eq (n l : ℕ) (hs : 1 ≤ s) :
    loss n l s + (n-l+1-2*s)^2/4 = pairs (n-s) := by
  have he := Nat.pow_le_pow_left (show n-l+1-2*s ≤ n-s by omega) 2
  exact Nat.sub_add_cancel ((Nat.div_le_div_right he).trans (cost_center _))

lemma square_after (v : ℕ) : (v+1)^2/4 ≤ v^2/4 + v := by
  rcases Nat.eq_zero_or_pos v with rfl|h
  · decide
  rw [show (v+1)^2=v^2+2*v+1 by ring]
  omega

lemma loss_inc (n l : ℕ) (hs : 1 ≤ s) : loss n l s ≤ loss (n+1) l s := by
  by_cases hh : n < s
  · simp [loss,show n-s=0 by omega,pairs]
  have h1 := Nat.pow_le_pow_left (show n+1-l+1-2*s ≤ n-l+1-2*s+1 by omega) 2
  have h2 := square_after (n-l+1-2*s)
  have he := pair_after (n-s)
  rw [show n-s+1=n+1-s by omega] at he
  have hv := (Nat.div_le_div_right (c:=4) h1).trans
    (h2.trans (Nat.add_le_add_left (show n-l+1-2*s ≤ n-s by omega) _))
  linarith only [hv,he,loss_eq n l hs,loss_eq (n+1) l hs]

lemma loss_dec (n l : ℕ) (hs : 1 ≤ s) : loss n l (s+1) ≤ loss n l s := by
  by_cases hh : n ≤ s
  · simp [loss,show n-(s+1)=0 by omega,pairs]
  have h1 := drop_square (n-l+1-2*s)
  rw [show n-l+1-2*s-2=n-l+1-2*(s+1) by omega] at h1
  have he := pair_after (n-(s+1))
  rw [show n-(s+1)+1=n-s by omega] at he
  have hv : n-l+1-2*s-1 ≤ n-(s+1) := by omega
  linarith only [h1,hv,he,loss_eq n l hs,loss_eq n l (s:=s+1) (by omega)]

lemma loss_mono (hn : n ≤ N) (hl : l ≤ L) (hs : 1 ≤ s) (ht : s ≤ t) :
    loss n l t ≤ loss N L s := by
  have h1 : loss n l t ≤ loss n l s := by
    induction t,ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih => exact (loss_dec _ _ (hs.trans h)).trans ih
  have h2 : loss n l s ≤ loss N l s := by
    induction N,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ N h ih => exact ih.trans (loss_inc _ _ hs)
  apply (h1.trans h2).trans
  exact Nat.sub_le_sub_left (Nat.div_le_div_right
    (Nat.pow_le_pow_left (show N-L+1-2*s ≤ N-l+1-2*s by omega) 2)) _

lemma errors_mono {l r : ℕ} (hl : L ≤ l) (hr : R ≤ r) :
    Scale.exceptionCount L R ≤ Scale.exceptionCount l r := by
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.div_le_div_right (min_le_min hl hr)))
    (Nat.add_le_add (Nat.add_le_add (Nat.div_le_div_right hl) (Nat.div_le_div_right hr))
      (Nat.add_le_add (Nat.div_le_div_right hl) (Nat.div_le_div_right hr)))

end Erdos272.Cross.Solver
