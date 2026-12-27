import Solution.LeafBlocks
import Solution.LeafTiny

namespace Erdos272.Cross.Solver
open Finset Balance
variable {L R D m s Z u N n e lo hi t w l k a code fuel : ℕ}

def test (e n N l k t w lo hi a : ℕ) : Bool :=
  let r := N-l
  let z := bound N r e t lo hi
  if a=0 then decide (z ≤ n/4)
  else if a=1 then decide (n=10 ∧ N=10 ∧ l=1 ∧ k=1 ∧ t=3 ∧ w=3 ∧ e=2 ∧ hi≤4 ∧ z≤8)
  else decide (weight a ∧
    60*z + a*Scale.exceptionCount k r + bundles a e k r r r ≤
      60*(n/4+dividend hi e) + a*loss n l w + (60-2*a)*savings n l k r e lo)

structure Contains (L R s n N l k t w : ℕ) : Prop where
  low : n ≤ L+R
  high : L+R ≤ N
  left : l ≤ L
  right : L ≤ k
  start : t ≤ s
  last : s ≤ w
  pos : 2 ≤ t

lemma test_sound (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (b : Contains L R s n N l k t w)
    (hd : lo ≤ D) (hh : D ≤ hi) (hx : test e n N l k t w lo hi a = true) : False := by
  have hr : R ≤ N-l := Nat.le_sub_of_add_le' ((Nat.add_le_add_right b.left R).trans b.high)
  have hz := bound_ok c h b.high hr b.start b.pos hd hh
  unfold test at hx
  dsimp only at hx
  split at hx
  · rw [decide_eq_true_eq] at hx
    exact c.many.not_ge (hz.trans (hx.trans (Nat.div_le_div_right b.low)))
  split at hx
  · rw [decide_eq_true_eq] at hx
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hu,hv⟩ := hx
    have hm := h.active
    obtain ⟨hn,hN,hl,hk,ht,hw,_⟩ := b
    obtain ⟨rfl,rfl,rfl,rfl⟩ : L=1 ∧ R=9 ∧ s=3 ∧ m=2 := by omega
    exact tiny c (hh.trans hu) (hz.trans hv)
  rw [decide_eq_true_eq,fast_eq] at hx
  exact (estimate c h b.low b.left b.right hr b.last hd hh hx.1).not_ge
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 60 hz) _) _).trans hx.2)

def cells (e n N l k t w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, lo, code =>
    if code=0 then decide (N-l ≤ lo) else
    let hi := code/64%4096
    test e n N l k t w lo hi (code%64) && cells e n N l k t w fuel (hi+1) (code/262144)

lemma cells_sound (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (b : Contains L R s n N l k t w)
    (hd : lo ≤ D) (hx : cells e n N l k t w fuel lo code = true) : False := by
  induction fuel generalizing lo code with
  | zero => simp [cells] at hx
  | succ fuel ih =>
    rw [cells] at hx
    split at hx
    · rw [decide_eq_true_eq] at hx
      have := c.ends
      have := b.high
      have := b.left
      omega
    rw [Bool.and_eq_true] at hx
    rcases le_or_gt D (code/64%4096) with hu|hu
    · exact test_sound c h b hd hu hx.1
    exact ih hu hx.2

end Erdos272.Cross.Solver
