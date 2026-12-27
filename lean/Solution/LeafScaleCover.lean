import Solution.LeafScaleBill

namespace Erdos272.Cross.Solver
open Finset Balance Scale
variable {L R D m s Z u N n e t w l k i d a b r x y : ℕ}

lemma value_mono (e N a b : ℕ) (ht : t ≤ w) :
    value e N w a b ≤ value e N t a b :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left ht _) _)) _

lemma bill_mono (e N a b : ℕ) (hl : l ≤ L) (ht : t ≤ w) :
    bill e N L w a b ≤ bill e N l t a b :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (extra_mono e N hl ht))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

lemma budget_mono (e N r : ℕ) (hl : L ≤ k) :
    budget e N L r ≤ budget e N k r :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)) _)) (Nat.mul_le_mul_left _ hl)) _

lemma price_mono (e N a b r : ℕ) (hl : l ≤ L) (hk : L ≤ k) (ht : t ≤ w) :
    price e N L L w a b r ≤ price e N l k t a b r :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bill_mono e N a b hl ht)) _)
    (Nat.mul_le_mul_left _ (budget_mono _ _ _ hk))

lemma value_scale (e N x t a b : ℕ) :
    value e (x*N) (x*t) a b = x^2*value e N t a b := by
  unfold value
  rw [← Nat.mul_sub]
  ring

lemma price_scale (e N x L k t a b r : ℕ) :
    price e (x*N) (x*L) (x*k) (x*t) a b r = x^2*price e N L k t a b r := by
  unfold price bill budget
  rw [extra_scale,← Nat.mul_sub,mul_left_comm 2 x,← Nat.mul_sub]
  ring

def OK (e n l k t w a r : ℕ) :=
  let b := 100-2*a
  decide (Regime a b r ∧ price e n l k t a b r ≤ 1000*boost a b r*value e n w a b)

structure Within (N L s n l k t w : ℕ) : Prop where
  left : N*l ≤ n*L
  right : n*L ≤ N*k
  start : N*t ≤ n*(s-2)
  last : n*(s-2) ≤ N*w

lemma excludes (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hn : 1000 ≤ L+R) (he : e ∈ ({0,2,3,4} : Finset ℕ)) (hp : 0 < n)
    (hw : Within (L+R) L s n l k t w) (ho : OK e n l k t w a r = true) : False := by
  let b := 100-2*a
  have hh : Regime a b r ∧ price e n l k t a b r ≤ 1000*boost a b r*value e n w a b :=
    of_decide_eq_true ho
  have h1 := Nat.mul_lt_mul_of_pos_left (pressure c h hn he hh.1) (pow_pos hp 2)
  rw [← price_scale,mul_left_comm,← value_scale,mul_comm n (L+R)] at h1
  have h2 := Nat.mul_le_mul_left ((L+R)^2) hh.2
  rw [← price_scale,mul_left_comm,← value_scale] at h2
  exact h1.not_ge ((price_mono e _ a b r hw.left hw.right hw.start).trans
    (h2.trans (Nat.mul_le_mul_left _ (value_mono e _ a b hw.last))))

end Erdos272.Cross.Solver
