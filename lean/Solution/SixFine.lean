import Solution.SixCover
import Solution.StockFit
namespace Erdos272.Density
open Finset Erdos272.Star
open scoped Classical
variable {a b d : ℕ}

def factor (d : ℕ) := 1000000/d+1

def token (a d : ℕ) := if d ≤ a then
    (2*(a/d)+1)*a*factor d+1000000*(a/d) else 0

def fee (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => token a d + fee a ds

def linear : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2*factor d + linear ds

def quad : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2*(factor d/d+1) + quad ds

lemma factor_pay (a : ℕ) (hd : 0 < d) : 1000000*(a/d) ≤ factor d*a :=
  Stock.price_first _ _ hd

lemma pay (a b : ℕ) (hab : a ≤ b) (hd : 0 < d) :
    3000000*a*#(slicePairs a b d) ≤ token a d*b := by
  unfold token
  split
  · have hh := (Nat.mul_le_mul_left 3 (card_image_le (s:=allowed23 (a/d) (b/d))
      (f:=fun p ↦ (d*p.1,d*p.2)))).trans (residual _ _)
    change 3*#(slicePairs a b d) ≤ _ at hh
    have hu := Nat.mul_le_mul_left ((2*(a/d)+1)*a) (factor_pay b hd)
    linarith only [hu,Nat.mul_le_mul_left a hh,Nat.mul_le_mul_right (a/d) hab]
  · have ha : a/d = 0 := Nat.div_eq_of_lt (by omega)
    simp [slicePairs,allowed23,segment,ha]

lemma fee_bound (a b : ℕ) (hab : a ≤ b) (ds : List ℕ) (hp : ∀ d ∈ ds, 0 < d) :
    3000000*a*#(fine a b ds) ≤ fee a ds*b := by
  induction ds with
  | nil => simp [fine,fee]
  | cons d ds ih =>
    have h : fine a b (d::ds) = slicePairs a b d ∪ fine a b ds := by simp [fine]
    rw [h,fee,add_mul]
    apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
    rw [mul_add]
    exact Nat.add_le_add (pay _ _ hab (hp d List.mem_cons_self))
      (ih (fun _ hx ↦ hp _ (List.mem_cons_of_mem _ hx)))

lemma token_bound (a : ℕ) (hd : 0 < d) :
    token a d ≤ 2*(factor d/d+1)*a^2 + 2*factor d*a := by
  unfold token
  split
  · have hu := Nat.mul_le_mul_left a (Stock.price_first (factor d) a hd)
    linarith only [hu,factor_pay a hd]
  · exact Nat.zero_le _

lemma curve (a : ℕ) (ds : List ℕ) (hp : ∀ d ∈ ds, 0 < d) :
    fee a ds ≤ quad ds*a^2 + linear ds*a := by
  induction ds with
  | nil => simp [fee,quad,linear]
  | cons d ds ih =>
    rw [fee,quad,linear]
    have h1 := token_bound a (hp d List.mem_cons_self)
    have h2 := ih (fun _ hx ↦ hp _ (List.mem_cons_of_mem _ hx))
    linarith only [h1,h2]

lemma small_positive : ∀ d ∈ small, 0 < d := by decide +kernel

lemma parabola (a : ℕ) : fee a small ≤ 176362*a^2 + 1761068*a := by
  have hc := curve a small small_positive
  rwa [show quad small = 176362 by decide +kernel,show linear small = 1761068 by decide +kernel] at hc

end Erdos272.Density
