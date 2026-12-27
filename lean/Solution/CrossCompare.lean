import Solution.CrossScale

namespace Erdos272.Cross
open Finset
open scoped Classical
variable {F : Family} {h n d x y m e : ℕ}

def rest (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => rest e k + if e ≤ k then take k else 0

def checkPair (m e : ℕ) : Bool :=
  decide (2 ≤ m → m < e → take m + rest e 19 ≤ spend m ∨
    take m + rest e 19 + twice (m.lcm e) ≤ spend m + spend e)

set_option maxRecDepth 8192 in
lemma checkAll : (List.range 19).all (fun m ↦ decide (2 ≤ m → take m ≤ spend m) &&
    (List.range 19).all (checkPair m)) = true := by decide +kernel

lemma first_estimate (h1 : 2 ≤ m) (h2 : m ≤ 18) : take m ≤ spend m :=
  by
    have hc := List.all_eq_true.mp checkAll m (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.1 h1

lemma pair_estimate (h1 : 2 ≤ m) (h2 : m < e) (h3 : e ≤ 18) :
    take m + rest e 19 ≤ spend m ∨ take m + rest e 19 + twice (m.lcm e) ≤ spend m + spend e := by
  have hc := List.all_eq_true.mp checkAll m (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at hc
  have he := List.all_eq_true.mp hc.2 e (List.mem_range.mpr (by omega))
  rw [checkPair,decide_eq_true_eq] at he
  exact he h1 h2

lemma sum_rest (e k : ℕ) : (∑ d ∈ range k, if e ≤ d then take d else 0) = rest e k := by
  induction k with
  | zero => simp [rest]
  | succ k ih => rw [sum_range_succ,ih,rest]

lemma Dual.all_cost (c : Dual n h x y F) (hn : 210 ≤ n-1) :
    4*K^2*#(goodRows F h) ≤ (∑ d ∈ steps F h (y-x), take d)*n^2 := by
  apply (Nat.mul_le_mul_left _ ((card_le_card c.cover).trans card_biUnion_le)).trans
  rw [mul_sum,sum_mul]
  exact sum_le_sum (fun _ hd ↦ c.clip hn hd)

lemma Dual.pay_first (c : Dual n h x y F) (hn : 210 ≤ n-1) (ho : displaced F h x (y-x))
    (hm : m ∈ steps F h (y-x)) :
    spend m < ∑ d ∈ steps F h (y-x), take d := by
  have h1 := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h2 := (c.narrow hn hm).2
  have := Nat.zero_le ((n-1)/4/m)
  have he := c.one h1 (c.test ho hm)
  have ht := Nat.mul_lt_mul_of_pos_left
    (show rate n m < #(goodRows F h) from lt_of_le_of_lt (by omega) he)
    (by decide : 0 < 4*K^2)
  exact lt_of_not_ge (fun hh ↦ ((min_rate hn h1 h2).trans_lt
    (ht.trans_le (c.all_cost hn))).not_ge (Nat.mul_le_mul_right _ hh))

lemma Dual.pay_both (c : Dual n h x y F) (hn : 210 ≤ n-1) (ho : displaced F h x (y-x))
    (hm : m ∈ steps F h (y-x)) (he : e ∈ steps F h (y-x)) :
    spend m + spend e < (∑ d ∈ steps F h (y-x), take d) + twice (m.lcm e) := by
  have hm' := (mem_Icc.mp (mem_filter.mp hm).1).1
  have he' := (mem_Icc.mp (mem_filter.mp he).1).1
  have hm'' := (c.narrow hn hm).2
  have he'' := (c.narrow hn he).2
  have hl := Nat.lcm_pos hm' he'
  have hu := Nat.lcm_dvd (divisible hm' hm'') (divisible he' he'')
  have ht := Nat.mul_lt_mul_of_pos_left (c.double ho hm he) (by decide : 0 < 4*K^2)
  rw [mul_add,mul_add] at ht
  have hh := (Nat.add_le_add (min_rate hn hm' hm'') (min_rate hn he' he'')).trans_lt
    (ht.trans_le (Nat.add_le_add (c.all_cost hn) (max_rate n hl hu)))
  rw [← add_mul,← add_mul] at hh
  exact lt_of_not_ge (fun h ↦ hh.not_ge (Nat.mul_le_mul_right _ h))

end Erdos272.Cross
