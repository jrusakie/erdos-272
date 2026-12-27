import Solution.Slots

namespace Erdos272.Stock
open Finset

lemma term_bound (N d : ℕ) (hd : 1 ≤ d) (h : 2*d ≤ N) :
    4*d^2*(quota (N/d)+2) ≤ N^2 + 4*N*d := by
  let k := N/d
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hd).mpr h
  have hk' : d*k ≤ N := Nat.mul_div_le _ _
  have he : 4*(quota k+2) ≤ k^2 + 4*k := by unfold quota; omega
  calc
    _ = d^2*(4*(quota k+2)) := by unfold k; ring
    _ ≤ d^2*(k^2+4*k) := Nat.mul_le_mul_left _ he
    _ = (d*k)^2 + (d*k)*(4*d) := by ring
    _ ≤ N^2 + N*(4*d) := Nat.add_le_add (Nat.pow_le_pow_left hk' _) (Nat.mul_le_mul_right _ hk')
    _ = _ := by ring

lemma stock_uniform (N : ℕ) (h : 8 ≤ N) :
    576*(stock N + 8) ≤ 259*N^2 + 1200*N := by
  have ht := stock_tail N (N/2) (by omega)
  change 8*stock N + _ ≤ _ at ht
  rw [show (4:ℕ) = 3+1 by rfl,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_zero,zero_add] at ht
  have h1 := term_bound N 1 (by decide) (by omega)
  have h2 := term_bound N 2 (by decide) (by omega)
  have h3 := term_bound N 3 (by decide) (by omega)
  have h4 := term_bound N 4 (by decide) h
  have ht' : 4*(3*N^2/4) ≤ 3*N^2 := by omega
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at ht h1 h2 h3 h4
  linarith only [ht,h1,h2,h3,h4,ht',Nat.zero_le (3*N^2/(N/2))]

def accum (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accum N i + quota (N/(i+1))

lemma accum_eq (N k : ℕ) : accum N k = ∑ i ∈ range k, quota (N/(i+1)) := by
  induction k with
  | zero => simp [accum]
  | succ k ih => rw [accum,ih,sum_range_succ]

lemma small_stock (N : ℕ) (h : N < 48) :
    stock N + N ≤ 1 + (N+1).choose 2 + N/4 := by
  rw [stock,← accum_eq,Nat.choose_two_right,Nat.add_sub_cancel]
  interval_cases N <;> decide +kernel

theorem stock_bound (N : ℕ) : stock N + N ≤ 1 + (N+1).choose 2 + N/4 := by
  rcases lt_or_ge N 48 with h|h
  · exact small_stock N h
  have ht := stock_uniform N (by omega)
  have h1 : 29*N^2 + 4608 ≥ 1488*N := by
    have hz : (48:ℤ) ≤ N := by exact_mod_cast h
    have hx : 29*(N:ℤ)^2 + 4608 ≥ 1488*N := by
      nlinarith only [hz,mul_nonneg (show 0 ≤ (N:ℤ)-48 by omega)
        (show 0 ≤ 29*(N:ℤ)-96 by omega)]
    exact_mod_cast hx
  have hc : stock N + N ≤ (N+1).choose 2 := by
    linarith only [ht,h1,twice_pairs (N+1)]
  omega

end Erdos272.Stock
