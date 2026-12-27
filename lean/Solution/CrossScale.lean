import Solution.CrossTriangle
import Solution.CrossDouble

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e D N s : ℕ} {S T : Row}

def K : ℕ := 12252240
def take (d : ℕ) := min ((K/d + 58344)^2) (2*(K/d-680680)^2)
def spend (d : ℕ) := 2*(K/d-175032)^2
def twice (d : ℕ) := 2*(K/d)^2

lemma divisible (hd : 1 ≤ d) (hu : d ≤ 18) : d ∣ K := by
  interval_cases d <;> decide +kernel

lemma exactK (hd : 1 ≤ d) (hv : d ∣ K) :
    K*(n/d) ≤ K/d*n ∧ K/d*n ≤ K*(n/d+1) := by
  have he := Nat.div_mul_cancel hv
  constructor
  · have := Nat.mul_le_mul_left (K/d) (Nat.mul_div_le n d)
    rwa [← mul_assoc,he] at this
  have := Nat.mul_le_mul_left (K/d) (Nat.lt_mul_div_succ n hd).le
  rwa [← mul_assoc,he] at this

lemma max_rate (n : ℕ) (hd : 1 ≤ d) (hv : d ∣ K) :
    4*K^2*(n/d).choose 2 ≤ twice d*n^2 := by
  have hh := Nat.pow_le_pow_left (exactK (n:=n) hd hv).1 2
  rw [mul_pow,mul_pow] at hh
  have ht := Nat.mul_le_mul_left (K^2) (show 2*(n/d).choose 2 ≤ (n/d)^2 by
    have := twice_pairs (n/d);have := Nat.zero_le (n/d);omega)
  unfold twice
  linarith only [hh,ht]

lemma min_rate (hn : 210 ≤ n-1) (hd : 1 ≤ d) (hu : d ≤ 18) :
    spend d*n^2 ≤ 4*K^2*rate n d := by
  have h1 := (exactK (n:=n) hd (divisible hd hu)).2
  have h2 : 3*K ≤ 175032*n := by unfold K;omega
  have he : (K/d-175032)*n ≤ K*(n/d-2) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    rw [mul_add,mul_one] at h1
    omega
  have h4 : 2 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hh := Nat.pow_le_pow_left he 2
  rw [mul_pow,mul_pow] at hh
  have ht := Nat.mul_le_mul_left (K^2) (show (n/d-2)^2 ≤ 2*rate n d by
    rw [rate]
    have h5 := twice_pairs (n/d-1)
    rw [show n/d-1=n/d-2+1 by omega] at h5 ⊢
    linarith only [h5,Nat.zero_le (n/d-2)])
  unfold spend
  linarith only [hh,ht]

lemma Dual.clip (c : Dual n h x y F) (hn : 210 ≤ n-1) (hd : d ∈ steps F h (y-x)) :
    4*K^2*#(rows F h d) ≤ take d*n^2 := by
  have hp := (mem_Icc.mp (mem_filter.mp hd).1).1
  obtain ⟨hl,hu⟩ := c.narrow hn hd
  have h1 := (exactK (n:=n) hp (divisible hp hu)).1
  rw [take,min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · have hb := c.per_step hp
    have hf := Nat.le_of_dvd (Nat.sub_pos_of_lt c.order) (c.factor hd)
    have he := c.ends
    have hL : (n-1-(y-x))/d+2 ≤ n/d+1 := by
      have hh := Nat.mul_div_le (n-1-(y-x)) d
      have : (n-1-(y-x))/d+1 ≤ n/d :=
        (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm,mul_add,mul_one];omega)
      omega
    have h2 : K ≤ 58344*n := by unfold K;omega
    have h3 : K*((n-1-(y-x))/d+2) ≤ (K/d + 58344)*n := by
      rw [add_mul]
      exact (Nat.mul_le_mul_left K hL).trans (by rw [mul_add,mul_one];exact Nat.add_le_add h1 h2)
    have hh := Nat.pow_le_pow_left h3 2
    rw [mul_pow,mul_pow] at hh
    unfold cap at hb
    have ht := Nat.mul_le_mul_left (K^2)
      (show 4*#(rows F h d) ≤ ((n-1-(y-x))/d+2)^2 by omega)
    linarith only [ht,hh]
  · have h2 : 680680*n ≤ K*height n := by unfold K height;omega
    have he : K*width n d ≤ (K/d-680680)*n := by
      rw [width,Nat.mul_sub,Nat.sub_mul]
      omega
    have hh := Nat.pow_le_pow_left he 2
    rw [mul_pow,mul_pow] at hh
    have hb := c.triangle hn hd
    have ht := Nat.mul_le_mul_left (K^2)
      (show 2*#(rows F h d) ≤ (width n d)^2 by have := twice_pairs (width n d);omega)
    linarith only [ht,hh]

end Erdos272.Cross
