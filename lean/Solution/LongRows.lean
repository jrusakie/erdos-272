import Solution.GapTail
import Mathlib.Data.Nat.Sqrt

namespace Erdos272.Gaps
open Finset
variable {F : Family} {n v j p : ℕ}

lemma long_parameters (hv : 200 ≤ v) (hu : n ≤ v*v+v+v) :
    n + 16*v + 16*v*(v/8) ≤ (16*v+1)*(v/5) := by
  have h1 := Nat.mul_le_mul_left v (show 8*(v/8) ≤ v by omega)
  have h2 := Nat.mul_le_mul_left v (show v ≤ 5*(v/5)+4 by omega)
  have h3 := Nat.mul_le_mul_left v hv
  linarith only [hu,h1,h2,h3,Nat.zero_le (v/5)]

lemma long_coefficient (hv : 200 ≤ v) (hlo : v*v ≤ n)
    (hj : 2048*p ≤ 2^j) (hp : (24*j+240)*p ≤ v) :
    p*(2*harmonic n (16*v) + 16*v*(2+(v+1))) ≤ n*(v/8) := by
  have hh := harmonic_cut n (16*v) j
  have ht := Nat.mul_le_mul_left v hv
  have he : 16*v*(2+(v+1)) ≤ 17*n := by linarith only [ht,hlo]
  have hw : 2048*p*(n/2^j) ≤ n :=
    (Nat.mul_le_mul_right _ hj).trans (Nat.mul_div_le _ _)
  have hu : p*(2*harmonic n (16*v)+16*v*(2+(v+1))) ≤
      p*((2*j+19)*n + 32*v*(n/2^j)) :=
    Nat.mul_le_mul_left _ (by linarith only [hh,he])
  apply hu.trans
  have ha := Nat.mul_le_mul_right n hp
  have hb := Nat.mul_le_mul_left v hw
  have hc := Nat.mul_le_mul_left n (show v ≤ 10*(v/8) by omega)
  linarith only [ha,hb,hc,Nat.zero_le (n*v),Nat.zero_le (n*p)]

/-- Quantitative little-oh bound. Each row is crooked and has at least
    one fifth of the square root of the board size (rounded down). -/
theorem long_sparse (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, n.sqrt/5 ≤ #S)
    (hv : 200 ≤ n.sqrt) (hj : 2048*p ≤ 2^j) (hp : (24*j+240)*p ≤ n.sqrt) :
    p*#F ≤ n^2 := by
  let v := n.sqrt
  have hu : n ≤ (v+1)*(v+1) := (Nat.lt_succ_sqrt n).le
  have hc := long_average hf hm hn hl hu (16*v) (v/8) (by unfold v;omega)
    (long_parameters hv (Nat.sqrt_le_add n))
  have he := long_coefficient hv (Nat.sqrt_le n) hj hp
  have h1 := Nat.mul_le_mul_left p hc
  have h2 := Nat.mul_le_mul_left n he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < v/8 by unfold v;omega)
  unfold v at *
  linarith only [h1,h2]

end Erdos272.Gaps
