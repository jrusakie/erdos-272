import Explora.PlanoFunciones

/- lem:three:reserved of D. O'Keefe (three/links.tex): `Reservado`, and `Recuento`, the closed form
   of the number of reserved pairs. The root `0` of the article is `h`, the
   pivot `w ≥ 0` is `c-h`, and the arms are `L = h-1`, `R = n-h`. The proofs are in the
   modules `Reserva*`. -/
namespace Erdos272.Reserva
open Finset Intervals Erdos272.Star Erdos272.Plano
open scoped Classical

/-! ### Rows through the root and arms -/

/-- Rows through the root `h` with `k` or more sites. -/
noncomputable def rooted (F : Family) (h k : ℕ) : Family := F.filter fun S ↦ h ∈ S ∧ k ≤ #S

/-- Left arm, in steps, of the rows of `rooted` in progression of pitch `d`: `i` in the article,
    and `a` if `d = 1`. It is zero if there are none. -/
noncomputable def armL (F : Family) (h k d : ℕ) : ℕ :=
  (Stock.lines (rooted F h k) d).sup fun S ↦ (h-first S)/d

/-- Right arm: `j` in the article, and `b'` if `d = 1`. -/
noncomputable def armR (F : Family) (h k d : ℕ) : ℕ :=
  (Stock.lines (rooted F h k) d).sup fun S ↦ (last S-h)/d

/-- `⌈w/d⌉`. -/
def steps (w d : ℕ) : ℕ := (w+d-1)/d

/-- Segments `[-x,y]` with `x ≤ i`, `u ≤ y ≤ j` and `m` or more sites. -/
def segs (i j u m : ℕ) : ℕ := boxCount (i+1) (j+1-u) (m-u)

/-- `F_d(m)`: segments of pitch `d` through the root, inside the arms of `F`, with `m` or more sites and
    whose hull contains the pivot `c`. With `d = 1` they are `F` (`m = k`) and `F_1(4)`. -/
noncomputable def slots (F : Family) (h c k d m : ℕ) : ℕ :=
  segs (armL F h k d) (armR F h k d) (steps (c-h) d) m

/-! ### Reserved pairs -/

/-- The pair forms with the root a triple in progression. -/
def Level (h : ℕ) (q : ℕ × ℕ) : Prop := h+q.2 = 2*q.1 ∨ q.1+q.2 = 2*h ∨ h+q.1 = 2*q.2

/-- The pair fits between the arms `i`, `j` of pitch `d`. -/
def Within (h d i j : ℕ) (q : ℕ × ℕ) : Prop := h ≤ q.1+d*i ∧ q.2 ≤ h+d*j

/-- Reserved pair: in progression with the root, inside the union of the intervals through it, or
    primitive between the arms of its pitch `d = gcd(|x|,|y|)`. -/
def Held (F : Family) (h k : ℕ) (q : ℕ × ℕ) : Prop := Level h q ∨
  Within h 1 (armL F h k 1) (armR F h k 1) q ∨
  Within h (pitch h q) (armL F h k (pitch h q)) (armR F h k (pitch h q)) q

/-- The reserved exterior pairs; `Q` is their number. -/
noncomputable def held (n : ℕ) (F : Family) (h k : ℕ) : Finset (ℕ × ℕ) :=
  (edges (outside n h)).filter (Held F h k)

/-- `e`: exceptions of lem:double whose pair is not reserved. `{0,1,2,4}` and `{0,1,2,3,4,6}` are
    counted together for each scale and direction; `{-2,0,1,2}`, once for each scale and direction. -/
noncomputable def odd (n : ℕ) (F : Family) (h k : ℕ) : ℕ :=
  #((Icc 1 n).filter fun d ↦ (h+4*d ≤ n ∧ ¬ Held F h k (h+d,h+4*d)) ∨
    (h+6*d ≤ n ∧ ¬ Held F h k (h+d,h+6*d))) +
  #((Icc 1 n).filter fun d ↦ (4*d < h ∧ ¬ Held F h k (h-4*d,h-d)) ∨
    (6*d < h ∧ ¬ Held F h k (h-6*d,h-d))) +
  #((Icc 1 n).filter fun d ↦ (2*d < h ∧ h+2*d ≤ n) ∧ ¬ Held F h k (h-2*d,h+d)) +
  #((Icc 1 n).filter fun d ↦ (2*d < h ∧ h+2*d ≤ n) ∧ ¬ Held F h k (h-d,h+2*d))

/-- `W = C+f+g`: crooked rows, intervals and other progressions through the root with `k` or more sites, and
    the progressions of pitch greater than one that omit the root. -/
noncomputable def total (F : Family) (h k : ℕ) : ℕ := #(rooted F h k) + #(coarse (Omits F h))

/-- **lem:three:reserved**, eq:three:one and eq:three:two. `O d` is any bound for the number of rows of
    pitch `d ≥ 2` that omit the root (in the article, its candidate segments with `s` or more sites).
    The article also requires `n ≥ 13` and `H₃ = {h}`; the only fact used is that no row of one or two sites
    omits the root. -/
def Reservado : Prop := ∀ (n h c k : ℕ) (F : Family) (O : ℕ → ℕ), IsArithInterSet n F →
  h ∈ Icc 1 n → (∀ S ∈ Omits F h, 3 ≤ #S) → h ≤ c → Spans F c → (k = 3 ∨ k = 4) →
  (∀ d, 2 ≤ d → #(Stock.lines (Omits F h) d) ≤ O d) →
  total F h k + #(held n F h k) ≤ (n-1).choose 2 + slots F h c k 1 k +
    ∑ d ∈ Icc 2 ((n-1)/2), (slots F h c k d k + O d) ∧
  2*total F h k + #(held n F h k) ≤ (4-k)*#(rooted F h 3 \ rooted F h 4) + (n-1).choose 2 +
    odd n F h k + slots F h c k 1 k + slots F h c k 1 4 +
    ∑ d ∈ Icc 2 ((n-1)/2), (slots F h c k d k + slots F h c k d 4 + 2*O d)

/-! ### Count of the reserved pairs -/

/-- `A(i,j)`: pairs of `[-i,j]` that form with zero a triple in progression. -/
def level (i j : ℕ) : ℕ := i/2 + j/2 + min i j

/-- Coprime pairs `x < y ≤ m`, except `{1,2}`. -/
def side (m : ℕ) : ℕ :=
  #((Icc 1 m ×ˢ Icc 1 m).filter fun q ↦ q.1 < q.2 ∧ q.1.Coprime q.2 ∧ q.2 ≠ 2*q.1)

/-- Coprime pairs `x ≤ i`, `y ≤ j`, except `(1,1)`. -/
def cross (i j : ℕ) : ℕ := #((Icc 1 i ×ˢ Icc 1 j).filter fun q ↦ q.1.Coprime q.2 ∧ q.1 ≠ q.2)

/-- `P(i,j)`: primitive pairs of `[-i,j]` that are not in progression with zero. -/
def prim (i j : ℕ) : ℕ := side i + side j + cross i j

/-- `Q` in closed form: `Q = A(L,R) + C(a+b,2) - A(a,b) + Σ_d (P(i,j) - P(min(i,⌊a/d⌋),min(j,⌊b/d⌋)))`. -/
def Recuento : Prop := ∀ (n h k : ℕ) (F : Family), IsArithInterSet n F → h ∈ Icc 1 n → 3 ≤ k →
  #(held n F h k) + level (armL F h k 1) (armR F h k 1) +
    ∑ d ∈ Icc 2 ((n-1)/2), prim (min (armL F h k d) (armL F h k 1/d))
      (min (armR F h k d) (armR F h k 1/d)) =
  level (h-1) (n-h) + (armL F h k 1+armR F h k 1).choose 2 +
    ∑ d ∈ Icc 2 ((n-1)/2), prim (armL F h k d) (armR F h k d)

end Erdos272.Reserva
