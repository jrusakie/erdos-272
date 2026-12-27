import Explora.PlanoApoyo

/- Statements of lem:grid (`Rejilla`), eq:rough (`Aspera`) and lem:support for every weight
   (`Soporte`), of D. O'Keefe (grids.tex). The definitions are literal; the subtractions of the
   article are carried out in `ℤ`, and the bounds `Σ c ≤ U - S + max …` are written additively.
   The proofs are in the other modules `Reja*`. -/
namespace Erdos272.Reja
open Finset Erdos272.Plano
open scoped Classical

/-! ### Layers and their boundary -/

/-- `D` is a set of divisors of `g`, closed under divisors and with two distinct primes. -/
structure Closed (g : ℕ) (D : Finset ℕ) : Prop where
  sub : D ⊆ g.divisors
  down : ∀ b ∈ D, ∀ a, a ∣ b → a ∈ D
  two : ∃ p ∈ D, ∃ r ∈ D, p.Prime ∧ r.Prime ∧ p ≠ r

/-- `∂D`: divisors of `h₀ = lcm D` outside `D` all of whose proper divisors are in `D`. -/
def rim (D : Finset ℕ) : Finset ℕ :=
  (D.lcm id).divisors.filter fun b ↦ b ∉ D ∧ ∀ a ∈ b.properDivisors, a ∈ D

/-- `w_u` of eq:room, with `N = n-1`. -/
def room (n g k q u : ℕ) : ℕ := min (2*q) ((n-1-k*g)*u/g)

/-- `K` meets every pair `r`, `t` of strict multiples of `u` with `gcd(r,t) = u`, and contains every
    `r` with `gcd(r,x) = u`. With `x = 0` there are no forced vertices. -/
def Cover (D : Finset ℕ) (u x : ℕ) (K : Finset ℕ) : Prop :=
  (∀ r ∈ D, ∀ t ∈ D, r ≠ u → t ≠ u → Nat.gcd r t = u → r ∈ K ∨ t ∈ K) ∧
  ∀ r ∈ D, r ≠ u → Nat.gcd r x = u → r ∈ K

/-- `C_u(x)`: size of the smallest cover. -/
noncomputable def cover (D : Finset ℕ) (u x : ℕ) : ℕ := sInf {j | ∃ K, Cover D u x K ∧ #K = j}

/-- `L*_x(D)` of eq:cover-price. -/
noncomputable def coverLoss (n g k q : ℕ) (D : Finset ℕ) (x : ℕ) : ℕ :=
  ∑ u ∈ D, room n g k q u*cover D u x

/-- `L_π(D)` of eq:prime-price. -/
def primeLoss (n g k q : ℕ) (D : Finset ℕ) (π : ℕ) : ℕ :=
  ∑ u ∈ D, room n g k q u*#(D.filter fun p ↦ p.Prime ∧ p ≠ π ∧ u*p ∈ D)

/-- The least of `L*₀(D)` and the `L_π(D)` with `π ∈ D` prime. -/
noncomputable def loss (n g k q : ℕ) (D : Finset ℕ) : ℕ :=
  sInf {l | l = coverLoss n g k q D 0 ∨ ∃ π ∈ D, π.Prime ∧ l = primeLoss n g k q D π}

/-! ### The two corrections of lem:grid -/

/-- `b₀(D)` of eq:bzero. -/
noncomputable def base (n g k q : ℕ) (D : Finset ℕ) : ℤ :=
  q*#(rim D) - k*∑ d ∈ D.erase 1, (d.totient : ℤ) + loss n g k q D

/-- `b_x(D)` of eq:bx: the correction when a row of order `x` is reserved. -/
noncomputable def held (n g k q : ℕ) (D : Finset ℕ) (x : ℕ) : ℤ :=
  q*#((rim D).filter fun d ↦ ¬ d ∣ x) - k*∑ d ∈ D.filter (fun d ↦ ¬ d ∣ x), (d.totient : ℤ)
    + coverLoss n g k q D x

/-- `X_v`: possible orders of a row with the layer `v`. -/
def orders (D : Finset ℕ) (v : ℕ) : Finset ℕ :=
  (D.lcm id).divisors.filter fun x ↦ v ∣ x ∧ x = (D.filter (· ∣ x)).lcm id

/-- `b_*(D) ≤ M`: there is a maximal layer `v` such that, of any two orders in `X_v` with `gcd = v`,
    at least one gives at most `M`. -/
def Kept (n g k q : ℕ) (D : Finset ℕ) (M : ℤ) : Prop :=
  ∃ v ∈ D, (∀ w ∈ D, v ∣ w → w = v) ∧ ∀ x ∈ orders D v, ∀ y ∈ orders D v, Nat.gcd x y = v →
    min (held n g k q D x) (held n g k q D y) ≤ M

/-! ### lem:grid -/

/-- `δ⁰_A(S)` with the marks `K`: deletions needed to leave a progression that keeps `A`
    when the marked sites are deleted for free. -/
noncomputable def farMark (S A K : Row) : ℕ :=
  sInf {j | ∃ P ⊆ S, A ⊆ P ∧ Good P ∧ #((S \ P) \ K) ≤ j}

/-- The layers of `D` in the span `[x, x+kg]` use only `A` and sites of `Z`. -/
def Allowed (x g k : ℕ) (D : Finset ℕ) (Z : Row) : Prop :=
  ∀ b ∈ D, Check.runs x (g/b) (k*b+1) ⊆ Check.runs x g (k+1) ∪ Z

/-- **lem:grid.** `A = Check.runs x g (k+1)` is the fixed progression, `K ⊇ A` the marks and `Z` the
    available unmarked sites (`U = #Z`). `c` are the charges, `s` the reservation `S`, and `M` any bound for
    `max({0} ∪ {min(b₀(D)+S, b_*(D))})` over the admissible `D`. Without a reservation, `s = 0`. -/
def Rejilla : Prop := ∀ (n x g k q s M : ℕ) (C : Family) (K Z : Row) (c : Row → ℕ),
  0 < g → 1 ≤ k → IsArithInterSet n C → Check.runs x g (k+1) ⊆ K → Disjoint K Z → s ≤ #Z →
  (∀ S ∈ C, Check.runs x g (k+1) ⊆ S ∧ S ⊆ K ∪ Z) →
  (∀ z ∈ K, x < z → z < x+k*g → z ∉ Check.runs x g (k+1) →
    ∀ S ∈ C, ∀ T ∈ C, z ∈ S → z ∈ T → S = T) →
  (∀ S ∈ C, c S ≤ q ∧ c S ≤ farMark S (Check.runs x g (k+1)) K ∧ c S + s ≤ #(S \ K)) →
  (∀ D, Closed g D → Allowed x g k D Z → base n g k q D + s ≤ M ∨ Kept n g k q D M) →
  ∑ S ∈ C, c S + s ≤ #Z + M

/-! ### eq:rough -/

/-- `ρ_g(b)`: primes of `g` smaller than the smallest prime of `b`. -/
def rho (g b : ℕ) : ℕ := #(g.primeFactors.filter (· < b.minFac))

/-- `η_g(b)`: primes of `b` other than the smallest prime of `g`. -/
def eta (g b : ℕ) : ℕ := #(b.primeFactors.erase g.minFac)

/-- `H_q(g)`; at weight one it is taken to be zero. -/
def rough (q g : ℕ) : ℕ :=
  if q = 1 then 0 else ∑ b ∈ g.divisors.erase 1, (q*(rho g b+2*eta g b)-b.totient)

/-- **eq:rough.** With only the pair marked, `Σ min(q,δ_xy) ≤ V - 2 + H_q(g)` in a union of `V` sites. -/
def Aspera : Prop := ∀ (n x y q : ℕ) (C : Family), x < y → IsArithInterSet n C → C.Nonempty →
  (∀ S ∈ C, x ∈ S ∧ y ∈ S) →
  ∑ S ∈ C, min q (farKeep S {x,y}) + 2 ≤ #(C.biUnion id) + rough q (y-x)

/-! ### lem:support for every weight -/

/-- `R_q(g)`: the loss with all the divisors of `g` and `k = 1`. It is zero at `g = 1`. -/
noncomputable def Rq (n q g : ℕ) : ℕ := loss n g 1 q g.divisors

/-- **lem:support.** `Σ min(q,δ_xy) ≤ V - ℓ + R_q(g)`, with `ℓ = g+1+v` the size of the union of the
    intervals, which cannot be empty. The genuine rows of `C` contribute zero. -/
def Soporte : Prop := ∀ (n x y q : ℕ) (C P : Family), x < y → IsArithInterSet n (C ∪ P) →
  (∀ S ∈ C ∪ P, x ∈ S ∧ y ∈ S) → (∀ S ∈ P, Ordinary S) → P.Nonempty →
  ∑ S ∈ C, min q (farKeep S {x,y}) + (y-x+1+overhang P x y) ≤
    #((C ∪ P).biUnion id) + Rq n q (y-x)

end Erdos272.Reja
