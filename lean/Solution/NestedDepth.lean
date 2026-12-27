import Solution.NestedCorners
namespace Erdos272.Nested
open Finset Stock Intervals Erdos272.Star Gaps Core
open scoped Classical
variable {F A B I : Family} {f : Row → Row} {n a b x y d g z k i j l r m t u h c p q D E V : ℕ}
    {S T P Q U J K : Row}
open Vacant
variable {v w : ℕ}

lemma trim_arith (hu : 2*u ≤ n-1) (hc : 1 ≤ n) (hl : (2*n+3)^2 < 24*k)
    (hx : k+(u+1).choose 2 ≤ (u+1)*(n-u)) : False := by
  have he := Scale.product_sq (3*(u+1)) (2*n-3*u)
  rw [show 3*(u+1)+(2*n-3*u) = 2*n+3 by omega] at he
  have h1 := congrArg (·*(u+1)) (show (2*n-3*u)+3*u=2*n by omega)
  have h2 := congrArg ((u+1)*·) (show n-u+u=n by omega)
  linarith only [h1,h2,he,hl,twice_pairs (u+1),hx]

lemma box_bound (hf : IsArithInterSet n I) (hc : Centered I c)
    (ho : ∀ S ∈ I, Ordinary S) (hl : ∀ S ∈ I, v < #S) (hr : ∀ S ∈ I, #S+w ≤ n)
    (h0 : c ∈ Icc 1 n) (h1 : (2*n+3)^2 < 24*#I) :
    4*#I+(v+w)^2+(n-1-2*min (c-1) (n-c))^2 ≤ (n+1)^2 := by
  have h := mem_Icc.mp h0
  let u := min (c-1) (n-c)
  have hu : 2*u ≤ n-1 := by unfold u;omega
  have hR : c*(n+1-c) = (u+1)*(n-u) := by
    unfold u
    rcases le_total (c-1) (n-c) with hh|hh
    · rw [min_eq_left hh,show c-1+1=c by omega,show n-(c-1)=n+1-c by omega]
    rw [min_eq_right hh,show n-c+1=n+1-c by omega,show n-(n-c)=c by omega,mul_comm]
  have hum : u < c ∧ u+c ≤ n := by unfold u;omega
  have hv : v ≤ u := by
    by_contra! h
    have he := corners (v:=u) (w:=0) hf hc ho (fun _ hs ↦ h.trans (hl _ hs))
      (fun S hs ↦ by have := hr S hs;omega) hum.1 hum.2 (by omega) (by omega)
    rw [hR] at he
    exact trim_arith hu (by omega) h1 (by omega)
  have hw : w ≤ u := by
    by_contra! h
    have he := corners (v:=0) (w:=u) hf hc ho
      (fun S hs ↦ by have := hl S hs;omega) (fun S hs ↦ by have := hr S hs;omega)
      (by omega) (by omega) hum.1 hum.2
    rw [hR] at he
    exact trim_arith hu (by omega) h1 (by omega)
  have he := corners hf hc ho hl hr (by omega) (by omega) (by omega) (by omega)
  rw [hR] at he
  have hs : (v+w)^2 ≤ 2*v^2+2*w^2 := by linarith only [Scale.product_sq v w]
  have hh : 4*((u+1)*(n-u))+(n-1-2*u)^2 = (n+1)^2 := by
    have h2 : n-1-2*u+2*u+1=n := by omega
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (by omega : 2*u+1 ≤ n)
    rw [show n-1-2*u=z by omega,show n-u=u+1+z by omega,hz]
    ring
  change 4*#I+(v+w)^2+(n-1-2*u)^2 ≤ (n+1)^2
  linarith only [hh,hs,he,twice_pairs (v+1),twice_pairs (w+1),Nat.zero_le v,Nat.zero_le w]

lemma cushion {s : ℕ} (hn : 2*V+1 ≤ n)
    (hp : 4*k+s^2+(n-1-2*u)^2 ≤ (n+1)^2)
    (hd : 5*(n+1)^2 ≤ 20*k+(n-1-2*V)^2) : s+V ≤ u := by
  have he : (n-1-2*u+2*s)^2 ≤ 5*((n-1-2*u)^2+s^2) := by
    linarith only [Scale.product_sq (2*(n-1-2*u)) s]
  by_contra! h'
  have hu := Nat.pow_lt_pow_left (show n-1-2*V < n-1-2*u+2*s by omega) (by decide : 2 ≠ 0)
  linarith only [hp,hd,he,hu]

end Erdos272.Nested

