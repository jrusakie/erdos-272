import Solution.DoublePath

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {n h x y z d m k : ℕ} {S : Row}

lemma choose_odd (hm : 4 ≤ m) : ∃ k, 2 ≤ k ∧ k ≤ 2*m-2 ∧ k.Coprime (2*m) := by
  let k := if m%2=0 then m-1 else m-2
  have ht : 2 ≤ k ∧ k ≤ 2*m-2 ∧ k%2=1 ∧ (2*m-2*k=2 ∨ 2*m-2*k=4) := by
    unfold k
    split <;> omega
  refine ⟨k,ht.1,ht.2.1,?_⟩
  let g := k.gcd (2*m)
  have hg : g ∣ k := Nat.gcd_dvd_left _ _
  have hx : g ∣ (2*m-2*k) := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right hg 2)
  have h4 : g ∣ 4 := by
    rcases ht.2.2.2 with he|he <;> rw [he] at hx
    · exact hx.trans (by decide)
    exact hx
  have hp := Nat.pos_of_dvd_of_pos h4 (by decide)
  have hle := Nat.le_of_dvd (by decide : 0 < 4) h4
  change g=1
  interval_cases g <;> omega

lemma Lone.shape (a : Lone h x y d S) (hb : S ⊆ Icc 1 n) :
    (Nat.dist h y=2*d ∧ (x<h ∧ h<y ∨ h<x ∧ y<h) ∧ 2*d<h ∧ h+2*d≤n) ∨
    ((Nat.dist h y=4*d ∨ Nat.dist h y=6*d) ∧ (x<h ∧ y<h ∨ h<x ∧ h<y)) := by
  obtain ⟨m,he⟩ := path_divides a.even_path
  have hp := a.pos
  have hx := a.value
  have hy := a.ny
  have ht : 0 < m := by
    by_contra! h
    rw [show m=0 by omega,mul_zero] at he
    unfold Nat.dist at he
    omega
  have hm : m ≤ 3 := by
    by_contra! h
    obtain ⟨k,hk,h1,hco⟩ := choose_odd h
    exact a.no_coprime he (by omega) hk h1 hco
  by_cases h : m=1
  · rw [h,mul_one] at he
    obtain ⟨z,hz,hzy,hz'⟩ := a.second
    have hu := a.side hz (by intro h;rw [h,Nat.dist_self] at hz';omega) hzy
    have hy' := mem_Icc.mp (hb a.hy)
    have hv := mem_Icc.mp (hb hz)
    unfold Nat.dist at he hz' ⊢
    left
    omega
  right
  obtain ⟨_,_,_,_,hu⟩ := a.penult he (by omega)
  refine ⟨?_,hu⟩
  rcases (show m=2 ∨ m=3 by omega) with rfl|rfl <;> omega

end Erdos272.Scale
