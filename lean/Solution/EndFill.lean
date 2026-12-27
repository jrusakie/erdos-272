import Solution.EndGrid
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}
open Scale
variable {i j r t p g : ℕ}


lemma choose_left (hk : 0 < k) (hq : 0 < r) (hd : 0 < d)
    (hb : b=a+d*k) (hy : y=b+d*r) :
    ∃ j ≤ k, a+d*j < b ∧ 2*(a+d*j) < a+y ∧
      ∀ p : ℕ, p ∣ b-(a+d*j) → p ∣ y-b → p ∣ d := by
  let j := (k-1)%r
  have hj : j < r := Nat.mod_lt _ hq
  have hj' : j ≤ k-1 := Nat.mod_le _ _
  have := Nat.mul_lt_mul_of_pos_left hj hd
  have := Nat.mul_lt_mul_of_pos_left (show j < k by omega) hd
  refine ⟨j,by omega,by omega,by omega,?_⟩
  intro p h₁ h₂
  let v := (k-1)/r
  have ht : k = j+r*v+1 := by
    have := Nat.mod_add_div (k-1) r
    unfold j v
    omega
  have he : b-(a+d*j) = (y-b)*v+d := by
    rw [hy,Nat.add_sub_cancel_left,hb,ht,mul_add,mul_one,mul_add,← mul_assoc]
    omega
  have hc := Nat.dvd_sub h₁ (dvd_mul_of_dvd_left h₂ v)
  rwa [he,Nat.add_sub_cancel_left] at hc

namespace Start
variable (c₀ : Start S b a d)
include c₀

lemma extend (ha : a < b) (hy : y ∈ S) (hu : b < y)
    (hz : b ≤ z) (hl : z ≤ y) (hr : z%d=a%d) : z ∈ S := by
  obtain ⟨k,hk,hb,hm⟩ := c₀.stem ha
  have hd := c₀.pos
  have he : y%d=b%d := (c₀.grid ha hy).trans (c₀.on_grid ha).symm
  obtain ⟨r,hry⟩ := Duel.displace he hu.le
  have hr' : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hry
    omega
  obtain ⟨j,hj,hx,h2,hdiv⟩ := choose_left hk hr' hd hb hry
  have ht : ¬ Tail S (a+d*j,y) := by
    rintro ⟨t,ht,_,h⟩
    change t+y=2*(a+d*j) at h
    have := c₀.low t ht
    omega
  obtain ⟨P,hP,hg,hb',hx',hy'⟩ :=
    c₀.quiet _ (hm j hj) y hy (hx.trans hu) hx.ne hu.ne' ht
  obtain ⟨p,hp,hL⟩ := line_exists (three_points hx' hb' hy' hx hu) hg
  have hpd := hdiv p ((Nat.modEq_iff_dvd' hx.le).mp (same_residue hL hx' hb'))
    ((Nat.modEq_iff_dvd' hu.le).mp (same_residue hL hb' hy'))
  have hv := site_bounds hb'
  have hw := site_bounds hy'
  have hw' : Nat.ModEq d z b := hr.trans (c₀.on_grid ha).symm
  exact hP (interval hL hp (by omega) (by omega) ((show z%p=b%p from hw'.of_dvd hpd).trans
    (same_residue hL hb' (first_mem ⟨_,hb'⟩))))

lemma grounded (ha : a < b) (hy : y ∈ S) : path a d S y := by
  obtain ⟨k,_,hb,hm⟩ := c₀.stem ha
  have hd := c₀.pos
  obtain ⟨j,he⟩ := Duel.displace (c₀.grid ha hy) (c₀.low _ hy)
  refine .inr ⟨j,he.symm,?_⟩
  intro i hi
  rcases le_or_gt i k with hu|hu
  · exact hm i hu
  have := Nat.mul_lt_mul_of_pos_left hu hd
  have := Nat.mul_le_mul_left d hi
  exact c₀.extend ha hy (by omega) (by omega) (by omega) (Nat.add_mul_mod_self_left a d i)

end Start
end Erdos272.EndTransfer
