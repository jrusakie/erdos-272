import Solution.LoneFault

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {n h x y z d i j m k : ℕ} {S : Row}

lemma on_path (hd : 0 < d) (hp : path h d S y)
    (hu : d*i ≤ Nat.dist h y) :
    ∃ z ∈ S, Nat.dist h z = d*i ∧ (z ≤ h ∧ y ≤ h ∨ h ≤ z ∧ h ≤ y) := by
  unfold Nat.dist at *
  rcases hp with ⟨k,hk,hp⟩|⟨k,hk,hp⟩
  · have hi : i ≤ k := Nat.le_of_mul_le_mul_left (by omega) hd
    exact ⟨_,hp i hi,by omega,by omega⟩
  · have hi : i ≤ k := Nat.le_of_mul_le_mul_left (by omega) hd
    exact ⟨_,hp i hi,by omega,by omega⟩

namespace Lone
variable (a : Lone h x y d S)
include a

lemma second : ∃ z ∈ S, z ≠ y ∧ Nat.dist h z = 2*d := by
  obtain ⟨v,hv,hn,hx,hy⟩ := fourth_site a.large a.nx a.ny a.ne
  have hp := (a.other v hv hn hx hy).1
  obtain ⟨r,hr,hv',_⟩ := a.further hv hn hx hy
  have hlt : d < Nat.dist h v := hr.trans_le
    (Nat.le_of_dvd (by unfold Nat.dist;omega) hv')
  have hu : d*2 ≤ Nat.dist h v := by
    obtain ⟨k,hk⟩ := path_divides hp
    rw [hk] at hlt ⊢
    exact Nat.mul_le_mul_left _ (by by_contra! h; interval_cases k <;> simp at hlt)
  rcases eq_or_lt_of_le hu with he|hl
  · exact ⟨v,hv,hy,by omega⟩
  obtain ⟨z,hz,he,hp⟩ := second_step hp (by omega)
  exact ⟨z,hz,fun h ↦ a.fail (h ▸ hp),he⟩

lemma even_path : path h (2*d) S y := by
  obtain ⟨z,hz,hy,he⟩ := a.second
  have hd := a.pos
  have hx := a.value
  have hn : z ≠ h := by intro e;rw [e,Nat.dist_self] at he;omega
  obtain ⟨r,hr,hv,hp⟩ := a.further hz hn (by intro e;rw [e] at he;omega) hy
  rw [he] at hv
  obtain ⟨k,hk⟩ := hv
  have hk1 : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have heq : r = 2*d := by
    interval_cases k <;> first | (rw [mul_one] at hk;omega) | (rw [mul_zero] at hk;omega)
  exact heq ▸ hp

lemma penult (he : Nat.dist h y = 2*d*m) (hm : 2 ≤ m) :
    ∃ z ∈ S, Nat.dist h z = d*(2*m-2) ∧ path h d S z ∧
      (x < h ∧ y < h ∨ h < x ∧ h < y) := by
  have hd := a.pos
  have hx := a.value
  have hne := a.ny
  have hb : 2*d*(m-1)+2*d=2*d*m := by rw [← Nat.mul_succ, show (m-1).succ=m by omega]
  have hu : 2*d ≤ 2*d*(m-1) := by simpa using Nat.mul_le_mul_left (2*d) (show 1 ≤ m-1 by omega)
  obtain ⟨z,hz,hz',hs⟩ := on_path (i:=m-1) (show 0<2*d by omega) a.even_path (by omega)
  have hn : z ≠ h := by intro e;rw [e,Nat.dist_self] at hz';omega
  have hz1 : z ≠ y := by intro e;rw [e] at hz';omega
  have hz2 : z ≠ x := by intro e;rw [e] at hz';omega
  have := a.side hz hn hz1
  refine ⟨z,hz,?_,(a.other _ hz hn hz2 hz1).1,by omega⟩
  rw [hz',show 2*m-2=2*(m-1) by omega]
  ring

lemma no_coprime (he : Nat.dist h y = 2*d*m) (hm : 2 ≤ m)
    (hk : 2 ≤ k) (hle : k ≤ 2*m-2) (hco : k.Coprime (2*m)) : False := by
  have hd := a.pos
  obtain ⟨z,_,he',hp,_⟩ := a.penult he hm
  obtain ⟨w,hw,hv,_⟩ := on_path (i:=k) hd hp
    (he'.symm ▸ Nat.mul_le_mul_left d hle)
  have h1 := Nat.mul_le_mul_left d hk
  have h2 := Nat.mul_lt_mul_of_pos_left (show k < 2*m by omega) hd
  rw [show d*(2*m)=2*d*m by ring] at h2
  have h3 := a.value
  obtain ⟨r,hr,hv',hp'⟩ := a.further hw (by intro h;rw [h,Nat.dist_self] at hv;omega)
    (by intro h;rw [h] at hv;omega) (by intro h;rw [h] at hv;omega)
  have h4 := Nat.dvd_gcd hv' (path_divides hp')
  rw [hv,he,show 2*d*m=d*(2*m) by ring,Nat.gcd_mul_left,hco.gcd_eq_one,mul_one] at h4
  exact hr.not_ge (Nat.le_of_dvd hd h4)

end Lone
end Erdos272.Scale
