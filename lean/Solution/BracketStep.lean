import Solution.InteriorRank
import Solution.EndFault

namespace Erdos272.Bracket
open Finset Diagram Diagram.Interior Intervals Stock Core Erdos272.Star Scale Wu
open scoped Classical
variable {F H G J A B : Family} {n a b h x y z d k l i j p g t u v r : ℕ}
  {S T U R P Q : Row} {e : Cord} {w : Row → ℚ} {s : ℚ} {c : Row → Cord → ℚ}

lemma stretch (hd : 0 < d) (hp : path h d S x) (hx : k ∣ Nat.dist h x)
    (hk : d ∣ k) : path h k S x := by
  obtain ⟨j,rfl⟩ := hk
  obtain ⟨i,hi⟩ := hx
  rw [mul_assoc] at hi
  unfold Nat.dist at hi
  rcases hp with ⟨l,hl,he⟩|⟨l,hl,he⟩
  · have hj : j*i=l := Nat.eq_of_mul_eq_mul_left hd (by omega)
    left
    refine ⟨i,by rw [mul_assoc,hj];omega,?_⟩
    intro m hm
    rw [mul_assoc]
    exact he _ ((Nat.mul_le_mul_left j hm).trans_eq hj)
  · have hj : j*i=l := Nat.eq_of_mul_eq_mul_left hd (by omega)
    right
    refine ⟨i,by rw [mul_assoc,hj];omega,?_⟩
    intro m hm
    rw [mul_assoc]
    exact he _ ((Nat.mul_le_mul_left j hm).trans_eq hj)

lemma path_witness (hb : S ⊆ Icc 1 n) (hh : h ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hx' : x ≠ h) (hd : 0 < d) (hp : path h d S x) (hq : path h d S y) :
    witnessed h S x y := by
  have ha : h ∈ axis S h d := mem_filter.mpr ⟨hh,path_self hh d⟩
  have hb' : x ∈ axis S h d := mem_filter.mpr ⟨hx,hp⟩
  obtain ⟨l,r,hl,_,_,he⟩ := paths_grid ((axis_sub _ _ _).trans hb) ha hb' hx' hd
    (fun _ hz ↦ axis_path hz)
  exact ⟨axis S h d,axis_sub _ _ _,he.symm ▸ grid_good hd hl,ha,hb',mem_filter.mpr ⟨hy,hq⟩⟩

lemma pitch_dvd (hx : path h d S x) (hy : path h d S (x+g)) : d ∣ g := by
  have he := (residue_iff.mpr (path_divides hx)).trans (residue_iff.mpr (path_divides hy)).symm
  have hh : d ∣ (x+g)-x := (Nat.modEq_iff_dvd' (Nat.le_add_right x g)).mp he
  simpa using hh

lemma join (hs : S ⊆ Icc 1 n) (hx : x ≠ h) (hy : y ≠ h)
    (h1 : witnessed h S x (x+d)) (h2 : witnessed h S z (z+d))
    (hz : z+d=y) (he : d ∣ Nat.dist x y) : witnessed h S x y := by
  subst y
  obtain ⟨P,hp,hpg,hh,hx1,hx2⟩ := h1
  obtain ⟨Q,hq,hqg,hh',hz1,hz2⟩ := h2
  obtain ⟨u,hu⟩ := good_paths hpg hp hh
  obtain ⟨v,hv⟩ := good_paths hqg hq hh'
  have hu0 := (path_step (hu x hx1) hx).1
  have hv0 := (path_step (hv _ hz2) hy).1
  have hud := pitch_dvd (hu x hx1) (hu _ hx2)
  have hvd := pitch_dvd (hv z hz1) (hv _ hz2)
  have hu1 := path_divides (hu x hx1)
  have hv1 := path_divides (hv _ hz2)
  have hu2 := residue_iff.mp ((residue_iff.mpr (hud.trans he)).trans (residue_iff.mpr hu1))
  have hv2 := residue_iff.mp ((residue_iff.mpr (hvd.trans he)).symm.trans (residue_iff.mpr hv1))
  exact path_witness hs (hp hh) (hp hx1) (hq hz2) hx (Nat.lcm_pos hu0 hv0)
    (stretch hu0 (hu _ hx1) (Nat.lcm_dvd hu1 hv2) (Nat.dvd_lcm_left u v))
    (stretch hv0 (hv _ hz2) (Nat.lcm_dvd hu2 hv1) (Nat.dvd_lcm_right u v))

end Erdos272.Bracket
