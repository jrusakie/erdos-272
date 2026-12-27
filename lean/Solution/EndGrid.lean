import Solution.EndQuiet
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}
open Scale
variable {i j r t p g : ℕ}


def Deviant (S : Row) (b a d : ℕ) :=
  S.filter (fun y ↦ y < b ∧ y%d ≠ a%d)

lemma last_step (h : witnessed b S x y) (hx : x < y) (hy : y ∈ Deviant S b a d)
    (hb : b%d = a%d) (hm : ∀ z ∈ Deviant S b a d, z ≤ y) :
    (b-y) ∣ b-x ∧ x+(b-y) ∈ S := by
  obtain ⟨P,hP,hg,hb',hx',hy'⟩ := h
  obtain ⟨_,hyb,hyoff⟩ := mem_filter.mp hy
  obtain ⟨k,hk,hL⟩ := line_exists (three_points hx' hy' hb' hx hyb) hg
  have hd : k ∣ b-y := (Nat.modEq_iff_dvd' hyb.le).mp (same_residue hL hy' hb')
  have hu := Nat.le_of_dvd (show 0 < b-y by omega) hd
  have hv := site_bounds hx'
  have hw := site_bounds hb'
  have he : b-k ∈ P := by
    refine interval hL hk (by omega) (by omega) ?_
    have hl : Nat.ModEq k (b-k) b :=
      (Nat.modEq_iff_dvd' (show b-k ≤ b by omega)).mpr (by rw [show b-(b-k)=k by omega])
    exact (show (b-k)%k=b%k from hl).trans (same_residue hL hb' (first_mem ⟨_,hb'⟩))
  have hi : b-k ∈ Deviant S b a d := by
    refine mem_filter.mpr ⟨hP he,by omega,?_⟩
    intro ht
    have hh : d ∣ k := by
      have := (Nat.modEq_iff_dvd' (show b-k ≤ b by omega)).mp (ht.trans hb.symm)
      rwa [show b-(b-k)=k by omega] at this
    exact hyoff ((show y%d = b%d from (Nat.modEq_iff_dvd' hyb.le).mpr (hh.trans hd)).trans hb)
  have := hm _ hi
  rw [show b-y=k by omega]
  refine ⟨(Nat.modEq_iff_dvd' (hx.trans hyb).le).mp (same_residue hL hx' hb'),?_⟩
  apply hP
  apply interval hL hk (by omega) (by omega)
  rw [Nat.add_mod_right]
  exact same_residue hL hx' (first_mem ⟨_,hx'⟩)

namespace Start
variable (c₀ : Start S b a d)
include c₀

lemma left_grid (ha : a < b) (hy : y ∈ S) (hl : y ≤ b) : y%d = a%d := by
  have hd := c₀.pos
  have hb := c₀.on_grid ha
  by_contra hn
  have hh : y ∈ Deviant S b a d :=
    mem_filter.mpr ⟨hy,lt_of_le_of_ne hl (fun e ↦ hn (e.symm ▸ hb)),hn⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image (Deviant S b a d) id ⟨_,hh⟩
  obtain ⟨hs,hz',hn⟩ := mem_filter.mp hz
  have hu : a < z := lt_of_le_of_ne (c₀.low z hs) (by intro h;subst z;contradiction)
  have hv : a+d < z := lt_of_le_of_ne (c₀.next.2.2 z hs hu) (by
    intro h;subst z;rw [Nat.add_mod_right] at hn;contradiction)
  have he : z ≠ a+2*d := by intro h;rw [h,mul_comm 2,Nat.add_mul_mod_self_left] at hn;contradiction
  have hi := c₀.quiet _ c₀.next.2.1 z hs hv (by omega) hz'.ne (pair_clear c₀.next c₀.low he)
  obtain ⟨h1,h2⟩ := last_step (c₀.left_hit ha hs hu hz'.ne) hu hz hb hmax
  have h3 := (last_step hi hv hz hb hmax).1
  have hj : (b-z) ∣ d := by
    have := Nat.dvd_sub h1 h3
    rwa [show b-a-(b-(a+d))=d by omega] at this
  have hu' := Nat.le_of_dvd hd hj
  have := c₀.next.2.2 _ h2 (by omega)
  have hu'' : d ∣ b-z := by rw [show b-z=d by omega]
  exact hn ((show z%d=b%d from (Nat.modEq_iff_dvd' hz'.le).mpr hu'').trans hb)

lemma grid (ha : a < b) (hy : y ∈ S) : y%d = a%d := by
  rcases le_or_gt y b with hl|hu
  · exact c₀.left_grid ha hy hl
  obtain ⟨P,hP,hg,hb',ha',hy'⟩ := c₀.left_hit ha hy (ha.trans hu) hu.ne'
  obtain ⟨k,hk,hL⟩ := line_exists (three_points ha' hb' hy' ha hu) hg
  have hd : k ∣ b-a := (Nat.modEq_iff_dvd' ha.le).mp (same_residue hL ha' hb')
  have := Nat.le_of_dvd (show 0 < b-a by omega) hd
  have := site_bounds ha'
  have := site_bounds hy'
  have hx : a+k ∈ P := interval hL hk (by omega) (by omega) (by
    rw [Nat.add_mod_right];exact same_residue hL ha' (first_mem ⟨_,ha'⟩))
  have he := c₀.left_grid ha (hP hx) (by omega)
  have hdk : d ∣ k := by
    have h := (Nat.modEq_iff_dvd' (show a ≤ a+k by omega)).mp he.symm
    simpa using h
  exact (show Nat.ModEq k y a from same_residue hL hy' ha').of_dvd hdk

end Start
end Erdos272.EndTransfer
