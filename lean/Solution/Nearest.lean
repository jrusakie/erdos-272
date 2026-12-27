import Solution.LastTrace
import Mathlib.Data.Nat.ModEq

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

lemma residue_iff : x % e = h % e ↔ e ∣ Nat.dist h x := by
  unfold Nat.dist
  rcases le_total x h with he|he
  · rw [Nat.sub_eq_zero_of_le he,add_zero]
    exact Nat.modEq_iff_dvd' he
  · rw [Nat.sub_eq_zero_of_le he,zero_add,eq_comm]
    exact Nat.modEq_iff_dvd' he

lemma path_divides (hp : path h d S x) : d ∣ Nat.dist h x := by
  unfold Nat.dist
  rcases hp with ⟨k,hk,_⟩|⟨k,hk,_⟩
  · exact ⟨k,by omega⟩
  · exact ⟨k,by omega⟩

lemma path_step (hp : path h d S x) (hne : x ≠ h) :
    0 < d ∧ ∃ w ∈ S, Nat.dist h w = d := by
  have hd := Nat.pos_of_dvd_of_pos (path_divides hp) (by unfold Nat.dist;omega)
  refine ⟨hd,?_⟩
  rcases hp with ⟨k,hk,hp⟩|⟨k,hk,hp⟩
  · have hk' : 1 ≤ k := by by_contra! h;rw [show k=0 by omega,mul_zero] at hk;omega
    have hu := Nat.mul_le_mul_left d hk'
    have hw := hp 1 hk'
    rw [mul_one] at hw hu
    exact ⟨h-d,hw,by unfold Nat.dist;omega⟩
  · have hk' : 1 ≤ k := by by_contra! h;rw [show k=0 by omega,mul_zero] at hk;omega
    have hw := hp 1 hk'
    rw [mul_one] at hw
    exact ⟨h+d,hw,by unfold Nat.dist;omega⟩

lemma off_nearest (hx : x % e ≠ h % e)
    (hmin : ∀ z ∈ S, z % e ≠ h % e → Nat.dist h x ≤ Nat.dist h z)
    (hp : path h d S x) : d = Nat.dist h x := by
  have hne : x ≠ h := fun hxh ↦ hx (hxh ▸ rfl)
  obtain ⟨_,w,hw,heq⟩ := path_step hp hne
  have hw' : w % e ≠ h % e := by
    intro he
    have hr := residue_iff.mp he
    rw [heq] at hr
    exact hx (residue_iff.mpr (hr.trans (path_divides hp)))
  exact le_antisymm (Nat.le_of_dvd (by unfold Nat.dist;omega) (path_divides hp))
    ((hmin w hw hw').trans_eq heq)

lemma path_self (hh : h ∈ S) (d : ℕ) : path h d S h :=
  Or.inr ⟨0,by simp,fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj];simpa⟩

lemma path_one (hh : h ∈ S) (hx : x ∈ S) : path h (Nat.dist h x) S x := by
  unfold Nat.dist
  rcases le_total x h with hl|hl
  · left
    refine ⟨1,by rw [mul_one];omega,?_⟩
    intro j hj
    interval_cases j
    · simpa
    · rw [mul_one,show h-(h-x+(x-h))=x by omega]
      exact hx
  · right
    refine ⟨1,by rw [mul_one];omega,?_⟩
    intro j hj
    interval_cases j
    · simpa
    · rw [mul_one,show h+(h-x+(x-h))=x by omega]
      exact hx

lemma obstruction (hb : S ⊆ Icc 1 n) (hh : h ∈ S) (hx : x ∈ S)
    (hne : x ≠ h) (hg : ¬ Good S) :
    ∃ y ∈ S, y ≠ h ∧ x ≠ y ∧ ¬ path h (Nat.dist h x) S y := by
  by_contra! hbad
  have hu : ∀ y ∈ S, path h (Nat.dist h x) S y := by
    intro y hy
    by_cases he : y = h
    · subst y
      exact path_self hh _
    by_cases he' : x=y
    · subst y
      exact path_one hh hx
    exact hbad y hy he he'
  have hd : 0 < Nat.dist h x := by unfold Nat.dist;omega
  obtain ⟨l,r,hl,_,_,he⟩ := paths_grid hb hh hx hne hd hu
  exact hg (he.symm ▸ Wu.grid_good hd hl)

lemma off_fault (hc : protectedCut H D h) (hs : S ∈ H) (hb : S ⊆ Icc 1 n)
    (hh : h ∈ S) (hg : ¬ Good S) (ho : ∃ z ∈ S, z % e ≠ h % e) :
    ∃ p ∈ faults S h D, ¬ blocked h e p := by
  obtain ⟨z,hz,he⟩ := ho
  let R := S.filter fun w ↦ w % e ≠ h % e
  have hn : R.Nonempty := ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image R (Nat.dist h) hn
  obtain ⟨hx',hx0⟩ := mem_filter.mp hx
  have hn' : x ≠ h := fun hxh ↦ hx0 (hxh ▸ rfl)
  obtain ⟨y,hy,hy0,hxy,hp⟩ := obstruction hb hh hx' hn' hg
  have hw : ¬ witnessed h S x y := by
    rintro ⟨A,ha,hA,hhA,hxA,hyA⟩
    obtain ⟨d,hpaths⟩ := good_paths hA ha hhA
    have heq := off_nearest hx0 (fun i hi hi' ↦ hmin i (mem_filter.mpr ⟨hi,hi'⟩)) (hpaths _ hxA)
    exact hp (heq ▸ hpaths _ hyA)
  rcases lt_or_gt_of_ne hxy with hl|hl
  · exact exposed hc hs (mem_edges.mpr ⟨hx',hy,hl⟩) hn' hy0 hw (fun ht ↦ hx0 ht.1)
  · exact exposed hc hs (mem_edges.mpr ⟨hy,hx',hl⟩) hy0 hn'
      (fun hw' ↦ hw (witness_swap hw')) (fun ht ↦ hx0 ht.2)

end Erdos272.Scale
