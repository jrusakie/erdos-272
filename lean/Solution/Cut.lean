import Solution.Windows

namespace Erdos272.Star
open Finset

/-- D is a list of reserved pairs on the right of h. The second requirement
    on a reserved pair is imposed only on rows containing both endpoints. -/
structure Cut (H : Family) (D : Finset Pair) (h c : ℕ) : Prop where
  right : h < c
  reach : ∀ S ∈ H, ∃ y ∈ S, c ≤ y
  position : ∀ p ∈ D, h < p.1 ∧ p.1 < c ∧ c < p.2
  inside : ∀ p ∈ D, ∀ S ∈ H, p ∈ edges S →
    (∃ z ∈ S, p.1 < z ∧ z < p.2) ∧ Good (S ∩ Icc p.1 p.2)

def allowed (h : ℕ) (D : Finset Pair) (p : Pair) : Prop :=
  p.1 ≠ h ∧ p.2 ≠ h ∧ p ∉ D

instance (h : ℕ) (D : Finset Pair) (p : Pair) : Decidable (allowed h D p) := by
  unfold allowed
  infer_instance

variable {S : Row} {H : Family} {h c x y w z : ℕ} {D : Finset Pair}

lemma descending (hg : Good S) (hy : y ∈ S) :
    ∃ d, ∀ x ∈ S, x ≤ y → ∃ k, x+d*k = y ∧ ∀ j ≤ k, y-d*j ∈ S := by
  obtain ⟨d,hp⟩ := good_paths hg (Subset.refl _) hy
  refine ⟨d,fun x hx hxy ↦ ?_⟩
  rcases hp x hx with ha|⟨k,hk,_⟩
  · exact ha
  · refine ⟨0,by omega,?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    simpa

lemma close_step (hg : Good S) (hh : h ∈ S) (hw : w ∈ S) (hy : y ∈ S)
    (hx : h ≤ x) (hxy : x < y) (hwy : w < y) (hd : y-w ∣ y-x) : x ∈ S := by
  obtain ⟨e,he⟩ := descending hg hy
  obtain ⟨i,hi,hpath⟩ := he h hh (by omega)
  obtain ⟨j,hj,_⟩ := he w hw hwy.le
  have ep : 0 < e := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.zero_mul] at hj
    omega
  have ed : e ∣ y-w := ⟨j,by omega⟩
  obtain ⟨k,hk⟩ := ed.trans hd
  have hki := Nat.le_of_mul_le_mul_left (show e*k ≤ e*i by omega) ep
  have hm := hpath k hki
  rw [show y-e*k=x by omega] at hm
  exact hm

/-- If x and y enclose a compulsory contact, go back one term from y. -/
lemma penultimate (hg : Good (S ∩ Icc x y)) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hxz : x < z) (hzy : z < y) :
    ∃ w ∈ S, x < w ∧ w < y ∧ (y-w ∣ y-x) ∧
        ∀ t ∈ S, w < t → t < y → False := by
  have yu : y ∈ S ∩ Icc x y := mem_inter.mpr ⟨hy,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨d,he⟩ := descending hg yu
  obtain ⟨i,hi,_⟩ := he x (mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩) (by omega)
  obtain ⟨j,hj,hp⟩ := he z (mem_inter.mpr ⟨hz,mem_Icc.mpr ⟨hxz.le,hzy.le⟩⟩) hzy.le
  have hd : 0 < d := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.zero_mul] at hj
    omega
  have hj1 : 1 ≤ j := by
    by_contra! h0
    rw [show j=0 by omega,Nat.mul_zero] at hj
    omega
  have hw := (mem_inter.mp (hp 1 hj1)).1
  rw [Nat.mul_one] at hw
  have hle : d ≤ d*j := by simpa using Nat.mul_le_mul_left d hj1
  refine ⟨y-d,hw,by omega,by omega,?_,?_⟩
  · rw [show y-(y-d)=d by omega]
    exact ⟨i,by omega⟩
  · intro t ht hwt hty
    obtain ⟨k,hk,_⟩ := he t (mem_inter.mpr ⟨ht,mem_Icc.mpr ⟨by omega,hty.le⟩⟩) hty.le
    have hk1 : 1 ≤ k := by
      by_contra! h0
      rw [show k=0 by omega,Nat.mul_zero] at hk
      omega
    have hle' : d ≤ d*k := by simpa using Nat.mul_le_mul_left d hk1
    omega

def witnessed (h : ℕ) (S : Row) (x y : ℕ) :=
  ∃ A ⊆ S, Good A ∧ h ∈ A ∧ x ∈ A ∧ y ∈ A

lemma restore (hc : Cut H D h c) (hs : S ∈ H)
    (he : ∀ p ∈ edges S, allowed h D p → witnessed h S p.1 p.2)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) (hx0 : x ≠ h) (hy0 : y ≠ h) :
    witnessed h S x y := by
  have hp := mem_edges.mpr ⟨hx,hy,hxy⟩
  by_cases hd : (x,y) ∈ D
  · obtain ⟨⟨z,hz,hxz,hzy⟩,hg⟩ := hc.inside _ hd _ hs hp
    obtain ⟨w,hw,hxw,hwy,hdiv,hgap⟩ := penultimate hg hx hy hz hxz hzy
    have hx1 : h < x := (hc.position _ hd).1
    have hp' := mem_edges.mpr ⟨hw,hy,hwy⟩
    have hn : (w,y) ∉ D := by
      intro hw'
      obtain ⟨t,ht,hwt,hty⟩ := (hc.inside _ hw' _ hs hp').1
      exact hgap t ht hwt hty
    obtain ⟨A,ha,hA,hh,hw',hy'⟩ := he _ hp' ⟨(hx1.trans hxw).ne',hy0,hn⟩
    exact ⟨A,ha,hA,hh,close_step hA hh hw' hy' hx1.le hxy hwy hdiv,hy'⟩
  · exact he _ hp ⟨hx0,hy0,hd⟩

end Erdos272.Star
