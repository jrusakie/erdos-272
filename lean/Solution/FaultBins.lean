import Solution.FaultPartner
import Solution.Rare

namespace Erdos272.Faults
open Finset Intervals Erdos272.Star Scale Balance
open scoped Classical
variable {F H : Family} {n h x y z d k t : ℕ} {S : Row} {D : Finset Pair}

lemma split_factor (hd : 0 < d) (hu : d ∣ 2*t) :
    ∃ e, 0 < e ∧ (d=e ∨ d=2*e) ∧ e ∣ t := by
  obtain ⟨k,hk⟩ := hu
  rcases Nat.even_or_odd k with ⟨m,hm⟩|⟨m,hm⟩
  · rw [hm,mul_add] at hk
    exact ⟨_,hd,Or.inl rfl,m,by omega⟩
  have ht := hk
  rw [hm,mul_add,mul_one,mul_left_comm d 2 m] at hk
  have he : d = 2*(d/2) := by omega
  refine ⟨d/2,by omega,Or.inr he,k,?_⟩
  rw [he,mul_assoc] at ht
  omega

def binSites (h d : ℕ) : Row := {h-d,h+d,h-2*d,h+2*d}

def box (n h d : ℕ) :=
  ((binSites h d) ×ˢ aligned h d (Icc 1 n)).image fun p ↦ arc p.1 p.2

def bins (n h : ℕ) := (range n).biUnion fun i ↦ box n h (i+1)

lemma cover (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n) (hna : x ≠ h) (hy : y ∈ Icc 1 n)
    (hu : Nat.dist h x ∣ 2*Nat.dist h y) : arc x y ∈ bins n h := by
  obtain ⟨e,he,hd,hd'⟩ := split_factor (Nat.dist_pos_of_ne hna.symm) hu
  obtain ⟨hh1,hh2⟩ := mem_Icc.mp hh
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  unfold Nat.dist at hd
  have hx' : x ∈ binSites h e := by
    simp only [binSites,mem_insert,mem_singleton]
    omega
  have hy' : y ∈ aligned h e (Icc 1 n) := mem_filter.mpr ⟨hy,residue_iff.mpr hd'⟩
  refine mem_biUnion.mpr ⟨e-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel he]
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx',hy'⟩,rfl⟩

lemma box_size (n h : ℕ) (hd : 0 < d) : #(box n h d) ≤ 4*(n/d+2) := by
  have hu := aligned_upper 1 n h hd
  have h1 : #(aligned h d (Icc 1 n))-2 ≤ n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,Nat.mul_sub]
    omega
  have h2 : #(binSites h d) ≤ 4 := by
    unfold binSites
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (card_insert_le _ _).trans (by simp)
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul h2 (by omega)

theorem bins_size (n h : ℕ) : #(bins n h) ≤ 4*(Gaps.harmonic n n+2*n) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range n) (fun i _ ↦ box_size n h (Nat.succ_pos i))).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,Gaps.harmonic]
  simp only [Nat.succ_eq_add_one]
  omega

end Erdos272.Faults

