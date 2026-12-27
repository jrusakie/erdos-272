import Solution.Durable
import Solution.Homogeneous

namespace Erdos272.Cross.Solver
open Finset Balance Scale Erdos272.Star
variable {L R D m s Z u N n e t w l k i d b : ℕ}

lemma price_phi (hd : 1 ≤ d) (hu : d ≤ 12) (hb : b ≤ N) (t : ℕ) :
    M*phi (b/d+1) t ≤ part b t d + M*(2*(N/d)+1) := by
  have he : M*phi (b/d) t ≤ part b t d := by
    rw [part,← exact_rate hd hu,mul_assoc,← phi_scale]
    exact Nat.mul_le_mul_left _ (phi_mono_b (Nat.mul_div_le b d) _)
  have hh : phi (b/d+1) t ≤ phi (b/d) t+(2*(N/d)+1) := by
    have := (phi_b_next (b/d) t).2
    rw [show (b/d+1)^2=(b/d)^2+2*(b/d)+1 by ring] at this
    exact (show phi (b/d+1) t ≤ phi (b/d) t+(2*(b/d)+1) by omega).trans
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_div_right hb)) 1) _)
  exact (Nat.mul_le_mul_left M hh).trans (by rw [mul_add];exact Nat.add_le_add_right he _)

def tip (N d : ℕ) := if d=1 then 0 else 2*(N/d)+1

lemma tipped (hn : 1000 ≤ N) : total (tip N) 12 ≤ 5*N := by
  have he : ∀ i, 1 ≤ i → total (tip N) i + 2*N ≤ 2*Gaps.harmonic N i+i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => simp [total,tip,Gaps.harmonic]
    | succ i hi ih =>
      rw [total,tip,ite_eq_right (by omega : i+1 ≠ 1),Gaps.harmonic,sum_range_succ]
      unfold Gaps.harmonic at ih
      omega
  have hh := Stock.prefix_first 100 N 12
  rw [show Stock.accumInv 100 12 = 320 by decide +kernel] at hh
  have := he 12 (by decide)
  omega

lemma scale_slot (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hd : Relevant (L+R) D s d) (hu : d ≤ 12) :
    4*M*allowanceAt L R D m s d ≤
    (if d=1 then 0 else part (span e (L+R) L d) (s-2) d) + M*tip (L+R) d := by
  obtain ⟨h2,hD,_⟩ := hd
  have hn : d ≠ 1 := by omega
  have hb : span e (L+R) L d ≤ L+R := by unfold span;split <;> omega
  rw [ite_eq_right hn,tip,ite_eq_right hn]
  apply le_trans _ (price_phi (by omega) hu hb _)
  have ha : (if d<m then R/d else (L+R)/d+1) ≤ span e (L+R) L d/d+1 := by
    unfold span
    by_cases hv : (d=2 ∨ d=3) ∧ (e=0 ∨ d<e)
    · have hl := h.on_axis d hD (by unfold threshold;split <;> omega)
      rw [ite_eq_left hv,Nat.add_sub_cancel_left,ite_eq_left hl];omega
    rw [ite_eq_right hv]
    split
    · exact (Nat.div_le_div_right (Nat.le_add_left _ _)).trans (Nat.le_succ _)
    exact le_rfl
  have hv := c.triple
  have hv' : 1 ≤ D/d := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [one_mul];exact Nat.le_of_dvd ((by decide : 0 < 2).trans_le c.gap) hD)
  unfold allowanceAt
  rw [mul_comm 4,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 4 (area_mono ha hv'
    (show s-2+2 ≤ s by omega))).trans (scale_area _ _))

theorem scale_quota (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hn : 1000 ≤ L+R) :
    4*M*Z ≤ Scale.extra e (L+R) L (s-2) + 5*M*(L+R) := by
  classical
  let I := (segment 12).filter (Relevant (L+R) D s)
  let f := fun d ↦ if d=1 then 0 else part (span e (L+R) L d) (s-2) d
  have ht := duration hn c.triple c.stock
  have hi : ∀ d, Relevant (L+R) D s d → d ∈ I := fun d hd ↦
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) hd.1,twelve ht c.triple hd⟩,hd⟩
  apply (Nat.mul_le_mul_left (4*M) (c.quota I hi)).trans
  rw [mul_sum]
  apply le_trans (b:=∑ d ∈ I, (f d + M*tip (L+R) d))
  · exact sum_le_sum (fun d hd ↦ scale_slot c h (mem_filter.mp hd).2
      (mem_Icc.mp (mem_filter.mp hd).1).2)
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)).trans
  rw [sum_add_distrib,← mul_sum,← total_segment,← total_segment]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left M (tipped hn)).trans_eq (by ring)) _

end Erdos272.Cross.Solver
