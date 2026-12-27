import Solution.FlowBoard
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

lemma triangle_tip (u t : ℕ) :
    4*area (u+1) 0 (t+2) ≤ phi u t + 4*(u-t) := by
  let v := u-t
  let w := u-2*t
  have he := phi_eq u t
  have hv : (v+1)*v=v^2+v := by ring
  have hw : w^2 ≤ 4*((w-1)^2/4)+2*w := by
    rcases Nat.eq_zero_or_pos w with h0|h1
    · simp [h0]
    have h2 : (w-1)^2 ≤ 4*((w-1)^2/4)+1 := by
      rcases Nat.even_or_odd (w-1) with ⟨j,hj⟩|⟨j,hj⟩
      · rw [hj,show (j+j)^2=4*j^2 by ring];omega
      · rw [hj,show (2*j+1)^2=4*(j^2+j)+1 by ring];omega
    have h3 : w^2+1=(w-1)^2+2*w := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h1
      rw [hj,show 1+j-1=j by omega];ring
    omega
  have hi := Nat.mul_le_mul_right (u-t) (show u+1-t ≤ u-t+1 by omega)
  unfold v at hv
  unfold w at hw
  rw [area]
  rw [max_eq_right (by omega : 0+1 ≤ t+2),
    show u+1+2-(t+2)=u+1-t by omega,show u+1+1-(t+2)=u-t by omega,
    show u+1+0+2-2*(t+2)=u-2*t-1 by omega]
  have hwv := Nat.mul_le_mul_left 2 (show w ≤ v by unfold w v;omega)
  unfold v w at hwv
  omega

def bonusCost (N d : ℕ) := if d=1 then 0 else 4*(N/d-81*N/1000)

lemma tip_bound (hn : 5000 ≤ N) : total (bonusCost N) 12 ≤ 5*N := by
  have he : ∀ i, 1 ≤ i → i ≤ 12 →
      total (bonusCost N) i + 4*N + 4*(i-1)*(81*N/1000) ≤ 4*harmonic N i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => simp [total,bonusCost,harmonic]
    | succ i hi ih =>
      intro hq
      have hb : 81*N/1000 ≤ N/(i+1) :=
        le_trans (show 81*N/1000 ≤ N/12 by omega) (Nat.div_le_div_left hq (by omega))
      specialize ih (by omega)
      rw [total,bonusCost,ite_eq_right (by omega : i+1 ≠ 1),harmonic,sum_range_succ,
        show 4*(i+1-1) = 4*(i-1)+4 by omega,add_mul]
      unfold harmonic at ih
      omega
  have hh := Stock.prefix_first 100000 N 12
  rw [show Stock.accumInv 100000 12 = 310330 by decide +kernel] at hh
  have := he 12 (by decide) (by decide)
  omega

lemma tip_step (hb : b ≤ N) (ht : 81*N ≤ 1000*t) (hd : 2 ≤ d) (hu : d ≤ 12) :
    4*M*area (b/d+1) 0 (t+2) ≤ part b t d + M*bonusCost N d := by
  have he : M*phi (b/d) t ≤ part b t d := by
    rw [part,← exact_rate (by omega) hu,mul_assoc,← phi_scale]
    exact Nat.mul_le_mul_left _ (phi_mono_b (Nat.mul_div_le b d) _)
  have hw : 4*(b/d-t) ≤ bonusCost N d := by
    rw [bonusCost,ite_eq_right (by omega : d ≠ 1)]
    have := Nat.div_le_div_right (c:=d) hb
    omega
  rw [mul_comm 4,mul_assoc]
  apply (Nat.mul_le_mul_left M (triangle_tip (b/d) t)).trans
  rw [mul_add]
  exact Nat.add_le_add he (Nat.mul_le_mul_left _ hw)

lemma Root.scaled (p : Root N h F) (hf : Side N h L F) (he : Branch F h e)
    (ht : 81*N ≤ 1000*t) (hs : ∀ S ∈ secondary F h, t+2 ≤ #S) :
    4*M*#(secondary F h) ≤ Scale.extra e N L t + 5*M*N := by
  let f := fun d ↦ if d=1 then 0 else part (Scale.span e N L d) t d
  apply (Nat.mul_le_mul_left _ (p.cap hf he hs)).trans
  rw [mul_sum]
  apply le_trans (b:=∑ d ∈ Icc 2 12, (f d + M*bonusCost N d))
  · apply sum_le_sum
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    rw [show f d = part (Scale.span e N L d) t d from ite_eq_right (by omega)]
    exact tip_step (by unfold Scale.span;split <;> omega) ht h1 h2
  have hi : Icc 2 12 ⊆ segment 12 := Icc_subset_Icc (by decide) le_rfl
  apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ ↦ Nat.zero_le _)).trans
  rw [sum_add_distrib,← mul_sum,← total_segment,← total_segment]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left M (tip_bound p.large)).trans_eq (by ring)) _

end Erdos272.Flow
