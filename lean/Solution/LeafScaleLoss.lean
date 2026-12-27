import Solution.LeafScale

namespace Erdos272.Cross.Solver
open Finset Balance Scale
variable {L R D m s Z u N n e t w l k i d b : ℕ}

lemma diff_sq {x y z : ℕ} (h : x ≤ y+z) (hk : y ≤ x) : x^2 ≤ y^2+2*z*x := by
  linarith only [Nat.mul_le_mul_right x h,Nat.mul_le_mul_right y h,Nat.mul_le_mul_left z hk]

lemma scaled_loss (L R : ℕ) (hs : 3 ≤ s) :
    2*(L+R-(s-2))^2 + 4*(exceptionCount L R + (R+1-2*s)^2/4) ≤
    4*(L+R-s).choose 2 + (R-2*(s-2))^2 + 14*(L+R) := by
  have he : exceptionCount L R ≤ L+R := by unfold exceptionCount; omega
  have hc := diff_sq (x:=L+R-(s-2)) (y:=L+R-s) (z:=2) (by omega) (by omega)
  have hz : 4*((R+1-2*s)^2/4) ≤ (R-2*(s-2))^2 :=
    (Nat.mul_div_le ((R+1-2*s)^2) 4).trans (Nat.pow_le_pow_left (show R+1-2*s ≤ R-2*(s-2) by omega) _)
  have := twice_pairs (L+R-s)
  omega

lemma scale_hold_raw (hd : 2 ≤ e) (hD : e ≤ D) :
    2*(L+R)^2 ≤ 4*e^2*hold L R D e + R^2 + 5*e^2*(L+R) := by
  let k := L/e+R/e
  have hp : 0 < e := by omega
  have hk : e*k ≤ L+R := by
    unfold k
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
  have hb : L+R ≤ e*k + 2*e := by
    unfold k
    rw [mul_add]
    have h1 := Nat.lt_mul_div_succ L hp
    have h2 := Nat.lt_mul_div_succ R hp
    rw [mul_add,mul_one] at h1 h2
    omega
  have hh : 2*(L+R)^2 ≤ 4*e^2*k.choose 2 + 5*e^2*(L+R) := by
    have hq : 2*e ≤ e^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ hd
    linarith only [diff_sq hb hk,congrArg (e^2*·) (twice_pairs k),
      Nat.mul_le_mul_left e hk,Nat.mul_le_mul_right (L+R) hq]
  have hw : 4*e^2*((R/e-D/e)^2/4) ≤ R^2 := by
    rw [mul_comm 4, mul_assoc]
    apply (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)) _
  rw [hold,ite_eq_right hD.not_gt]
  have hi : k.choose 2 ≤ k.choose 2 - (R/e-D/e)^2/4 + (R/e-D/e)^2/4 := by omega
  change _ ≤ 4*e^2*(k.choose 2 - (R/e-D/e)^2/4) + _ + _
  linarith only [hh,hw,Nat.mul_le_mul_left (4*e^2) hi]

lemma scaled_hold (h : Mode (L+R) D m s e) (hm : 2 ≤ m) (he : e ∈ ({0,2,3,4} : Finset ℕ)) :
    Scale.rate e*(2*(L+R)^2) ≤ 4*M*hold L R D m + Scale.rate e*R^2 + 5*M*(L+R) := by
  rcases h.active with h0|⟨rfl,h1⟩
  · rw [h0,show Scale.rate 0 = 0 by decide,zero_mul]
    exact Nat.zero_le _
  have h2 := hm
  have h3 : e ≤ 12 := by simp only [mem_insert,mem_singleton] at he;omega
  have ht := Nat.mul_le_mul_left (Scale.rate e) (scale_hold_raw (L:=L) (R:=R) h2 h1)
  rw [← exact_rate (by omega : 1 ≤ e) h3]
  linarith only [ht]

end Erdos272.Cross.Solver
