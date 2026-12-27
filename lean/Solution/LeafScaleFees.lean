import Solution.LeafScaleMass
namespace Erdos272.Cross.Solver
open Finset Balance Scale Erdos272.Star
variable {L R D m s Z u N n e t w l k i d a b r : ℕ}

def Regime (a b r : ℕ) := 2*a+b=100 ∧ 0 < r ∧ a+b ≤ r ∧ r ≤ 2*a+b ∧ 5*r < 6*(a+b)
instance (a b r : ℕ) : Decidable (Regime a b r) := by unfold Regime;infer_instance

def boost (a b r : ℕ) := 2*r*(6*(a+b)-5*r)
def budget (e N L r : ℕ) := (100-r)^2*(sumCoef e*L^2+N^2) + 1800*(100-r)*N*L + 10010*N^2
def fare (e L a b r d : ℕ) := overhead a b r (shorten e L d)

lemma boost_pos (h : Regime a b r) : 0 < boost a b r := by
  obtain ⟨_,hr,_,_,hb⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.sub_pos_of_lt hb)

lemma fare_ok (h : Mode (L+R) D m s e) (hr : Regime a b r) :
    Charge L R D m u a b (fare e L a b r) := by
  intro d _ hd
  have he : ¬ (e=2 ∧ d=2) := by
    rintro ⟨he,h1⟩
    obtain ⟨hm,hD⟩ := h.active.resolve_left (by omega)
    exact hd.resolve_left hD.not_gt (dvd_of_eq (by omega))
  obtain ⟨_,h1,h2,h3,h4⟩ := hr
  rw [fare,shorten,ite_eq_right he]
  exact fun i hi j hj hw ↦ quadratic h1 h2 h3 h4 _ (R/d) i hi j hj _ hw

lemma budget_cap (hn : 1000 ≤ N) (hl : L ≤ N) (e r : ℕ) :
    1000*(∑ d ∈ segment (N+1), ((100-r)*shorten e L d+100)^2) ≤ budget e N L r := by
  have hc : #(segment (N+1)) = N+1 := by simp [segment,Nat.card_Icc]
  have he (d : ℕ) : ((100-r)*shorten e L d+100)^2 =
      (100-r)^2*(shorten e L d)^2+200*(100-r)*shorten e L d+10000 := by ring
  simp only [he,sum_add_distrib,← mul_sum,sum_const,hc,smul_eq_mul]
  have hx : 10000000*(N+1) ≤ 10010*N^2 := by
    linarith only [hn,Nat.mul_le_mul_left N hn]
  unfold budget
  linarith only [hx,Nat.mul_le_mul_left ((100-r)^2) (sum_squares hn hl e),
    Nat.mul_le_mul_left (100-r) (sum_first hn e L)]

lemma fare_upper (hn : 1000 ≤ N) (hl : L ≤ N) (e : ℕ) (h : Regime a b r) :
    1000*boost a b r*(∑ d ∈ segment (N+1), fare e L a b r d) ≤ 3*(a+b)*budget e N L r := by
  rw [mul_assoc,mul_sum]
  have hh (d : ℕ) : boost a b r*fare e L a b r d ≤ 3*(a+b)*((100-r)*shorten e L d+100)^2 := by
    unfold fare overhead boost
    rw [h.1]
    exact Nat.mul_div_le _ _
  apply (Nat.mul_le_mul_left _ (sum_le_sum (s:=segment (N+1)) (fun d _ ↦ hh d))).trans
  rw [← mul_sum,mul_left_comm]
  exact Nat.mul_le_mul_left _ (budget_cap hn hl e r)

end Erdos272.Cross.Solver
