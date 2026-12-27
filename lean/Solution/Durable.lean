import Solution.LeafMode
namespace Erdos272.Cross.Solver
open Finset Balance
variable {L R D m s Z u N n e t w l k i d : ℕ}

lemma duration (hn : 1000 ≤ N) (hs : 3 ≤ s)
    (hu : (N-s).choose 2 + N/4 < Stock.stock N) :
    81*N ≤ 1000*(s-2) := by
  by_contra! h
  have h1 : 917*N ≤ 1000*(N-s) := by omega
  have h2 : 916*N ≤ 1000*(N-s-1) := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 := Stock.fit (N:=N) (by omega)
  rw [Nat.choose_two_right] at hu
  have h5 : (N-s)*(N-s-1) < 2*(Stock.stock N) := by omega
  linarith only [h3,h4,h5,Nat.mul_le_mul_left N hn,Nat.zero_le N]

lemma twelve (ht : 81*N ≤ 1000*(s-2)) (hs : 3 ≤ s) (h : Relevant N D s d) : d ≤ 12 := by
  by_contra! hh
  have he := h.2.2
  have hm := Nat.mul_div_le N d
  have := Nat.mul_le_mul_right (N/d) (show 13 ≤ d by omega)
  omega

lemma scale_area (m t : ℕ) : 4*area m 1 (t+2) ≤ Scale.phi m t := by
  have he := Scale.phi_eq m t
  rw [area]
  rw [max_eq_right (by omega : 1+1 ≤ t+2),
    show m+2-(t+2)=m-t by omega,show m+1-(t+2)=m-t-1 by omega,
    show m+1+2-2*(t+2)=m-2*t-1 by omega]
  rcases Nat.eq_zero_or_pos (m-t) with hz|hz
  · rw [hz,zero_mul];simp
  have ht : (m-t)*(m-t-1)+(m-t)=(m-t)^2 := by
    rw [pow_two,← mul_add_one,show m-t-1+1=m-t by omega]
  rcases Nat.eq_zero_or_pos (m-2*t) with hv|hv
  · rw [hv] at he ⊢
    simp at he ⊢
    omega
  have hw : (m-2*t-1)^2 + 2*(m-2*t) = (m-2*t)^2 + 1 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hv
    rw [hj,show 1+j-1=j by omega];ring
  have heq : (m-2*t-1)^2 ≤ 4*((m-2*t-1)^2/4)+1 := by
    have hh : ∀ a : ℕ, a^2 ≤ 4*(a^2/4)+1 := by
      intro a
      rcases Nat.even_or_odd a with ⟨j,hj⟩|⟨j,hj⟩
      · rw [hj,show (j+j)^2=4*j^2 by ring];omega
      · rw [hj,show (2*j+1)^2=4*(j^2+j)+1 by ring];omega
    exact hh _
  omega

end Erdos272.Cross.Solver
