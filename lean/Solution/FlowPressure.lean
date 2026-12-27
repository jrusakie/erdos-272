import Solution.FlowCredit
import Solution.LeafScaleTree
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

def Pressure (e N L s : ℕ) := ∀ a b r, Regime a b r →
    1000*boost a b r*value e N (s-2) a b < price e N L L (s-2) a b r

lemma cost_shift (hn : 5000 ≤ N) (hr : Regime a b r) (hy : 500*y ≤ N^2) :
    1000*(spill a b*N+400*M*y) ≤ spill a b*N^2 := by
  have hh : 1000*M ≤ spill a b := by
    have := hr.1
    unfold spill
    rw [mul_comm 1000]
    exact Nat.mul_le_mul_left _ (by omega)
  linarith only [Nat.mul_le_mul_left (spill a b) (Nat.mul_le_mul_right N hn),
    Nat.mul_le_mul_right (N^2) hh,Nat.mul_le_mul_left M hy]

namespace Root
variable (p : Root N h F)
include p

lemma charged (hf : Face F h) (ha : Anchor F h) (he : Branch F h e) (hr : Regime a b r) :
    a*#(unused (N+1) h F) + b*#(held (N+1) h F (mask e) (mask e)) <
      100*(#(secondary F h)+#(Omits (crooked F) h)) + a*exceptionCount (h-1) (N+1-h) +
      ∑ d ∈ segment (N+1), fare e (h-1) a b r d := by
  obtain ⟨S,hs,hh⟩ := ha
  obtain ⟨c,hc⟩ := right_cut p.legal p.meet (faced hf) hs hh
  have ht := p.test he.2.1
  have hsp : SpotCosts (N+1) h c a b (fare e (h-1) a b r) (mask e) (mask e) := by
    intro d _ hd _
    have hv : ¬ (e=2 ∧ d=2) := by
      rintro ⟨he,h1⟩
      exact hd.resolve_left (by omega) (dvd_of_eq (by omega))
    obtain ⟨_,h1,h2,h3,h4⟩ := hr
    rw [fare,shorten,ite_eq_right hv]
    exact fun i hi j hj hw ↦ quadratic h1 h2 h3 h4 _ ((N+1-h)/d) i hi j hj _ hw
  have hu := from_rate p.legal p.meet p.board (faced hf) ht ht (spot_rate p.legal p.board hc ht ht hsp)
  rw [hr.1,Nat.add_sub_cancel] at hu
  linarith only [hu,p.profit,Nat.zero_le (N/4)]

lemma active_bill (hf : Face F h) (ha : Anchor F h) (he : Branch F h e) (hr : Regime a b r)
    (ht : T ∈ secondary F h) (hs : ∀ S ∈ secondary F h, #T ≤ #S) :
    value e N (#T-2) a b <
      Solver.bill e N (h-1) (#T-2) a b + spill a b*N + 400*M*#(Omits (crooked F) h) +
      4*M*∑ d ∈ segment (N+1), fare e (h-1) a b r d := by
  have h0 := mem_Icc.mp p.board
  have hF : Side N h (h-1) F := ⟨hf,.inl rfl⟩
  have hp := Nat.mul_lt_mul_of_pos_left (p.charged hf ha he hr) (by decide : 0 < 4*M)
  have hv := Nat.mul_le_mul_left b (p.credit hF he)
  obtain ⟨ht,hg,hn⟩ := secondary_mem.mp ht
  have h3 := p.triple ht
  have hz := p.scaled hF he (p.long ht) (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ #T)])
  have hu := separated_gap p.legal p.meet p.board (faced hf) ht (separable hg hn)
  rw [Nat.add_sub_cancel] at hu
  have hc := scaled_loss (h-1) (N+1-h) h3
  rw [show h-1+(N+1-h)=N by omega] at hc
  unfold value Solver.bill spill
  rw [show N-(h-1)=N+1-h by omega] at hv ⊢
  linarith only [hp,Nat.mul_le_mul_left (a*M) hc,Nat.mul_le_mul_left (4*a*M) hu,hv,hz]

lemma push (hf : Face F h) (ha : Anchor F h) (he : Branch F h e)
    (ht : T ∈ secondary F h) (hs : ∀ S ∈ secondary F h, #T ≤ #S) :
    Pressure e N (h-1) #T := by
  intro a b r hr
  have hn := p.large
  have h0 := mem_Icc.mp p.board
  have h1 := Nat.mul_lt_mul_of_pos_left (p.active_bill hf ha he hr ht hs)
    (Nat.mul_pos (by decide : 0 < 1000) (boost_pos hr))
  have h2 := Nat.mul_le_mul_left (4*M) (fare_upper (N:=N) (L:=h-1) (by omega) (by omega) e hr)
  have h3 := Nat.mul_le_mul_left (boost a b r) (cost_shift hn hr p.few)
  unfold price
  linarith only [h1,h2,h3]

end Root
end Erdos272.Flow
