import Solution.LeafScaleFees
namespace Erdos272.Cross.Solver
open Finset Balance Scale Erdos272.Star
variable {L R D m s Z u N n e t w l k i d a b r : ℕ}

def value (e N t a b : ℕ) :=
  2*a*M*(N-t)^2 + 2*b*Scale.rate e*N^2

def bill (e N L t a b : ℕ) :=
  100*Scale.extra e N L t + a*M*(N-L-2*t)^2 + b*Scale.rate e*(N-L)^2

def spill (a b : ℕ) := M*(500+14*a+5*b)

def price (e N L K t a b r : ℕ) :=
  1000*boost a b r*bill e N L t a b + boost a b r*spill a b*N^2 +
    12*(a+b)*M*budget e N K r

lemma first_bill (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hn : 1000 ≤ L+R) (he : e ∈ ({0,2,3,4} : Finset ℕ)) (hr : Regime a b r) :
    value e (L+R) (s-2) a b <
      bill e (L+R) L (s-2) a b + spill a b*(L+R) +
      4*M*∑ d ∈ segment (L+R+1), fare e L a b r d := by
  have ha := c.price a b (by rw [hr.1];decide) _ (fare_ok h hr)
  rw [hr.1] at ha
  have hp := Nat.mul_lt_mul_of_pos_left ha (by decide : 0 < 4*M)
  have hc := Nat.mul_le_mul_left (a*M) (scaled_loss L R c.triple)
  have hv := Nat.mul_le_mul_left b (scaled_hold h c.step he)
  have hz := scale_quota c h hn
  have hx := Nat.zero_le (4*M*(100*((L+R)/4+dividend D m)))
  unfold value bill spill
  rw [Nat.add_sub_cancel_left]
  linarith only [hp,hc,hv,hz,hx]

theorem pressure (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hn : 1000 ≤ L+R) (he : e ∈ ({0,2,3,4} : Finset ℕ)) (hr : Regime a b r) :
    1000*boost a b r*value e (L+R) (s-2) a b <
      price e (L+R) L L (s-2) a b r := by
  have h1 := Nat.mul_lt_mul_of_pos_left (first_bill c h hn he hr)
    (Nat.mul_pos (by decide : 0 < 1000) (boost_pos hr))
  have h2 := Nat.mul_le_mul_left (4*M) (fare_upper hn (Nat.le_add_right L R) e hr)
  have h3 := Nat.mul_le_mul_left (boost a b r*spill a b) (Nat.mul_le_mul_right (L+R) hn)
  unfold price
  linarith only [h1,h2,h3]

end Erdos272.Cross.Solver
