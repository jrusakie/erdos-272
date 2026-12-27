import Solution.PlotSize
namespace Erdos272.Balance
open Finset Erdos272.Star
variable {a b d i j l u v p r s t m z A B w : ℕ}

lemma squeeze (h : 5*r+s=6*p) :
    5*s*(r*t+m)^2 ≤ 6*p*r*s*t^2 + 30*p*m^2 := by
  have hh := Nat.mul_le_mul_left r (Scale.product_sq (s*t) (5*m))
  have h1 := congrArg (·*(r*s*t^2)) h
  have h2 := congrArg (·*m^2) h
  linarith only [hh,h1,h2]

lemma quad_cost (hc : 10*A + 3*p*t^2 ≤ 10*B + 10*z*v)
    (h : 5*r+s=6*p) (hz : z+r*v ≤ r*t+m) :
    2*r*s*(A-B) ≤ 3*p*m^2 := by
  have hx := (Scale.product_sq z (r*v)).trans (Nat.pow_le_pow_left hz 2)
  rcases le_total A B with h1|h1
  · rw [Nat.sub_eq_zero_of_le h1,mul_zero]
    exact Nat.zero_le _
  have h2 := congrArg (2*r*s*·) (Nat.sub_add_cancel h1)
  have he := Nat.mul_le_mul_left (2*r*s) hc
  have hu := Nat.mul_le_mul_left (5*s) hx
  linarith only [h2,he,hu,squeeze (m:=m) (t:=t) h]

def overhead (a b r i : ℕ) :=
  (3*(a+b)*((2*a+b-r)*i+(2*a+b))^2)/(2*r*(6*(a+b)-5*r))

theorem input_bound (hr : 0 < r) (hl : a+b ≤ r) (hu : r ≤ 2*a+b)
    (hs : 5*r < 6*(a+b)) (hi : l ≤ i) (hw : u < j) :
    premium a b l j u ≤ overhead a b r i := by
  obtain ⟨v,hv,rfl⟩ : ∃ v, 1 ≤ v ∧ j = u+v := ⟨j-u,by omega,by omega⟩
  have ht : 0 < 6*(a+b)-5*r := by omega
  unfold overhead premium
  rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
  have hd := crude a b l u v hv
  rw [mul_assoc 10 (a+b)] at hd
  apply quad_cost hd (by omega)
  have h1 := Nat.mul_le_mul_right u hl
  have h2 := Nat.mul_le_mul_left (2*a+b-r) hi
  have h3 := congrArg (·*l) (Nat.sub_add_cancel hu)
  linarith only [h1,h2,h3]

theorem quadratic (hr : 0 < r) (hl : a+b ≤ r) (hu : r ≤ 2*a+b)
    (hs : 5*r < 6*(a+b)) (i j : ℕ) :
    Control a b i j (overhead a b r i) :=
  fun _ hi _ _ _ hw ↦ input_bound hr hl hu hs hi hw

end Erdos272.Balance
