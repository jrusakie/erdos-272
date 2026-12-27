import Solution.LeafBranch
namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star
open scoped Classical
variable {F : Family} {h n x y g m k s d w t z L R D Z u a b : ℕ} {S T : Row} {f : ℕ → ℕ}

def allowanceAt (L R D m s d : ℕ) :=
  area (if d < m then R/d else (L+R)/d+1) (D/d) s

def Relevant (N D s d : ℕ) := 2 ≤ d ∧ d ∣ D ∧ s ≤ N/d+1

def Issues (L R D m s Z : ℕ) : Prop :=
  ∀ (I : Finset ℕ), (∀ d, Relevant (L+R) D s d → d ∈ I) →
    Z ≤ ∑ d ∈ I, allowanceAt L R D m s d

def Charge (L R D m u a b : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ d ∈ segment (L+R+1), gate D m d → PointCost a b (L/d) (R/d) (u/d) (f d)

structure Challenge (L R D m s Z u : ℕ) : Prop where
  gap : 2 ≤ D
  ends : D < R
  step : 2 ≤ m
  branch : m = D+1 ∨ Relevant (L+R) D s m
  cut : u ≤ R
  triple : 3 ≤ s
  extent : s ≤ (L+R)/2+1
  stock : (L+R-s).choose 2 + (L+R)/4 < Stock.stock (L+R)
  many : (L+R)/4 < Z
  quota : Issues L R D m s Z
  price : ∀ a b, 0 < 2*a+b → ∀ f, Charge L R D m u a b f →
    (2*a+b)*((L+R)/4+dividend D m) + a*(L+R-s).choose 2 + b*hold L R D m <
      (2*a+b)*Z + a*(exceptionCount L R+(R+1-2*s)^2/4) + ∑ d ∈ segment (L+R+1), f d

namespace Dual
variable (c : Dual n h x y F)
include c

lemma splitN : h-1+(n-h) = n-1 ∧ h-1+(n-h)+1 = n := by
  have := mem_Icc.mp c.board
  omega

lemma fee (hx : h < x) (hm : FirstOff F h x (y-x) m)
    (ht : T ∈ secondary F h) (hc : Cut (longRows F h) (reserved (Omits F h)) h z)
    (hp : 0 < 2*a+b)
    (hf : Charge (h-1) (n-h) (y-x) m (min (z-h-1) (n-h)) a b f) :
    (2*a+b)*((n-1)/4+dividend (y-x) m) + a*(n-1-#T).choose 2 + b*hold (h-1) (n-h) (y-x) m <
      (2*a+b)*#(secondary F h) + a*(exceptionCount (h-1) (n-h)+(n-h+1-2*#T)^2/4) +
        ∑ d ∈ segment n, f d := by
  let P := gate (y-x) m
  have hs : SpotCosts n h z a b f P P := by
    intro d hd h1 _
    rcases le_total (z-h-1) (n-h) with h2|h2
    · have hd' : d ∈ segment (h-1+(n-h)+1) := by rw [c.splitN.2];exact hd
      specialize hf d hd' h1
      rwa [min_eq_left h2] at hf
    intro l _ k hk hw
    exact (hw.not_ge (hk.trans (Nat.div_le_div_right h2))).elim
  have hu := from_rate c.legal c.meet c.board (c.ordinary_right hx)
    (c.gate_test hm) (c.gate_test hm)
    (spot_rate c.legal c.board hc (c.gate_test hm) (c.gate_test hm) hs)
  have he := Nat.mul_lt_mul_of_pos_left (c.profit (m:=m) (by
    intro eq
    rcases hm.branch with h1|h1
    · have := c.far;omega
    exact eq ▸ h1.1)) hp
  obtain ⟨ht,hg,hn⟩ := secondary_mem.mp ht
  have ht' := separated_gap c.legal c.meet c.board (c.ordinary_right hx) ht (separable hg hn)
  have hh := Nat.mul_le_mul_left b (c.gate_hold hx hm)
  linarith only [hu,he,hh,Nat.mul_le_mul_left a ht']

lemma stock_low (hs : S ∈ Omits F h) :
    (n-1-#S).choose 2 + (n-1)/4 < Stock.stock (n-1) := by
  have h2 := crooked_degree c.legal c.meet c.board hs
  have h3 := Nat.choose_le_choose 2 (Nat.sub_le (n-1) #S)
  unfold contact at h2
  have hh := c.strict.trans_le c.global
  rw [positive_rounding n c.npos] at hh
  have := c.npos
  have he := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  omega

end Dual
end Erdos272.Cross
