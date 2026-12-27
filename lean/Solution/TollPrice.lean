import Solution.TollBound
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U : Row}
variable {N M L V W D : ℕ}

lemma scale_fee (h0 : 0 < b) (hh : b*k ≤ a*n^2) :
    1000000*k ≤ roundUp (1000000*a) b*n^2 := by
  apply Nat.le_of_mul_le_mul_left _ h0
  linarith only [hh,Nat.mul_le_mul_right (n^2) (round_ge h0 (1000000*a))]

def pairFee (N b q : ℕ) := roundUp (1000000*(b^2*(235+12*q))) (235*N)
def oneFee (N a q : ℕ) := roundUp (1000000*(a*(N+168*q))) ((a-1)*N)

lemma div235 (hn : 25000 ≤ n) : 1536*n ≤ 35*(n/235)^3 := by
  have he : n ≤ 240*(n/235) := by omega
  have hh := Nat.pow_le_pow_left he 3
  have hu := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hn 2)
  linarith only [hh,hu,Nat.zero_le ((n/235)^3)]

lemma pairs_scaled (hn : N ≤ n) (hb : m ≤ b) (h0 : 0 < N)
    (hx : k ≤ m^2*(n+12*q*(n/235))) : 1000000*k ≤ pairFee N b q*n^2 := by
  apply scale_fee (by positivity)
  have he := Nat.mul_le_mul_right (n+12*q*(n/235)) (Nat.pow_le_pow_left hb 2)
  have ht : 235*(n+12*q*(n/235)) ≤ (235+12*q)*n := by
    linarith only [Nat.mul_le_mul_left (12*q) (Nat.mul_div_le n 235)]
  linarith only [Nat.mul_le_mul_left (235*N) (hx.trans he),
    Nat.mul_le_mul_left (b^2) (Nat.mul_le_mul hn ht)]

lemma axis_scaled (hn : N ≤ n) (ha : a ≤ m) (h1 : 2 ≤ a) (h0 : 0 < N)
    (hx : (m-1)*k ≤ m*n*(n+168*q)) : 1000000*k ≤ oneFee N a q*n^2 := by
  apply scale_fee (show 0 < (a-1)*N from Nat.mul_pos (by omega) h0)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m-1 by omega)
  have hm : (a-1)*m ≤ a*(m-1) := by
    have := congrArg (·*m) (show a-1+1=a by omega)
    have ht := congrArg (a*·) (show m-1+1=m by omega)
    linarith only [this,ht,ha]
  have ht : N*(n+168*q) ≤ (N+168*q)*n := by
    linarith only [Nat.mul_le_mul_right (168*q) hn]
  linarith only [Nat.mul_le_mul_left ((a-1)*N) hx,
    Nat.mul_le_mul_left n (Nat.mul_le_mul hm ht)]

namespace Peak
variable (p : Peak F n h m)
include p

lemma meet : Meets F := strict_meets (by have := p.lower;omega) p.legal p.strict

lemma root : #(crooked F) ≤ m*n+#(Omits (crooked F) h) := by
  obtain ⟨S,hs,hk⟩ := p.small h p.point
  have hh := ((crooked_degree p.legal p.meet p.point hs).trans (contact_linear _ _)).trans
    (Nat.mul_le_mul_right n hk)
  have := split_card (crooked F) h
  omega

lemma length : ∀ S ∈ Omits (crooked F) h, m ≤ #S := by
  intro S hs
  exact p.large S (mem_filter.mpr ⟨crooked_sub F (omit_sub _ _ hs),(mem_filter.mp hs).2⟩)

lemma all_paid (q : ℕ) :
    paid q (Omits (crooked F) h) ≤ m^2*(n+12*q*(n/235)) ∧
    (m-1)*paid q (Omits (crooked F) h) ≤ m*n*(n+168*q) := by
  have ha := omit_sub (crooked F) h
  have hb := ha.trans (crooked_sub F)
  obtain ⟨S,hs,hk⟩ := p.small h p.point
  have hs' := omit_sub F h hs
  have hu := p.upper
  exact ⟨repeated p.legal p.meet hb (fun _ h ↦ crooked_rows _ _ (ha h))
      p.small hs' hk (by omega) (div235 p.lower) q,
    tested (legal_sub p.legal hb) (fun _ h ↦ crooked_rows _ _ (ha h)) p.length hu
      (fun _ h ↦ p.meet _ (hb h) _ hs') (board_sub p.legal _ hs') hk q⟩

end Peak
end Erdos272.Integral

