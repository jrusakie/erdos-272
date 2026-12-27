import Solution.TollPrice
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U : Row}
variable {N M L V W D : ℕ}

def fee (N a b q : ℕ) := min (pairFee N b q) (oneFee N a q)

def passes (N M a b q L : ℕ) : Prop :=
  0 < N ∧ 3*q+2 ≤ a ∧ harmonicOK L M a q ∧
  sumFee N L a q + fee N a b q + (q+1)*roundUp (1000000*b) N ≤ (q+1)*87700

instance (N M a b q L : ℕ) : Decidable (passes N M a b q L) := by
  unfold passes harmonicOK
  infer_instance

lemma Peak.reject (p : Peak F n h m) (hc : passes N M a b q L)
    (hn : N ≤ n) (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b) : False := by
  obtain ⟨h0,hq,hc,he⟩ := hc
  have ht := omit_sub (crooked F) h
  have hs := ht.trans (crooked_sub F)
  have hy := integrated (q:=q) (legal_sub p.legal hs) (meets_sub p.meet hs)
    (fun _ h ↦ crooked_rows _ _ (ht h)) p.length (hq.trans ha)
  have hi := units hc hq ha h0 hn hu p.upper
  obtain ⟨hd,hv⟩ := p.all_paid q
  have hf : 1000000*paid q (Omits (crooked F) h) ≤ fee N a b q*n^2 := by
    unfold fee
    rw [← min_mul_mul_right]
    exact le_min (pairs_scaled hn hb h0 hd) (axis_scaled hn ha (by omega) h0 hv)
  have hr : 1000000*(m*n) ≤ roundUp (1000000*b) N*n^2 := by
    apply scale_fee h0
    linarith only [Nat.mul_le_mul_right n (Nat.mul_le_mul hn hb)]
  linarith only [hy,hi,hf,Nat.mul_le_mul_right (n^2) he,
    Nat.mul_le_mul_left (q+1) hr,Nat.mul_le_mul_left (q+1) p.root,
    Nat.mul_lt_mul_of_pos_left p.mass (Nat.succ_pos q)]

end Erdos272.Integral

