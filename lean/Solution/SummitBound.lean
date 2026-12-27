import Solution.SummitCharge
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

variable {r' : ℕ}

def rootCost (N b : ℕ) := roundUp (1000000*b) N
def commonOK (N M a q L : ℕ) : Prop := 0 < N ∧ 3*q+2 ≤ a ∧ hOK L M a q
def nearOK (N M a b q L r' : ℕ) : Prop :=
  commonOK N M a q L ∧ sumFee N L a q + remainder (minFee N M a b q) a q M +
    (q+1)*rootCost N b ≤ (q+1)*86000 + r'
def farOK (N M a b q L d : ℕ) : Prop :=
  commonOK N M a q L ∧ sumFee N L a q + minFee N M a b q +
    (q+1)*rootCost N b ≤ (q+1)*(86000+d)
def lastOK (N M a b q L : ℕ) : Prop :=
  commonOK N M a q L ∧ sumFee N L a q + minFee N M a b q ≤ (q+1)*16666

instance (N M a b q L r' : ℕ) : Decidable (nearOK N M a b q L r') := by
  unfold nearOK commonOK hOK harmonicOK
  infer_instance
instance (N M a b q L d : ℕ) : Decidable (farOK N M a b q L d) := by
  unfold farOK commonOK hOK harmonicOK
  infer_instance
instance (N M a b q L : ℕ) : Decidable (lastOK N M a b q L) := by
  unfold lastOK commonOK hOK harmonicOK
  infer_instance

lemma root_scaled (h0 : 0 < N) (hn : N ≤ n) (hb : m ≤ b) :
    1000000*(m*n) ≤ rootCost N b*n^2 := by
  apply scale_fee h0
  linarith only [Nat.mul_le_mul_right n (Nat.mul_le_mul hn hb)]

lemma Summit.basic (p : Summit F n h m) (hc : commonOK N M a q L)
    (hn : N ≤ n) (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b) :
    1000000*((q+1)*#(Omits (crooked F) h)) ≤
      (sumFee N L a q+minFee N M a b q)*n^2 := by
  obtain ⟨h0,hq,hc⟩ := hc
  have ht := omit_sub (crooked F) h
  have hs := ht.trans (crooked_sub F)
  have hy := integrated (q:=q) (legal_sub p.legal hs) (meets_sub p.meet hs)
    (fun _ h ↦ crooked_rows _ _ (ht h)) p.length (hq.trans ha)
  have hi := refined hc hq ha h0 hn hu (p.upper.trans (by decide))
  have hf := p.min_cost h0 hn hu ha hb (by omega) q
  linarith only [hy,hi,hf]

lemma Summit.outside (p : Summit F n h m) (hc : farOK N M a b q L d)
    (hn : N ≤ n) (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b) :
    1000000*#(crooked F) ≤ (86000+d)*n^2 := by
  have hy := p.basic hc.1 hn hu ha hb
  have hr := root_scaled hc.1.1 hn hb
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  linarith only [hy,Nat.mul_le_mul_left (q+1) hr, Nat.mul_le_mul_right (n^2) hc.2,
    Nat.mul_le_mul_left (q+1) p.root]

lemma Summit.top (p : Summit F n h m) (hc : lastOK N M a b q L)
    (hn : N ≤ n) (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b) : False := by
  have hy := p.basic hc.1 hn hu ha hb
  linarith only [hy,Nat.mul_le_mul_right (n^2) hc.2,
    Nat.mul_lt_mul_of_pos_left p.sixty (Nat.succ_pos q),Nat.zero_le ((q+1)*n^2)]

lemma Summit.ordinary (p : Summit F n h m) (hc : nearOK N M a b q L r')
    (hn : N ≤ n) (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b)
    (hy : 1000000*((q+1)*#(Omits (crooked F) h))+r'*n^2 ≤
        1000000*(paid q (Omits (crooked F) h)+addition n m q)) : False := by
  obtain ⟨⟨h0,hq,hc⟩,he⟩ := hc
  have hi := refined hc hq ha h0 hn hu (p.upper.trans (by decide))
  have hf := p.clipped hu ha (p.min_cost h0 hn hu ha hb (by omega) q)
  have hr := root_scaled h0 hn hb
  linarith only [hy,hi,hf,Nat.mul_le_mul_right (n^2) he,
    Nat.mul_le_mul_left (q+1) hr,Nat.mul_le_mul_left (q+1) p.root]

end Erdos272.Integral
