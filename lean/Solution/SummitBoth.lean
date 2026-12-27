import Solution.SummitBound
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

variable {q' L' : ℕ}

def bothOK (N M a b d e v q L q' L' : ℕ) : Prop :=
  denseOK d e v ∧ farOK N M a b q' L' d ∧ nearOK N M a b q L (saving N b e v q)

instance (N M a b d e v q L q' L' : ℕ) : Decidable (bothOK N M a b d e v q L q' L') := by
  unfold bothOK denseOK
  infer_instance

lemma Summit.both (p : Summit F n h m) (hc : bothOK N M a b d e v q L q' L')
    (hn : N ≤ n) (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b) : False := by
  obtain ⟨hd,hf,hb'⟩ := hc
  obtain ⟨J,K,hk⟩ := p.buffer (p.outside hf hn hu ha hb) hd
  exact p.ordinary hb' hn hu ha hb (p.rebated hb'.1.1 hn hb (hb'.1.2.1.trans ha) hk)

lemma Summit.single (p : Summit F n h m) (hc : nearOK N M a b q L 0)
    (hn : N ≤ n) (hu : n ≤ M) (ha : a ≤ m) (hb : m ≤ b) : False := by
  apply p.ordinary hc hn hu ha hb
  have ht := omit_sub (crooked F) h
  have hs := ht.trans (crooked_sub F)
  rw [zero_mul,add_zero]
  exact Nat.mul_le_mul_left _ (integrated (q:=q) (legal_sub p.legal hs) (meets_sub p.meet hs)
    (fun _ h ↦ crooked_rows _ _ (ht h)) p.length (hc.1.2.1.trans ha))

end Erdos272.Integral
