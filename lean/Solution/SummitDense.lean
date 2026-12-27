import Solution.SummitFees
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}


lemma density (hn : 8000 ≤ n) (hu : n ≤ 25000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F)
    (hc : 1000000*#(crooked F) ≤ (86000+d)*n^2) :
    1000000*(n+1)^2 < 4000000*#(lines F 1)+4*d*n^2 := by
  have he := Vacant.sharp_stock (by omega) hf hst
  rw [positive_rounding n (by omega)] at he
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel,quota] at he
    have hs := Stock.stock_sharp N
    have hh := Faults.harmonic14 N (show N/2 ≤ 94000 by omega)
    have h1 := twice_pairs (N+1)
    have h2 : N^2+4*N ≤ 4*(N^2/4+N-2)+11 := by omega
    linarith only [he,hc,hh,hs,h1,h2,Nat.zero_le (N/4),Nat.mul_le_mul_left N hn,hn]

def slack (n e : ℕ) := e*n/1000
def reach (n v : ℕ) := v*n/1000+1

def denseOK (d e v : ℕ) : Prop :=
  d ≤ 50000 ∧ 1 ≤ e ∧ e ≤ 1000 ∧ 16*v ≤ 7997 ∧
  256*d ≤ (8*e-1)^2 ∧ 1280*d ≤ (7997-16*v)^2

lemma slack_low (hn : 8000 ≤ n) (he : 1 ≤ e) : (8*e-1)*n ≤ 8000*slack n e := by
  have hv := congrArg (·*n) (show (8*e-1)+1=8*e by omega)
  unfold slack
  linarith only [hv,hn,Nat.lt_mul_div_succ (e*n) (by decide : 0 < 1000)]

lemma reach_low (hn : 8000 ≤ n) (hv : 16*v ≤ 7997) :
    (7997-16*v)*n + 8000*(2*reach n v+1) ≤ 8000*n := by
  have hh := congrArg (·*n) (show (7997-16*v)+16*v=7997 by omega)
  unfold reach
  linarith only [hh,hn,Nat.mul_div_le (v*n) 1000]

lemma Summit.buffer (p : Summit F n h m) (hc : 1000000*#(crooked F) ≤ (86000+d)*n^2)
    (ho : denseOK d e v) : ∃ J K, Buffer F n (slack n e) (reach n v) J K := by
  obtain ⟨hd,he,_,hv,h1,h2⟩ := ho
  have hn := p.lower
  have hy := density hn p.upper p.legal p.strict hc
  have hh := reach_low hn hv
  have hm : 2*reach n v+1 ≤ n := by omega
  refine rich p.legal p.meet (show lines F 1 ⊆ F from filter_subset _ _)
    (fun _ h ↦ Scale.line_unit (mem_filter.mp h).2) ?_ ?_ hm ?_
  · linarith only [hy,Nat.mul_le_mul_right (n^2) hd,Nat.mul_le_mul_left n hn,hn]
  · have hh := Nat.pow_le_pow_left (slack_low hn he) 2
    linarith only [hy,hh,Nat.mul_le_mul_right (n^2) h1]
  · have ht : (7997-16*v)*n ≤ 8000*(n-1-2*reach n v) := by omega
    linarith only [hy,Nat.pow_le_pow_left ht 2,Nat.mul_le_mul_right (n^2) h2]

end Erdos272.Integral
