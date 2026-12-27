import Solution.VacantSquare
import Solution.TwoCovers
namespace Erdos272.Vacant
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Scale
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q D : ℕ} {S T P Q U : Row}

lemma sharp_stock (hn : 3 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    erdos_272.answer n + quota (n-1) <
      #(crooked F) + stock (n-1) + #(lines F 1) + 1 := by
  have he : F ⊆ crooked F ∪ Stock.longAP F ∪ pairRows F := by
    intro S hs
    have := strict_minimum (by omega) hf hst S hs
    simp only [crooked,Stock.longAP,pairRows,mem_union,mem_filter,hs,true_and]
    by_cases h : Good S
    · simp [h]
      omega
    · simp [h]
  have hp : #(pairRows F) ≤ 1 := pairs_le_one hf hst
  have hu := (card_le_card he).trans (card_union_le _ _)
  have := card_union_le (crooked F) (Stock.longAP F)
  have := sharpen hn hf.1 (strict_meets (by omega) hf hst)
  omega

lemma shadow_strict (hn : 3 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    2*#(emptySpans n (lines F 1)) + 4*(erdos_272.answer n + quota (n-1)) <
      n^2+2*n+4*(#(crooked F)+stock (n-1)+1) := by
  have hsub : lines F 1 ⊆ F := filter_subset _ _
  have hs := uncovered (legal_sub hf hsub) (meets_sub (strict_meets (by omega) hf hst) hsub)
    (fun _ h ↦ line_unit (mem_filter.mp h).2)
    (fun _ h ↦ (show 2 ≤ 3 by decide).trans (mem_filter.mp h).2.1)
  have := sharp_stock hn hf hst
  omega

theorem combined (hn : 3 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (ha : A ⊆ crooked F)
    (hm : 2 ≤ m) (hl : ∀ S ∈ A, m ≤ #S) (q : ℕ) :
    (m-1)^2*Integral.paid q A + 8*n*(erdos_272.answer n + quota (n-1)) <
      2*n*(n^2+2*n+4*(#(crooked F)+stock (n-1)+1)) := by
  have hs : lines F 1 ⊆ F := filter_subset _ _
  have he := square (by omega) hf (ha.trans (crooked_sub F))
    (fun _ h ↦ crooked_rows _ _ (ha h)) hs (fun _ h ↦ line_unit (mem_filter.mp h).2) hm hl q
  linarith only [he,Nat.mul_lt_mul_of_pos_left (shadow_strict hn hf hst)
    (by omega : 0 < 2*n)]

lemma floor (hn : 8000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (ha : A ⊆ crooked F)
    (hm : 2 ≤ m) (hl : ∀ S ∈ A, m ≤ #S) (q : ℕ) :
    1000*(m-1)^2*Integral.paid q A + 688*n^3 < 8000*n*#(crooked F) := by
  have he := combined (by omega) hf hst ha hm hl q
  rw [positive_rounding n (by omega)] at he
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel,quota] at he
    have hs := Stock.stock_sharp N
    have hh := Faults.harmonic14 N (show N/2 ≤ 94000 by omega)
    have h1 := twice_pairs (N+1)
    have h2 : N^2+4*N ≤ 4*(N^2/4+N-2)+11 := by omega
    have h3 : 2000*((N+1)^2+2*(N+1)+4*(stock N+1))+688*(N+1)^2 ≤
        8000*(1+(N+1).choose 2+N/4+(N^2/4+N-2)) := by
      linarith only [hh,hs,h1,h2,Nat.zero_le (N/4),Nat.mul_le_mul_left N hn,hn]
    linarith only [he,Nat.mul_le_mul_left (N+1) h3]

end Erdos272.Vacant

