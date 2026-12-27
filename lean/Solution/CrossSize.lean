import Solution.CrossBox
import Solution.StockFit

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e D N s : ℕ} {S T : Row}

lemma square_line (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  linarith only [product_sq a b]

lemma covers_stock (hn : 210 ≤ N) (hs : 18*s ≤ N+54) :
    Stock.stock N ≤ (N-s).choose 2 + N/4 := by
  have he := Nat.pow_le_pow_left (show 17*N ≤ 18*(N-s)+54 by omega) 2
  have ht := Stock.fit (N:=N) (by omega)
  have hu : N ≤ 4*(N/4)+3 := by omega
  linarith only [he,ht,hu,square_line N 210,hn,twice_pairs (N-s),Nat.sub_le N s]

lemma Dual.global (c : Dual n h x y F) :
    #F ≤ n + Stock.stock (n-1) + #(Through (crooked F) h) := by
  have hs : Disjoint (goodRows F h) (longRows F h) := disjoint_left.mpr
    fun _ h1 h2 ↦ (mem_filter.mp (mem_filter.mp h1).1).2 (long_center _ _ _ h2)
  have hu : goodRows F h ∪ longRows F h ⊆
      insert ({x,y} : Row) (Stock.longAP F ∪ Through (crooked F) h) := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · obtain ⟨h1,hg⟩ := mem_filter.mp h1
      by_cases h3 : 3 ≤ #S
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨omit_sub _ _ h1,h3,hg⟩))
      have ht := all_leaves (n:=n) c.meet h1
      have hh := eq_of_subset_of_card_le (insert_subset (ht c.left) (singleton_subset_iff.mpr (ht c.right)))
        (by simp [c.order.ne];omega)
      exact mem_insert.mpr (.inl hh.symm)
    · apply mem_insert_of_mem
      obtain ⟨hf,hh,h3⟩ := mem_filter.mp h1
      by_cases hg : Good S
      · exact mem_union_left _ (mem_filter.mpr ⟨hf,h3,hg⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hg⟩,hh⟩)
  have hb := (card_le_card hu).trans (card_insert_le _ _)
  rw [card_union_of_disjoint hs] at hb
  have := card_union_le (Stock.longAP F) (Through (crooked F) h)
  have := Stock.longAP_count c.legal.1 c.meet
  have := c.family
  have := c.npos
  omega

lemma Dual.long (c : Dual n h x y F) (hn : 210 ≤ n-1) (hs : S ∈ Omits F h) :
    n-1+54 < 18*#S := by
  by_contra! h
  have h1 := covers_stock hn h
  have h2 := crooked_degree c.legal c.meet c.board hs
  have h3 := Nat.choose_le_choose 2 (Nat.sub_le (n-1) #S)
  unfold contact at h2
  have hh := c.strict.trans_le c.global
  rw [positive_rounding n c.npos] at hh
  have he := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  omega

end Erdos272.Cross
