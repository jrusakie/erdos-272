import Solution.BillRates

namespace Erdos272.Balance
open Finset Intervals Erdos272.Star Scale Claims
open scoped Classical
variable {F H : Family} {n h x y z d c a b u i j r s : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

def plot (i j u r : ℕ) :=
  ((range (i+1)) ×ˢ Icc (u+1) j).filter fun p ↦ r ≤ p.1+p.2

def copairs (i j : ℕ) := mixed (segment i ×ˢ segment j)

def output (i j u : ℕ) := #(outer i) + #(safe u j) + #(copairs i j)

def premium (a b i j u : ℕ) :=
  (a+b)*#(plot i j u 2)+a*#(plot i j u 3)-(a+b)*output i j u

/-- A bound only on a full rectangle and one cut column suffices.
    Partly filled rectangles are handled by extension. -/
def Control (a b i j r : ℕ) : Prop :=
  ∀ l ≤ i, ∀ k ≤ j, ∀ w < k, premium a b l k w ≤ r

lemma plot_mem {l k : ℕ} :
    (l,k) ∈ plot i j u r ↔ l ≤ i ∧ u < k ∧ k ≤ j ∧ r ≤ l+k := by
  simp only [plot,mem_filter,mem_product,mem_range,mem_Icc]
  omega

lemma plot_small (hc : ∀ p ∈ D, u < p.2 ∧ r ≤ p.1+p.2) :
    D ⊆ plot (leftSize D) (rightSize D) u r := by
  rintro ⟨l,k⟩ hp
  exact plot_mem.mpr ⟨le_sup (f:=Prod.fst) hp,(hc _ hp).1,le_sup (f:=Prod.snd) hp,(hc _ hp).2⟩

lemma supply_extend (hc : ∀ p ∈ D, u < p.2 ∧ 2 ≤ p.1+p.2) :
    #D + #(copairs (leftSize D) (rightSize D)) ≤
      #(plot (leftSize D) (rightSize D) u 2) + #(mixed (fill D u)) := by
  let A := plot (leftSize D) (rightSize D) u 2
  have ha : D ⊆ A := plot_small hc
  have he : copairs (leftSize D) (rightSize D) ⊆ (A \ D) ∪ mixed (fill D u) := by
    rintro ⟨l,k⟩ hp
    obtain ⟨h0,hl,hk,hm⟩ := mem_mixed.mp hp
    obtain ⟨hl',hk'⟩ := mem_product.mp h0
    by_cases h : (l,k) ∈ fill D u
    · exact mem_union_right _ (mem_mixed.mpr ⟨h,hl,hk,hm⟩)
    have hu : u < k := by
      by_contra! hle
      exact h (mem_union_right _ (mem_product.mpr ⟨hl',mem_Icc.mpr ⟨hk,hle⟩⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨plot_mem.mpr ⟨(mem_Icc.mp hl').2,hu,(mem_Icc.mp hk').2,
      by omega⟩,fun ht ↦ h (mem_union_left _ ht)⟩)
  have hu := (card_le_card he).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card ha
  change _ ≤ #A + _
  omega

lemma cells_bound (hh : h ∈ Icc 1 n) (hd : 0 < d) :
    leftSize (cells n h H d) ≤ (h-1)/d ∧ rightSize (cells n h H d) ≤ (n-h)/d := by
  have hu := mem_Icc.mp hh
  constructor
  · apply Finset.sup_le
    rintro ⟨l,k⟩ hp
    have := ((mem_cells hd).mp hp).1
    change l ≤ (h-1)/d
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)
  · apply Finset.sup_le
    rintro ⟨l,k⟩ hp
    have := ((mem_cells hd).mp hp).2.1
    change k ≤ (n-h)/d
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)

lemma straight_plot (hd : 0 < d)
    (hu : ∀ p ∈ cells n h (centerAP F h) d, u < p.2) :
    cells n h (straight F h) d ⊆
      plot (leftSize (cells n h (centerAP F h) d)) (rightSize (cells n h (centerAP F h) d)) u 3 := by
  rintro ⟨l,k⟩ hp
  obtain ⟨hl,hk,hp',hs⟩ := (mem_cells hd).mp hp
  have h4 := high_size (straight_sub _ _ hs)
  have ht := grid_size h d l k
  have hc : (l,k) ∈ cells n h (centerAP F h) d := (mem_cells hd).mpr
    ⟨hl,hk,hp',mem_filter.mpr ⟨high_sub _ _ (straight_sub _ _ hs),straight_good hs⟩⟩
  exact plot_mem.mpr ⟨le_sup (f:=Prod.fst) hc,hu _ hc,le_sup (f:=Prod.snd) hc,by omega⟩

end Erdos272.Balance
