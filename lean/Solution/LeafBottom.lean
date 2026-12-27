import Solution.LeafPiece
namespace Erdos272.Cross.Solver
open Finset Balance
variable {L R D m s Z u N n e t w l k i : ℕ}

def amount (N : ℕ) := Scale.total (fun d ↦ Stock.quota (N/d)) (N/2)

lemma stock_eq (N : ℕ) : Stock.stock N = amount N := by
  suffices hh : ∀ k, ∑ i ∈ range k, Stock.quota (N/(i+1)) =
      Scale.total (fun d ↦ Stock.quota (N/d)) k from hh (N/2)
  intro k
  induction k with
  | zero => simp [Scale.total]
  | succ k ih => rw [sum_range_succ,ih,Scale.total]

lemma stock_upper (hn : n ≤ N) : Stock.stock n ≤ amount N := by
  rw [← stock_eq]
  unfold Stock.stock
  exact (sum_le_sum (s:=range (n/2)) (f:=fun i ↦ Stock.quota (n/(i+1)))
    (g:=fun i ↦ Stock.quota (N/(i+1))) (fun _ _ ↦ Stock.quota_mono (Nat.div_le_div_right hn))).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_div_right hn)) (fun _ _ _ ↦ Nat.zero_le _))

def valid (n N i : ℕ) := decide (i ≤ 3 ∨ amount N ≤ pairs (n-(i-1)) + n/4)

lemma bottom_ok (c : Challenge L R D m s Z u)
    (hn : n ≤ L+R) (hN : L+R ≤ N) (hv : valid n N i = true) : i ≤ s := by
  unfold valid at hv
  rw [decide_eq_true_eq,pair_eq] at hv
  rcases hv with hv|hv
  · exact hv.trans c.triple
  by_contra! h
  exact (c.stock.trans_le ((stock_upper hN).trans hv)).not_ge
    (Nat.add_le_add (Nat.choose_le_choose 2 (show n-(i-1) ≤ L+R-s by omega)) (Nat.div_le_div_right hn))

def empty (e N l k t w : ℕ) := decide
  (k<l ∨ w<t ∨ N-l≤2 ∨ (e ≠ 0 ∧ (N/e+1<t ∨ N-l≤e)))

lemma empty_sound (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (b : Contains L R s n N l k t w) (hx : empty e N l k t w = true) : False := by
  obtain ⟨_,hN,hl,hk,ht,hw,_⟩ := b
  rw [empty,decide_eq_true_eq] at hx
  have := c.gap
  have := c.ends
  rcases hx with hh|hh|hh|⟨he,hx⟩
  · omega
  · omega
  · omega
  have he' := (h.active.resolve_left he).2
  have := h.active.resolve_left he
  have hw' := (h.known he).2.2.trans (Nat.add_le_add_right (Nat.div_le_div_right hN) 1)
  exact hx.elim (fun h ↦ h.not_ge (ht.trans hw')) (fun _ ↦ by omega)

lemma trimmed (c : Challenge L R D m s Z u)
    (hN : L+R ≤ N) : L ≤ N-3 ∧ s ≤ N/2+1 := by
  have := c.ends
  have := c.gap
  exact ⟨by omega,c.extent.trans (Nat.add_le_add_right (Nat.div_le_div_right hN) 1)⟩

end Erdos272.Cross.Solver
