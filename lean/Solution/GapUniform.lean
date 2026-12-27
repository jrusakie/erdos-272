import Solution.GapPivot

namespace Erdos272.Duel
open Finset Gaps
open scoped Classical

variable {F A B : Family} {n x y d e z k p : ℕ} {S T : Row}

lemma through_two (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hy : ∀ S ∈ F, x ∈ S ∧ y ∈ S) (hxy : 0 < x → x ≠ y) : #F ≤ n := by
  rcases F.eq_empty_or_nonempty with h|⟨U,hu⟩
  · simp [h]
  obtain ⟨hx,hy'⟩ := hy _ hu
  have ha := board_sub hf _ hu hx
  have hb := board_sub hf _ hu hy'
  have he := hxy (mem_Icc.mp ha).1
  have hc : #({x,y} : Row) = 2 := by simp [he]
  have hw := wu_board hf hn (board_sub hf)
    (insert_subset ha (singleton_subset_iff.mpr hb)) hc.ge
    (fun S hs ↦ insert_subset (hy _ hs).1 (singleton_subset_iff.mpr (hy _ hs).2))
    (fun S hs eq ↦ hn S hs (eq.symm ▸ good_pair x y))
  rw [Nat.card_Icc,hc] at hw
  omega

lemma neighbor_limit (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hd : 0 < d) (p : ℕ) : #(F.filter (fun S ↦ Neighbor S p d)) ≤ 2*n := by
  let G := fun a ↦ F.filter fun S ↦ p ∈ S ∧ a ∈ S
  have hl (a : ℕ) (ha : 0 < p → p ≠ a) : #(G a) ≤ n := by
    have hu : G a ⊆ F := filter_subset _ _
    exact through_two (legal_sub hf hu) (fun S hs ↦ hn S (hu hs))
      (fun S hs ↦ (mem_filter.mp hs).2) ha
  have ht : F.filter (fun S ↦ Neighbor S p d) ⊆ G (p-d) ∪ G (p+d) := by
    intro S hs
    obtain ⟨hS,hp,h⟩ := mem_filter.mp hs
    exact mem_union.mpr (h.imp (fun h ↦ mem_filter.mpr ⟨hS,hp,h⟩)
      (fun h ↦ mem_filter.mpr ⟨hS,hp,h⟩))
  exact (card_le_card ht).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (hl _ (by omega)) (hl _ (by omega))).trans (by omega)))

theorem uniform (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hk : ∀ S ∈ F, #S ≤ k) (hd : 0 < d) :
    ∑ S ∈ F, #(starts S d) ≤ 4*n*k := by
  obtain ⟨p,hp⟩ := pivot hf hm hk hd
  let G := F.filter fun S ↦ Neighbor S p d
  let H := F.filter fun S ↦ ¬ Neighbor S p d
  have hg : G ⊆ F := filter_subset _ _
  have hh : H ⊆ F := filter_subset _ _
  have hg' : ∑ S ∈ G, #(starts S d) ≤ 2*n*k := by
    have hl := sum_le_sum (s:=G) (fun S hs ↦ (card_le_card
      (show starts S d ⊆ S from filter_subset _ _)).trans (hk _ (hg hs)))
    rw [sum_const,smul_eq_mul] at hl
    exact hl.trans (Nat.mul_le_mul_right _ (neighbor_limit hf hn hd p))
  have hh' : ∑ S ∈ H, #(starts S d) ≤ n*(2*k) := by
    rw [count_starts (legal_sub hf hh)]
    have hl (x : ℕ) : #(group H d x) ≤ 2*k := by
      have hu : group H d x ⊆ group F d x := by
        intro S hs
        exact mem_filter.mpr ⟨hh (group_sub H d x hs),group_next H d x _ hs⟩
      by_contra! h
      obtain ⟨S,hs,hS⟩ := hp x (group H d x) hu h
      exact (mem_filter.mp (group_sub H d x hs)).2 hS
    simpa [Nat.card_Icc] using sum_le_sum (s:=Icc 1 n) (fun x _ ↦ hl x)
  rw [← sum_filter_add_sum_filter_not F (fun S ↦ Neighbor S p d)]
  exact (Nat.add_le_add hg' hh').trans (by linarith)

end Erdos272.Duel
