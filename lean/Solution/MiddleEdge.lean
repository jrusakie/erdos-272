import Solution.GapWeight

namespace Erdos272
open Finset
open scoped Classical

variable {F : Family} {n h k s x d : ℕ} {S T E : Row}

/-- Rows missing at least one of the two consecutive middle sites. -/
noncomputable def offMiddle (F : Family) (k : ℕ) :=
  F.filter fun S ↦ ¬(k ∈ S ∧ k+1 ∈ S)

lemma ordinary_middle (hk : n ≤ 2*k) (hs : S ⊆ Icc 1 n) (ho : Ordinary S)
    (hl : k < #S) : k ∈ S ∧ k+1 ∈ S := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Intervals.bounds ho
  have ha' := mem_Icc.mp (hs ha)
  have hb' := mem_Icc.mp (hs hb)
  rw [Nat.card_Icc] at hl
  simp only [mem_Icc]
  omega

lemma good_middle (hk : n ≤ 2*k) (hs : S ⊆ Icc 1 n) (hg : Good S)
    (hl : k < #S) : k ∈ S ∧ k+1 ∈ S := by
  apply ordinary_middle hk hs _ hl
  by_contra ho
  have := sparse_progression hs hg ho
  omega

lemma axis_limit (hd : 0 < d) (hk : n ≤ 2*k) (hs : S ⊆ Icc 1 n)
    (hn : ¬ (k ∈ S ∧ k+1 ∈ S)) (hx : Next S x d) : #(axis S x d) ≤ k := by
  by_contra! h
  have hg := axis_good hd hs hx.1 hx.2.1
  have hm := good_middle hk ((axis_sub S x d).trans hs) hg h
  exact hn ⟨axis_sub S x d hm.1,axis_sub S x d hm.2⟩

lemma middle_cap (hf : IsArithInterSet n F) (hk : n ≤ 2*k) (hks : k ≤ s)
    (hs : ∀ S ∈ F, s ≤ #S) (he : ∀ S ∈ F, S ⊆ E) (hE : #E = n-1)
    (hn : ∀ S ∈ F, ¬(k ∈ S ∧ k+1 ∈ S)) (hd : 0 < d) :
    #(Gaps.group F d x) * (s-k) ≤ n-1-k := by
  let G := Gaps.group F d x
  have hsub := Gaps.group_sub F d x
  have hnext := Gaps.group_next F d x
  have hl : ∀ S ∈ G, s-k ≤ #(loose S x d) := by
    intro S hS
    have := hs S (hsub hS)
    have := axis_limit hd hk (board_sub hf S (hsub hS)) (hn S (hsub hS)) (hnext S hS)
    rw [loose,card_sdiff_of_subset (axis_sub _ _ _)]
    omega
  have hc := loose_count hd (legal_sub hf hsub) hnext
    (fun S hS ↦ he S (hsub hS)) (fun S hS ↦ hs S (hsub hS)) hl
  rw [hE] at hc
  change #G * (s-k) ≤ _
  rcases G.eq_empty_or_nonempty with h|⟨S,hS⟩
  · simp [h]
  have h1 := (hs S (hsub hS)).trans (card_le_card (he S (hsub hS)))
  have h2 := card_pos.mpr (show G.Nonempty from ⟨S,hS⟩)
  have hx : (#G-1)*(s-k) + (s-k) = #G*(s-k) := by
    rw [← Nat.succ_mul,show (#G-1).succ = #G by omega]
  rw [← hx]
  change (#G-1)*(s-k) ≤ _ at hc
  omega

lemma off_middle_weight (hf : IsArithInterSet n F) (hk : n ≤ 2*k) (hks : k ≤ s)
    (hs : ∀ S ∈ F, s ≤ #S) (he : ∀ S ∈ F, S ⊆ E) (hE : #E = n-1)
    (hn : ∀ S ∈ F, ¬(k ∈ S ∧ k+1 ∈ S)) :
    #F*(3*s-(n+2))*(s-k) ≤ 3*n*(n-1-k) := by
  have hu : ∀ d, 0 < d → (∑ S ∈ F, #(Gaps.starts S d))*(s-k) ≤ n*(n-1-k) := by
    intro d hd
    rw [Gaps.count_starts hf,sum_mul]
    have hb := sum_le_sum (s:=Icc 1 n)
      (fun x _ ↦ middle_cap (x:=x) hf hk hks hs he hE hn hd)
    rwa [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] at hb
  have ht := Nat.mul_le_mul_right (s-k) (Gaps.count_bound hf hs 2)
  change #F*(3*s-(n+2))*(s-k) ≤ _
  rw [show (2:ℕ)=1+1 by rfl,sum_range_succ,sum_range_succ,sum_range_zero] at ht
  norm_num only [Nat.reduceAdd,Nat.reduceSub,one_mul,zero_add] at ht
  linarith only [ht,hu 1 (by decide),hu 2 (by decide)]

lemma off_middle_bound (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hk : n ≤ 2*k) (hks : k ≤ s) (hs : ∀ S ∈ Omits F h, s ≤ #S)
    (hc : 3*n*(n-1-k) < ((n-1)/4+1)*(3*s-(n+2))*(s-k)) :
    #(offMiddle (Omits F h) k) ≤ (n-1)/4 := by
  let D := offMiddle (Omits F h) k
  have hsub : D ⊆ Omits F h := filter_subset _ _
  have hx := off_middle_weight (legal_sub hf (hsub.trans (omit_sub F h))) hk hks
    (fun _ hS ↦ hs _ (hsub hS)) (fun _ hS ↦ omit_outside hf (hsub hS)) (outside_card hh)
    (fun _ hS ↦ (mem_filter.mp hS).2)
  by_contra! h
  exact hc.not_ge ((Nat.mul_le_mul_right (s-k)
    (Nat.mul_le_mul_right (3*s-(n+2)) h)).trans hx)

end Erdos272
