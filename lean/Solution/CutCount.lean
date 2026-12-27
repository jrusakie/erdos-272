import Solution.CutCharge

namespace Erdos272.Star
open Finset

variable {n h c u d : ℕ} {D : Finset Pair} {G H : Family}

private lemma left (n : ℕ) (G : Family) (hc : Cut H D h c) (hd : 0 < d) :
    #(outer (leftSize (cells n h G d))) ≤ #((earnings G D h d).filter fun p ↦ p.2 ≤ h) := by
  refine card_le_card_of_injOn (chargeL h d) ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hw,hi⟩ := mem_outer.mp hp
    have hij := (mem_wing.mp hw).1
    have ha := Nat.mul_pos hd hi
    have hb := Nat.mul_lt_mul_of_pos_left hij hd
    obtain ⟨hj,he⟩ := left_charge hd hw
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨he,?_,?_,?_⟩,Nat.sub_le _ _⟩
    · change h-d*j ≠ h
      omega
    · change h-d*i ≠ h
      omega
    · intro hm
      exact (Nat.sub_le _ _).not_gt (show h < h-d*j from (hc.position _ hm).1)
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have ha := (mem_outer.mp hp).1
    have hb := (mem_outer.mp hq).1
    have h1 := (left_charge hd ha).1
    have h2 := (left_charge hd hb).1
    have hi := Nat.mul_lt_mul_of_pos_left (mem_wing.mp ha).1 hd
    have hk := Nat.mul_lt_mul_of_pos_left (mem_wing.mp hb).1 hd
    simp only [chargeL,Prod.mk.injEq] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (show d*i=d*k by omega))
      (Nat.eq_of_mul_eq_mul_left hd (show d*j=d*l by omega))

private lemma right (n : ℕ) (hc : Cut H D h c) (hg : G ⊆ H) (hd : 0 < d)
    (hu : h+d*u < c) (hu' : c ≤ h+d*(u+1)) :
    #(safe u (rightSize (cells n h G d))) ≤
      #(((earnings G D h d).filter fun p ↦ ¬ p.2 ≤ h).filter fun p ↦ h ≤ p.1) := by
  refine card_le_card_of_injOn (chargeR h d) ?_ ?_
  · rintro ⟨i,j⟩ hp
    have hw := (mem_outer.mp (mem_filter.mp hp).1).1
    have hj := Nat.mul_pos hd (show 0 < j from (Nat.zero_le i).trans_lt (mem_wing.mp hw).1)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨safe_charge hc hg hd hu hu' hp,
      by change ¬ h+d*j ≤ h; omega⟩,Nat.le_add_right _ _⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
    simp only [chargeR,Prod.mk.injEq] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (show d*i=d*k by omega))
      (Nat.eq_of_mul_eq_mul_left hd (show d*j=d*l by omega))

private lemma middle (hc : Cut H D h c) (hd : 0 < d)
    (hu : ∀ p ∈ cells n h G d, u < p.2) :
    #(mixed (fill (cells n h G d) u)) ≤
      #(((earnings G D h d).filter fun p ↦ ¬ p.2 ≤ h).filter fun p ↦ ¬ h ≤ p.1) := by
  refine card_le_card_of_injOn (chargeM h d) ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hl,he⟩ := filled_charge hc hd hu hp
    have hi := Nat.mul_pos hd (mem_mixed.mp hp).2.1
    have hj := Nat.mul_pos hd (mem_mixed.mp hp).2.2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,by change ¬ h+d*j ≤ h; omega⟩,
      by change ¬ h ≤ h-d*i; omega⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have hi := (filled_charge hc hd hu hp).1
    have hk := (filled_charge hc hd hu hq).1
    simp only [chargeM,Prod.mk.injEq] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (show d*i=d*k by omega))
      (Nat.eq_of_mul_eq_mul_left hd (show d*j=d*l by omega))

lemma cut_revenue (n : ℕ) (hc : Cut H D h c) (hg : G ⊆ H) (hd : 0 < d)
    (hu : h+d*u < c) (hu' : c ≤ h+d*(u+1))
    (hh : ∀ p ∈ cells n h G d, u < p.2) :
    #(outer (leftSize (cells n h G d))) + #(safe u (rightSize (cells n h G d))) +
      #(mixed (fill (cells n h G d) u)) ≤ #(earnings G D h d) := by
  rw [add_assoc]
  have he := Nat.add_le_add (left n G hc hd)
    (Nat.add_le_add (right n hc hg hd hu hu')
      (middle (n:=n) (G:=G) (u:=u) hc hd hh))
  rw [card_filter_add_card_filter_not,card_filter_add_card_filter_not] at he
  exact he

lemma earnings_bound (n : ℕ) (hc : Cut H D h c) (hg : G ⊆ H) (hd : 0 < d)
    (hs : ∀ S ∈ H, 3 ≤ #S) :
    #(cells n h G d) ≤ #(earnings G D h d) := by
  rcases (cells n h G d).eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨u,hu,hu'⟩ := cut_at hc.right hd
  have hh := reach_cell (n:=n) hc hg hd hu hs
  apply (filled_count hh hne).trans
  exact cut_revenue n hc hg hd hu hu' (fun p hp ↦ (hh p hp).1)

theorem cut_bound (hf : IsArithInterSet n H) (hr : Centered H h)
    (hc : Cut H D h c) (hs : ∀ S ∈ H, 3 ≤ #S) : #H ≤ #(budget H h D) := by
  let G := frame H h D
  let f := earnings G D h
  have hdis : (segment n : Set ℕ).PairwiseDisjoint f := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro d _ e _ ⟨p,hp⟩
    obtain ⟨hd,he⟩ := mem_inter.mp hp
    exact (mem_filter.mp (mem_filter.mp hd).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp he).1).2
  have hbudget : #G ≤ #(budget G h D) := by
    apply (frames_cover hf hr hc hs).trans
    calc
      _ ≤ ∑ d ∈ segment n, #(f d) := sum_le_sum fun d hd ↦
        earnings_bound n hc (frame_sub _ _ _) (mem_Icc.mp hd).1 hs
      _ ≤ _ := by
        rw [← card_biUnion hdis]
        apply card_le_card
        intro p hp
        obtain ⟨d,_,ht⟩ := mem_biUnion.mp hp
        obtain ⟨he,ha⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨(mem_filter.mp he).1,ha⟩
  have hpeel := peel_cut H h D
  unfold G at hbudget
  omega

end Erdos272.Star
