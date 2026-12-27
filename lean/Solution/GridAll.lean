import Solution.GridCost

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star Stock
open scoped Classical
variable {F H G : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

lemma grid_dvd (hl : d*i < h) (hx : x ∈ grid h d i j) :
    d ∣ Nat.dist h x := by
  simp only [grid,mem_union,mem_image,mem_range,Nat.lt_succ_iff] at hx
  unfold Nat.dist
  rcases hx with ⟨k,hk,hx⟩|⟨k,_,hx⟩
  · have := Nat.mul_le_mul_left d hk
    exact ⟨k,by omega⟩
  · exact ⟨k,by omega⟩

lemma free_pitch (hm : Meets F) (he : Branch F h e) (hd : 0 < d)
    (hu : (cells n h (straight F h) d).Nonempty) : ¬ e ∣ d := by
  obtain ⟨⟨i,j⟩,hp⟩ := hu
  obtain ⟨hl,_,_,hs⟩ := (mem_cells hd).mp hp
  obtain ⟨x,hx,hx'⟩ := off_site hm he (straight_sub _ _ hs)
  exact fun hdiv ↦ hx' (residue_iff.mpr (hdiv.trans (grid_dvd hl hx)))

noncomputable def revenue (F : Family) (h e d : ℕ) :=
  (usable F h e).filter fun p ↦ pitch h p = d

lemma payment_pitch (hm : Meets F) (he : Branch F h e) (hh : h ∈ Icc 1 n)
    (hc : protectedCut (longRows F h) (reserved (Omits F h)) h) (hd : 0 < d) :
    6*#(cells n h (straight F h) d) ≤ 5*#(revenue F h e d) + 700*(n/d+1) := by
  rcases (cells n h (straight F h) d).eq_empty_or_nonempty with h0|hne
  · simp [h0]
  have hfree := free_pitch hm he hd hne
  have hsub : earnings (straight F h) (reserved (Omits F h)) h d ⊆ revenue F h e d := by
    intro p hp
    obtain ⟨hp',ha⟩ := mem_filter.mp hp
    obtain ⟨hs,hp''⟩ := mem_filter.mp hp'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hs,ha⟩,?_⟩,hp''⟩
    rintro ⟨h1,h2⟩
    apply hfree
    rw [← hp'']
    exact Nat.dvd_gcd (residue_iff.mp h1) (residue_iff.mp h2)
  exact (grid_cost hh hd hc ((straight_sub _ _).trans (high_sub _ _)) (long_size _ _)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (card_le_card hsub)) _)

lemma straight_cover (hf : IsArithInterSet n F) (h : ℕ) :
    #(straight F h) ≤ ∑ i ∈ range n, #(cells n h (straight F h) (i+1)) := by
  let L := fun i ↦ (cells n h (straight F h) (i+1)).image (fun p ↦ grid h (i+1) p.1 p.2)
  have hu : straight F h ⊆ (range n).biUnion L := by
    intro S hs
    have ht := high_sub _ _ (straight_sub _ _ hs)
    have hF := long_sub _ _ ht
    obtain ⟨d,hd,hdn,hline⟩ := pitch_of hf hF (long_size _ _ _ ht) (straight_good hs)
    obtain ⟨i,j,hi,hj,hle,he⟩ := line_grid (mem_filter.mp hline).2 (board_sub hf _ hF)
      (long_center _ _ _ ht)
    refine mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩
    unfold L
    rw [Nat.sub_add_cancel hd]
    exact mem_image.mpr ⟨(i,j),(mem_cells hd).mpr ⟨hi,hj,by omega,he ▸ hs⟩,he.symm⟩
  exact (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ ↦ card_image_le)))

lemma usable_count (F : Family) (n h e : ℕ) :
    (∑ i ∈ range n, #(revenue F h e (i+1))) ≤ #(usable F h e) := by
  let f := fun i ↦ revenue F h e (i+1)
  have hd : (range n : Set ℕ).PairwiseDisjoint f := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro i _ j _ ⟨p,hp⟩
    obtain ⟨hi,hj⟩ := mem_inter.mp hp
    exact Nat.succ.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  change (∑ i ∈ range n, #(f i)) ≤ _
  rw [← card_biUnion hd]
  apply card_le_card
  intro p hp
  obtain ⟨_,_,hi⟩ := mem_biUnion.mp hp
  exact (mem_filter.mp hi).1

theorem grid_payment (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (ho : Oriented F h) (he : Branch F h e) : GridPayment n F h e := by
  have hc := protected_of hf hm ho
  have h1 := sum_le_sum (s:=range n)
    (fun i _ ↦ payment_pitch hm he hh hc (show 0 < i+1 by omega))
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,mul_one] at h1
  unfold GridPayment allowance Gaps.harmonic
  exact ((Nat.mul_le_mul_left 6 (straight_cover hf h)).trans h1).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 5 (usable_count F n h e))
      (Nat.mul_le_mul_right _ (by decide : 700 ≤ 50000)))

end Erdos272.Scale
