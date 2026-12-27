import Solution.CrossFacts

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e : ℕ} {S T : Row}

def skip (m d : ℕ) := ¬ m ∣ d

def rate (n m : ℕ) := (n/m-1).choose 2

def toll (n h m : ℕ) := edges (aligned h m (outside n h))

lemma toll_mem {i j : ℕ} :
    (i,j) ∈ toll n h m ↔ (i,j) ∈ edges (outside n h) ∧ m ∣ pitch h (i,j) := by
  simp only [toll,mem_edges,Scale.aligned,mem_filter,residue_iff,pitch,Nat.dvd_gcd_iff]
  tauto

lemma toll_min (hh : h ∈ Icc 1 n) (hm : 0 < m) : rate n m ≤ #(toll n h m) := by
  rw [toll,edges_exact]
  have := full_blocks hh hm
  exact Nat.choose_le_choose 2 (by omega)

lemma toll_sub (n h m e : ℕ) : toll n h m ∪ toll n h e ⊆ forbidden n h (skip m) (skip e) := by
  rintro ⟨i,j⟩ hp
  rcases mem_union.mp hp with he|he
  · obtain ⟨h1,h2⟩ := toll_mem.mp he
    exact mem_filter.mpr ⟨h1,fun t ↦ t.1 h2⟩
  obtain ⟨h1,h2⟩ := toll_mem.mp he
  exact mem_filter.mpr ⟨h1,fun t ↦ t.2 h2⟩

lemma one_loss (hh : h ∈ Icc 1 n) (hm : 0 < m) :
    rate n m ≤ #(forbidden n h (skip m) (skip m)) :=
  (toll_min hh hm).trans (card_le_card ((subset_union_left).trans (toll_sub _ _ _ _)))

lemma save (n h e : ℕ) (hm : 0 < m) :
    #(windfall n h (skip m) (skip e)) + ((n-1)/4)/m ≤ (n-1)/4 := by
  let q := (n-1)/4
  let A := windfall n h (skip m) (skip e)
  have ha : A ⊆ segment q := filter_subset _ _
  have hb : #(segment (q/m)) ≤ #((segment q) \ A) := by
    refine card_le_card_of_injOn (m*·) ?_ ?_
    · intro i hi
      obtain ⟨hi,hu⟩ := mem_Icc.mp hi
      have hh := (Nat.mul_le_mul_left m hu).trans (Nat.mul_div_le _ _)
      refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hi,hh⟩,?_⟩
      exact fun ha ↦ (mem_filter.mp ha).2.2.2.1 (dvd_mul_right _ _)
    · exact fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hm he
  rw [card_sdiff_of_subset ha,segment_card,segment_card] at hb
  have hc := card_le_card ha
  rw [segment_card] at hc
  change #A + q/m ≤ q
  omega

lemma Dual.one (c : Dual n h x y F) (hm : 0 < m) (ht : Test (longRows F h) h (skip m)) :
    1 + rate n m + ((n-1)/4)/m < #(goodRows F h) := by
  have := c.room (fees_bound c.board c.legal (Subset.refl _) ht ht)
  have := save n h m hm
  have := one_loss c.board hm
  omega

lemma peak_bound (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) {P Q : ℕ → Prop}
    (hc : Test (longRows F h) h P) (he : Test (longRows F h) h Q) :
    #(longRows F h) + #(forbidden n h P Q) ≤
      (n-1).choose 2 + #(peaks n h F (longRows F h) P Q) := by
  have hu : allowance (longRows F h) h P Q ⊆ (edges (outside n h)).filter
      (fun p ↦ P (pitch h p) ∧ Q (pitch h p)) :=
    filter_subset_filter _ (view_subset hf (Subset.refl _))
  have h1 := (peak_bill hh hf hst (Subset.refl _) hc he).trans
    (Nat.add_le_add_right (card_le_card hu) _)
  have h2 := card_filter_add_card_filter_not (s:=edges (outside n h))
    (fun p ↦ P (pitch h p) ∧ Q (pitch h p))
  have h3 := edges_exact (outside n h)
  rw [outside_card hh] at h3
  have h4 : #((edges (outside n h)).filter (fun p ↦ P (pitch h p) ∧ Q (pitch h p))) +
      #(forbidden n h P Q) = #(edges (outside n h)) := by
    unfold forbidden
    convert h2 using 1
  omega

lemma Dual.sharp (c : Dual n h x y F) (hm : 0 < m) (ht : Test (longRows F h) h (skip m))
    (hs : ({x,y} : Row) ∈ Omits F h) :
    rate n m + (n-1)/4 + (if y-x=2 then 1 else 0) < #(goodRows F h) := by
  have := c.room (peak_bound c.board c.legal c.strict ht ht)
  have := one_loss c.board hm
  have h2 : #({x,y} : Row) = 2 := by simp [c.order.ne]
  have := peak_single c.legal c.meet hs h2 (longRows F h) (skip m) (skip m)
  split
  · have := peak_zero c.board c.legal c.meet c.strict c.left c.right (by omega) hs
      (longRows F h) (skip m) (skip m)
    have := card_eq_zero.mpr this
    omega
  omega

end Erdos272.Cross
