import Solution.Sieve

namespace Erdos272.Star
open Finset

/-- Distances on a single side of the common point, including distance zero. -/
def wing (v : ℕ) : Finset (ℕ × ℕ) :=
  ((range (v+1)) ×ˢ (range (v+1))).filter fun p ↦ p.1 < p.2 ∧ p.1.Coprime p.2

def bad (a b : ℕ) : Finset (ℕ × ℕ) :=
  (segment a ×ˢ segment b).filter fun p ↦ ¬ p.1.Coprime p.2

@[simp]
lemma mem_wing {i j v : ℕ} : (i,j) ∈ wing v ↔ i < j ∧ j ≤ v ∧ i.Coprime j := by
  simp only [wing,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h ↦ ⟨h.2.1,h.1.2,h.2.2⟩,fun h ↦ ⟨⟨h.1.le.trans h.2.1,h.2.1⟩,h.1,h.2.2⟩⟩

@[simp]
lemma mem_bad {i j a b : ℕ} : (i,j) ∈ bad a b ↔
    (1 ≤ i ∧ i ≤ a) ∧ (1 ≤ j ∧ j ≤ b) ∧ ¬i.Coprime j := by
  simp only [bad,mem_filter,mem_product,segment,mem_Icc,and_assoc]

private lemma off_bound (v : ℕ) (hv : 1 ≤ v) :
    v*v-v+2 ≤ #(misses v) + 2 * #(wing v) := by
  let U := insert (0,1) (insert (1,0) (segment v).offDiag)
  have hc : #U = v*v-v+2 := by
    unfold U
    rw [card_insert_of_notMem,card_insert_of_notMem,offDiag_card,segment_card]
    · simp [mem_offDiag,segment]
    · simp [mem_offDiag,segment]
  have sub : U ⊆ misses v ∪ (wing v ∪ (wing v).image Prod.swap) := by
    rintro ⟨i,j⟩ h
    simp only [U,mem_insert,Prod.mk.injEq] at h
    have h01 : (0,1) ∈ wing v :=
      mem_wing.mpr ⟨by decide,hv,Nat.coprime_one_right 0⟩
    simp only [mem_union]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ho
    · exact .inr (.inl h01)
    · exact .inr (.inr (mem_image.mpr ⟨(0,1),h01,rfl⟩))
    by_cases hco : i.Coprime j
    · right
      obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp ho
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact .inl (mem_wing.mpr ⟨hlt,(mem_Icc.mp hj).2,hco⟩)
      · exact .inr (mem_image.mpr ⟨(j,i),mem_wing.mpr ⟨hgt,(mem_Icc.mp hi).2,hco.symm⟩,rfl⟩)
    · exact .inl (mem_filter.mpr ⟨ho,hco⟩)
  rw [← hc,two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) _))

private lemma diag_bound (v : ℕ) : #(bad v v) ≤ #(misses v) + (v-1) := by
  have sub : bad v v ⊆ misses v ∪ (Icc 2 v).image (fun i ↦ (i,i)) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj,hc⟩ := mem_bad.mp h
    by_cases he : i=j
    · subst j
      rw [Nat.coprime_self] at hc
      exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_Icc.mpr ⟨by omega,hi.2⟩,rfl⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨mem_Icc.mpr hi,mem_Icc.mpr hj,he⟩,hc⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_image_le.trans
  rw [Nat.card_Icc]
  omega

lemma square_bound (v : ℕ) : #(bad v v) + 2*v ≤ 2 * #(wing v) + 1 := by
  by_cases hv : 1 ≤ v
  · have h := misses_bound v
    have hd := diag_bound v
    have ho := off_bound v hv
    rcases hv.eq_or_lt with he|hl
    · subst v
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ v by omega)
    rw [show 2+k-2 = k by omega] at h
    rw [show 2+k-1 = k+1 by omega] at hd
    rw [show (2+k)*(2+k)-(2+k) = (2+k)*(1+k) by
      nth_rw 2 [show 2+k=(1+k)+1 by omega]
      rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]] at ho
    nlinarith
  · have he : v = 0 := by omega
    simp [he,bad,segment]

private lemma transpose (a b : ℕ) : #(bad a b) = #(bad b a) := by
  suffices h : ∀ i j, #(bad i j) ≤ #(bad j i) from le_antisymm (h a b) (h b a)
  intro i j
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨k,l⟩ hk
    obtain ⟨h1,h2,h3⟩ := mem_bad.mp hk
    exact mem_bad.mpr ⟨h2,h1,fun h ↦ h3 h.symm⟩
  · exact fun _ _ _ _ he ↦ congrArg Prod.swap he

private lemma rect (a b : ℕ) : 2 * #(bad a b) ≤ #(bad a a) + #(bad b b) := by
  suffices h : ∀ i j, i ≤ j → 2 * #(bad i j) ≤ #(bad i i) + #(bad j j) by
    rcases le_total a b with hab|hba
    · exact h a b hab
    · rw [transpose,add_comm]
      exact h b a hba
  intro i j hij
  have hs : bad i j ∪ bad j i ⊆ bad j j := by
    rintro ⟨k,l⟩ he
    simp only [mem_union,mem_bad] at he ⊢
    rcases he with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact ⟨⟨h1.1,h1.2.trans hij⟩,h2,h3⟩
    · exact ⟨h1,⟨h2.1,h2.2.trans hij⟩,h3⟩
  have ht : bad i j ∩ bad j i ⊆ bad i i := by
    rintro ⟨k,l⟩ he
    simp only [mem_inter,mem_bad] at he ⊢
    exact ⟨he.1.1,he.2.2.1,he.1.2.2⟩
  have he := card_union_add_card_inter (bad i j) (bad j i)
  rw [transpose j i] at he
  have := card_le_card hs
  have := card_le_card ht
  omega

/-- Enough same-side pairs to pay for all axis cells and all noncoprime cells,
    apart from at most one unit when both sides allow two steps. -/
theorem rectangle (a b : ℕ) :
    a + b + #(bad a b) ≤ #(wing a) + #(wing b) + if 2 ≤ a ∧ 2 ≤ b then 1 else 0 := by
  have ha := square_bound a
  have hb := square_bound b
  split
  · have h := rect a b
    omega
  · next hn =>
    have h : bad a b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j⟩ hm
      obtain ⟨hi,hj,hc⟩ := mem_bad.mp hm
      rcases (show i=1 ∨ j=1 by omega) with he|he
      · subst i
        exact hc (Nat.coprime_one_left _)
      · subst j
        exact hc (Nat.coprime_one_right _)
    rw [h,card_empty]
    omega

end Erdos272.Star
