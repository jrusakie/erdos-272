import Solution.TailDensity

namespace Erdos272.Density
open Finset Erdos272.Star
variable {a b d i j u : ℕ} {C : Finset Pair}

lemma outer_bound (a : ℕ) : 3*a^2 ≤ 10*#(outer a) + 344*a + 5 := by
  have sub : segment a ×ˢ segment a ⊆
      bad a a ∪ (outer a ∪ (outer a).image Prod.swap) ∪ {(1,1)} := by
    rintro ⟨i,j⟩ hs
    simp only [mem_product,segment,mem_Icc] at hs
    simp only [mem_union]
    by_cases hco : i.Coprime j
    · rcases lt_trichotomy i j with hij|hij|hij
      · exact .inl (.inr (.inl (mem_outer.mpr ⟨mem_wing.mpr ⟨hij,hs.2.2,hco⟩,hs.1.1⟩)))
      · subst j
        have h1 := (Nat.coprime_self _).mp hco
        exact .inr (by simp [h1])
      · exact .inl (.inr (.inr (mem_image.mpr
          ⟨(j,i),mem_outer.mpr ⟨mem_wing.mpr ⟨hij,hs.1.2,hco.symm⟩,hs.2.1⟩,rfl⟩)))
    · exact .inl (.inl (mem_bad.mpr ⟨hs.1,hs.2,hco⟩))
  have he := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)) _))
  rw [card_product,segment_card,card_singleton] at he
  linarith only [he,two_fifths a a]

def Clear (C : Finset Pair) (u : ℕ) := u=0 ∨ ∀ p ∈ C, u < p.2

lemma filled_size (hh : Clear C u) : #(fill C u) = #C + leftSize C * u := by
  have hd : Disjoint C (segment (leftSize C) ×ˢ segment u) := by
    apply disjoint_left.mpr
    intro p hp hq
    have := mem_Icc.mp (mem_product.mp hq).2
    rcases hh with h|h
    · omega
    · exact (h p hp).not_ge this.2
  rw [fill,card_union_of_disjoint hd,card_product,segment_card,segment_card]

lemma filled_mixed (ha : leftSize C=a) (hb : rightSize C=b)
    (hu : u ≤ b) (hh : Clear C u) :
    5*#C + 5*a*u ≤ 5*#(mixed (fill C u)) + 2*a*b + 177*(a+b)+10 := by
  let L := (range (a+1)).image (fun i ↦ (i,0))
  let R := (range (b+1)).image (fun j ↦ (0,j))
  have hs : fill C u ⊆ L ∪ R ∪ bad a b ∪ mixed (fill C u) := by
    rintro ⟨i,j⟩ hp
    have he : i ≤ a ∧ j ≤ b := by
      rcases mem_union.mp hp with hc|hd
      · exact ⟨(le_sup (f:=Prod.fst) hc).trans_eq ha,(le_sup (f:=Prod.snd) hc).trans_eq hb⟩
      · obtain ⟨hi,hj⟩ := mem_product.mp hd
        exact ⟨(mem_Icc.mp hi).2.trans_eq ha,(mem_Icc.mp hj).2.trans hu⟩
    simp only [mem_union]
    by_cases hi : i=0
    · subst i
      exact .inl (.inl (.inr (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)))
    by_cases hj : j=0
    · subst j
      exact .inl (.inl (.inl (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)))
    by_cases hc : i.Coprime j
    · exact .inr (mem_mixed.mpr ⟨hp,by omega,by omega,hc⟩)
    · exact .inl (.inr (mem_bad.mpr ⟨by omega,by omega,hc⟩))
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le (L ∪ R) (bad a b)
  have h3 := card_union_le L R
  have h4 : #L ≤ a+1 := card_image_le.trans (card_range _).le
  have h5 : #R ≤ b+1 := card_image_le.trans (card_range _).le
  rw [filled_size hh,ha] at h1
  linarith only [h1,h2,h3,h4,h5,two_fifths a b]

lemma area (ha : leftSize C=a) (hb : rightSize C=b) (hu : u ≤ b) (hh : Clear C u) :
    #C ≤ a*(b-u)+a+b+1 := by
  have he : C ⊆ range (a+1) ×ˢ Icc u b := by
    intro p hp
    have hi := (le_sup (f:=Prod.fst) hp).trans_eq ha
    have hj := (le_sup (f:=Prod.snd) hp).trans_eq hb
    refine mem_product.mpr ⟨mem_range.mpr (by omega),mem_Icc.mpr ⟨?_,hj⟩⟩
    rcases hh with h|h
    · omega
    · exact (h p hp).le
  have ht := card_le_card he
  rw [card_product,card_range,Nat.card_Icc,show b+1-u=b-u+1 by omega] at ht
  linarith only [ht,Nat.sub_le b u]

lemma safe_bound (hh : Clear C u) (hne : C.Nonempty) (hb : rightSize C = b) :
    u ≤ b ∧ #(outer b) ≤ #(safe u b) + u*(b-u) := by
  obtain ⟨p,hp⟩ := hne
  have hle := (le_sup (f:=Prod.snd) hp).trans_eq hb
  by_cases hv : u < b
  · have hs := safe_size u (b-u) (by omega)
    rw [Nat.add_sub_of_le hv.le] at hs
    exact ⟨hv.le,by omega⟩
  · have h0 : u=0 := hh.resolve_right (fun h ↦ hv ((h p hp).trans_le hle))
    have hb' : b=0 := by omega
    have hzero : outer 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j⟩ hp
      obtain ⟨hl,hu,_⟩ := mem_wing.mp (mem_outer.mp hp).1
      omega
    simp [h0,hb',hzero]

lemma balance (a u v : ℕ) :
    12*a*v+10*u*v ≤ 3*(a+(u+v))^2 := by
  have he := Scale.product_sq (a+u) v
  linarith only [he,Nat.zero_le (u*v)]

theorem density (hh : Clear C u) (hne : C.Nonempty) :
    6*#C ≤ 5*(#(outer (leftSize C)) + #(safe u (rightSize C)) + #(mixed (fill C u))) +
      350*(leftSize C + rightSize C+1) := by
  let a := leftSize C
  let b := rightSize C
  obtain ⟨hu,hs⟩ := safe_bound hh hne (rfl : rightSize C=b)
  have he := balance a u (b-u)
  rw [Nat.add_sub_of_le hu] at he
  have h1 := filled_mixed (rfl : leftSize C=a) (rfl : rightSize C=b) hu hh
  have h2 := area (rfl : leftSize C=a) (rfl : rightSize C=b) hu hh
  have h3 := congrArg (a*·) (Nat.add_sub_of_le hu)
  change 6*#C ≤ 5*(#(outer a)+#(safe u b)+#(mixed (fill C u))) + 350*(a+b+1)
  linarith only [hs,h1,h2,h3,he,outer_bound a,outer_bound b]

end Erdos272.Density
