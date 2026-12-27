import Solution.Path
import Solution.Shadow
import Solution.Rectangle

namespace Erdos272
open Finset

def Centered (F : Family) (h : ℕ) : Prop := ∀ S ∈ F, h ∈ S

namespace Star

variable {F : Family} {n h d l r : ℕ}

lemma core_grid (hf : IsArithInterSet n F) (hc : Centered F h)
    {S : Row} (hs : S ∈ core F) (hne : S ≠ {h}) :
    ∃ d l r, 0 < d ∧ d*l < h ∧ h+d*r ≤ n ∧ 0 < l+r ∧ S = grid h d l r := by
  have hfS := core_sub F hs
  have hh := hc S hfS
  have hex : (S.erase h).Nonempty := by
    by_contra! h0
    exact hne (by rw [← insert_erase hh,h0]; rfl)
  obtain ⟨x,hx,hm⟩ := exists_min_image (S.erase h) (Nat.dist h) hex
  obtain ⟨hxh,hxs⟩ := mem_erase.mp hx
  have hmin : ∀ z ∈ S, z ≠ h → Nat.dist h x ≤ Nat.dist h z :=
    fun z hz hn ↦ hm z (mem_erase.mpr ⟨hn,hz⟩)
  have he : ∀ y ∈ S, ∃ T ∈ F, S ≠ T ∧ x ∈ T ∧ y ∈ T := by
    intro y hy
    by_cases hn : x = y
    · subst y
      obtain ⟨T,ht,hn,hx,_⟩ := other_row hs hxs hh hxh
      exact ⟨T,ht,hn,hx,hx⟩
    · exact other_row hs hxs hy hn
  have hd := Nat.dist_pos_of_ne hxh.symm
  have hp : ∀ y ∈ S, path h (Nat.dist h x) S y := by
    intro y hy
    obtain ⟨T,ht,hne,hxt,hyt⟩ := he y hy
    have hg : Good (S ∩ T) := hf.2 hfS ht hne
    obtain ⟨e,he⟩ := good_paths hg inter_subset_left (mem_inter.mpr ⟨hh,hc T ht⟩)
    rw [← nearest hxh hmin (he x (mem_inter.mpr ⟨hxs,hxt⟩))]
    exact he y (mem_inter.mpr ⟨hy,hyt⟩)
  obtain ⟨l,r,ht⟩ := paths_grid (mem_powerset.mp (hf.1 hfS)) hh hxs hxh hd hp
  exact ⟨_,l,r,hd,ht⟩

def cells (n h : ℕ) (G : Family) (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p ↦
    d*p.1 < h ∧ h+d*p.2 ≤ n ∧ 0 < p.1+p.2 ∧ grid h d p.1 p.2 ∈ G

lemma mem_cells {G : Family} (hd : 0 < d) :
    (l,r) ∈ cells n h G d ↔ d*l < h ∧ h+d*r ≤ n ∧ 0 < l+r ∧ grid h d l r ∈ G := by
  simp only [cells,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  refine and_iff_right_of_imp ?_
  intro h
  have hl := Nat.mul_le_mul_right l (show 1 ≤ d from hd)
  have hr := Nat.mul_le_mul_right r (show 1 ≤ d from hd)
  rw [Nat.one_mul] at hl hr
  omega

lemma sum_cells (hf : IsArithInterSet n F) (hc : Centered F h) :
    #((core F).erase {h}) ≤ ∑ d ∈ segment n, #(cells n h (core F) d) := by
  let rows := fun d ↦ (cells n h (core F) d).image (fun p ↦ grid h d p.1 p.2)
  have sub : (core F).erase {h} ⊆ (segment n).biUnion rows := by
    intro S hs
    obtain ⟨hne,ht⟩ := mem_erase.mp hs
    obtain ⟨d,l,r,hd,hl,hr,hpos,hg⟩ := core_grid hf hc ht hne
    have hdn : d ≤ n := by
      have u := Nat.mul_le_mul_left d (show 1 ≤ l+r from hpos)
      rw [Nat.mul_one,Nat.mul_add] at u
      omega
    refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,hdn⟩,?_⟩
    exact mem_image.mpr ⟨(l,r),(mem_cells hd).mpr ⟨hl,hr,hpos,hg ▸ ht⟩,hg.symm⟩
  apply (card_le_card sub).trans
  exact card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)

abbrev leftSize (C : Finset (ℕ × ℕ)) := C.sup Prod.fst
abbrev rightSize (C : Finset (ℕ × ℕ)) := C.sup Prod.snd

def mixed (C : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  C.filter fun p ↦ 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2

@[simp]
lemma mem_mixed {C : Finset (ℕ × ℕ)} :
    (l,r) ∈ mixed C ↔ (l,r) ∈ C ∧ 0 < l ∧ 0 < r ∧ l.Coprime r := mem_filter

lemma cell_card (C : Finset (ℕ × ℕ)) (hp : ∀ p ∈ C, 0 < p.1+p.2) :
    #C ≤ #(wing (leftSize C)) + #(wing (rightSize C)) + #(mixed C) +
      if 2 ≤ leftSize C ∧ 2 ≤ rightSize C then 1 else 0 := by
  let a := leftSize C
  let b := rightSize C
  let L := (segment a).image (fun i ↦ (i,0))
  let R := (segment b).image (fun j ↦ (0,j))
  have sub : C ⊆ (L ∪ R) ∪ bad a b ∪ mixed C := by
    rintro ⟨i,j⟩ ht
    have hi : i ≤ a := le_sup (f:=Prod.fst) ht
    have hj : j ≤ b := le_sup (f:=Prod.snd) ht
    have hpos : 0 < i+j := hp _ ht
    simp only [mem_union]
    by_cases hi0 : i=0
    · subst i
      exact .inl (.inl (.inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨by omega,hj⟩,rfl⟩)))
    by_cases hj0 : j=0
    · subst j
      exact .inl (.inl (.inl (mem_image.mpr ⟨i,mem_Icc.mpr ⟨by omega,hi⟩,rfl⟩)))
    by_cases hc : i.Coprime j
    · exact .inr (mem_mixed.mpr ⟨ht,by omega,by omega,hc⟩)
    · exact .inl (.inr (mem_bad.mpr ⟨⟨by omega,hi⟩,⟨by omega,hj⟩,hc⟩))
  have bound : #C ≤ a + b + #(bad a b) + #(mixed C) := by
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (segment_card a).le)
      (card_image_le.trans (segment_card b).le))
  have := rectangle a b
  dsimp only [a,b] at bound this
  omega

end Star
end Erdos272
