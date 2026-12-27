import Solution.LeafScaleFees
import Solution.Fault
import Solution.GridCost
import Solution.SixDensity

namespace Erdos272.Flow
open Density Scale Balance Intervals
open Finset Erdos272.Star
variable {a b d i j u : ℕ} {C : Finset Pair}

lemma outer_bound (a : ℕ) : 3*a^2 ≤ 10*#(outer a) + 5 := by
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
  linarith only [he,sharp a a]

lemma filled_mixed (ha : leftSize C=a) (hb : rightSize C=b)
    (hu : u ≤ b) (hh : Clear C u) :
    5*#C + 5*a*u ≤ 5*#(mixed (fill C u)) + 2*a*b + 5*(a+b)+10 := by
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
  linarith only [h1,h2,h3,h4,h5,sharp a b]

theorem density (hh : Clear C u) (hne : C.Nonempty) :
    6*#C ≤ 5*(#(outer (leftSize C)) + #(safe u (rightSize C)) + #(mixed (fill C u))) +
      6*(leftSize C + rightSize C)+16 := by
  let a := leftSize C
  let b := rightSize C
  obtain ⟨hu,hs⟩ := safe_bound hh hne (rfl : rightSize C=b)
  have he := Density.balance a u (b-u)
  rw [Nat.add_sub_of_le hu] at he
  have h1 := filled_mixed (rfl : leftSize C=a) (rfl : rightSize C=b) hu hh
  have h2 := area (rfl : leftSize C=a) (rfl : rightSize C=b) hu hh
  have h3 := congrArg (a*·) (Nat.add_sub_of_le hu)
  change 6*#C ≤ 5*(#(outer a)+#(safe u b)+#(mixed (fill C u))) + 6*(a+b)+16
  linarith only [hs,h1,h2,h3,he,outer_bound a,outer_bound b]

variable {F H G : Family} {n h c : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}
open scoped Classical
lemma no_cut_cost (hd : 0 < d) (hne : (cells n h G d).Nonempty) :
    6*#(cells n h G d) ≤ 5*#(earnings G ∅ h d) +
      6*(leftSize (cells n h G d) + rightSize (cells n h G d))+26 := by
  let C := cells n h G d
  have he := Flow.density (u:=0) (.inl rfl) hne
  have ha : #(outer (leftSize C)) ≤ #(wing (leftSize C)) :=
    card_le_card (filter_subset _ _)
  have hb : #(safe 0 (rightSize C)) ≤ #(wing (rightSize C)) :=
    card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  have hz : fill C 0 = C := by simp [fill,segment]
  change 6*#C ≤ 5*(#(outer (leftSize C))+#(safe 0 (rightSize C))+#(mixed (fill C 0))) + _ + _ at he
  rw [hz] at he
  unfold C at *
  linarith only [he,ha,hb,charge n h G hd,two_roots G h d]

lemma grid_cost (hh : h ∈ Icc 1 n) (hd : 0 < d) (hc : Scale.protectedCut H D h)
    (hg : G ⊆ H) (hs : ∀ S ∈ H, 3 ≤ #S) :
    6*#(cells n h G d) ≤ 5*#(earnings G D h d) + 6*((h-1)/d+(n-h)/d)+26 := by
  rcases (cells n h G d).eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨hl,hr⟩ := cells_bound (H:=G) hh hd
  rcases hc with rfl|⟨c,hc⟩
  · linarith only [no_cut_cost hd hne,hl,hr,Nat.zero_le (n/d)]
  obtain ⟨u,hu,hu'⟩ := cut_at hc.right hd
  have hreach := reach_cell (n:=n) hc hg hd hu hs
  have hh' : ∀ p ∈ cells n h G d, u < p.2 := fun _ hp ↦ (hreach _ hp).1
  linarith only [cut_revenue n hc hg hd hu hu' hh',Flow.density (u:=u) (.inr hh') hne,
    hl,hr,Nat.zero_le (n/d)]

end Erdos272.Flow

