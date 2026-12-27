import Solution.FillCost

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F H G : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

lemma two_roots (G : Family) (h d : ℕ) :
    #(paid G h d) ≤ #(earnings G ∅ h d)+2 := by
  let L : Finset Pair := {(h-d,h),(h,h+d)}
  have hu : paid G h d ⊆ earnings G ∅ h d ∪ L := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨S,_,hedge⟩ := mem_biUnion.mp hp'
    have hlt := (mem_edges.mp hedge).2.2
    by_cases hx : x=h
    · subst x
      simp [pitch] at he
      unfold Nat.dist at he
      exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr (Prod.ext rfl
        (by change y=h+d;omega))))
    by_cases hy : y=h
    · subst y
      simp [pitch] at he
      unfold Nat.dist at he
      exact mem_union_right _ (mem_insert.mpr (.inl (Prod.ext (by change x=h-d;omega) rfl)))
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hx,hy,notMem_empty _⟩)
  have hc : #L ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

lemma no_cut_cost (hd : 0 < d) (hne : (cells n h G d).Nonempty) :
    6*#(cells n h G d) ≤ 5*#(earnings G ∅ h d) +
      350*(leftSize (cells n h G d) + rightSize (cells n h G d)+1)+10 := by
  let C := cells n h G d
  have he := Density.density (u:=0) (.inl rfl) hne
  have ha : #(outer (leftSize C)) ≤ #(wing (leftSize C)) :=
    card_le_card (filter_subset _ _)
  have hb : #(safe 0 (rightSize C)) ≤ #(wing (rightSize C)) :=
    card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  have hz : fill C 0 = C := by simp [fill,segment]
  change 6*#C ≤ 5*(#(outer (leftSize C))+#(safe 0 (rightSize C))+#(mixed (fill C 0))) + _ at he
  rw [hz] at he
  unfold C at *
  linarith only [he,ha,hb,charge n h G hd,two_roots G h d]

lemma diameters (G : Family) (hh : h ∈ Icc 1 n) (hd : 0 < d) :
    leftSize (cells n h G d) ≤ n/d ∧ rightSize (cells n h G d) ≤ n/d := by
  have hl := mem_Icc.mp hh
  constructor
  · apply Finset.sup_le
    rintro ⟨i,j⟩ hp
    have := ((mem_cells hd).mp hp).1
    change i ≤ n/d
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)
  · apply Finset.sup_le
    rintro ⟨i,j⟩ hp
    have := ((mem_cells hd).mp hp).2.1
    change j ≤ n/d
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)

lemma grid_cost (hh : h ∈ Icc 1 n) (hd : 0 < d) (hc : protectedCut H D h)
    (hg : G ⊆ H) (hs : ∀ S ∈ H, 3 ≤ #S) :
    6*#(cells n h G d) ≤ 5*#(earnings G D h d) + 700*(n/d+1) := by
  rcases (cells n h G d).eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨hl,hr⟩ := diameters G hh hd
  rcases hc with rfl|⟨c,hc⟩
  · linarith only [no_cut_cost hd hne,hl,hr,Nat.zero_le (n/d)]
  obtain ⟨u,hu,hu'⟩ := cut_at hc.right hd
  have hreach := reach_cell (n:=n) hc hg hd hu hs
  have hh' : ∀ p ∈ cells n h G d, u < p.2 := fun _ hp ↦ (hreach _ hp).1
  linarith only [cut_revenue n hc hg hd hu hu' hh',Density.density (u:=u) (.inr hh') hne,
    hl,hr,Nat.zero_le (n/d)]

end Erdos272.Scale
