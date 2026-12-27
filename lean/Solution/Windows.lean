import Solution.Allowance
import Solution.Charge

namespace Erdos272.Star
open Finset

def fill (C : Finset Pair) (u : ℕ) := C ∪ (segment (leftSize C) ×ˢ segment u)

/-- Completing the bottom u positive rows of a diagram adds exactly a*u
    cells. A window of length at least three cannot occupy (0,1). -/
lemma filled_count {C : Finset Pair} {u : ℕ}
    (hc : ∀ p ∈ C, u < p.2 ∧ 2 ≤ p.1 + p.2) (hne : C.Nonempty) :
    #C ≤ #(outer (leftSize C)) + #(safe u (rightSize C)) + #(mixed (fill C u)) := by
  let a := leftSize C
  let b := rightSize C
  let v := b-u
  have hb : u < b := by
    obtain ⟨p,hp⟩ := hne
    exact (hc _ hp).1.trans_le (le_sup (f:=Prod.snd) hp)
  have he : u+v = b := by unfold v; omega
  have hdis : Disjoint C (segment a ×ˢ segment u) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact (hc p hp).1.not_ge (mem_Icc.mp (mem_product.mp hq).2).2
  have hcard : #(fill C u) = #C + a*u := by
    unfold fill
    rw [card_union_of_disjoint hdis,card_product,segment_card,segment_card]
  let axis := (Icc (max (u+1) 2) b).image fun j ↦ (0,j)
  have hax : #axis + (if u=0 then 1 else 0) ≤ v := by
    have hu : #axis ≤ #(Icc (max (u+1) 2) b) := card_image_le
    rw [Nat.card_Icc] at hu
    split <;> omega
  have sub : fill C u ⊆ axis ∪ bad a b ∪ mixed (fill C u) := by
    rintro ⟨i,j⟩ hp
    have hs : (i=0 ∧ max (u+1) 2 ≤ j ∧ j ≤ b) ∨ (1 ≤ i ∧ i ≤ a ∧ 1 ≤ j ∧ j ≤ b) := by
      rcases mem_union.mp hp with hc'|hd
      · have hi : i ≤ a := le_sup (f:=Prod.fst) hc'
        have hj : j ≤ b := le_sup (f:=Prod.snd) hc'
        have hh : u < j ∧ 2 ≤ i+j := hc _ hc'
        omega
      · simp only [mem_product,segment,mem_Icc] at hd
        right
        exact ⟨hd.1.1,hd.1.2,hd.2.1,hd.2.2.trans hb.le⟩
    simp only [mem_union]
    rcases hs with ⟨rfl,h1,h2⟩|⟨hi,h1,hj,h2⟩
    · exact .inl (.inl (mem_image.mpr ⟨j,mem_Icc.mpr ⟨h1,h2⟩,rfl⟩))
    · by_cases hg : i.Coprime j
      · exact .inr (mem_mixed.mpr ⟨hp,hi,hj,hg⟩)
      · exact .inl (.inr (mem_bad.mpr ⟨⟨hi,h1⟩,⟨hj,h2⟩,hg⟩))
  have hbound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hx := allowance a u v (by unfold v; omega)
  rw [he] at hx
  change #C ≤ #(outer a) + #(safe u b) + _
  omega

/-- At the cut h+d*u < c ≤ h+d*(u+1) every window reaches beyond
    the cut. The left extreme therefore covers the new mixed pairs. -/
lemma filled_shadow {n h d u : ℕ} {G : Family}
    (hc : ∀ p ∈ cells n h G d, u < p.2) {i j : ℕ}
    (hp : (i,j) ∈ mixed (fill (cells n h G d) u)) :
    ∃ l r, (l,r) ∈ cells n h G d ∧ i ≤ l ∧ j ≤ r := by
  obtain ⟨hf,hi,_,_⟩ := mem_mixed.mp hp
  rcases mem_union.mp hf with he|he
  · exact ⟨_,_,he,le_rfl,le_rfl⟩
  · have hs : i ≤ leftSize (cells n h G d) := (mem_Icc.mp (mem_product.mp he).1).2
    have ht : j ≤ u := (mem_Icc.mp (mem_product.mp he).2).2
    have hh : i-1 < leftSize (cells n h G d) := by omega
    obtain ⟨⟨l,r⟩,hm,hj⟩ := Finset.lt_sup_iff.mp hh
    change i-1 < l at hj
    exact ⟨l,r,hm,by omega,ht.trans (hc (l,r) hm).le⟩

end Erdos272.Star
