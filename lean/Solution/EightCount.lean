import Solution.NineSites
import Solution.TracePatterns

namespace Erdos272.Diagram
open Finset Check Intervals
variable {S : Row} {a b c d e f g j : ℕ}

lemma prefix_loss (hn : (windows S).Nonempty) : #(sept S)+1 ≤ #(windows S) := by
  have hh : ({S} : Family) ⊆ S.powerset := singleton_subset_iff.mpr (mem_powerset.mpr Subset.rfl)
  have he (P : Row) (hp : P ∈ sept S) : P ∈ reserve {S} :=
    mem_biUnion.mpr ⟨_,mem_singleton_self _,hp⟩
  have hi : #((sept S).image prefix6) = #(sept S) := by
    apply card_image_iff.mpr
    intro P hp Q hq h
    exact codes_inj (he P hp) (he Q hq) (.inr (.inr (.inl h)))
  obtain ⟨Q,hq,hm⟩ := exists_max_image (windows S) first hn
  have hm' : (sept S).image prefix6 ⊂ windows S := by
    refine ⟨image_subset_iff.mpr (fun _ hp ↦ (code_bounds hh (he _ hp)).2.2.1),?_⟩
    intro h
    obtain ⟨P,hp,rfl⟩ := mem_image.mp (h hq)
    obtain ⟨_,_,_,hr,hl⟩ := code_bounds hh (he _ hp)
    exact hl.not_ge (hm _ hr)
  rw [← hi]
  exact card_lt_card hm'

lemma eight_upper (hs : #S = 8)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hg : g ∈ S) (hh : j ∈ S)
    (hab : a < b) (h1 : a+c=2*b) (h2 : b+d=2*c) (hu : c+e=2*d)
    (hv : d+f=2*e) (hw : e+g=2*f) (hz : f+j=2*g) : defect S ≤ 2 := by
  have h3 : (12:ℚ) ≤ #(tri S) := by
    have hu : ({(a,b),(b,c),(c,d),(d,e),(e,f),(f,g),(a,c),(b,d),(c,e),(d,f),(a,d),(b,e)} : Finset (ℕ × ℕ)) ⊆ tri S :=
      insert_subset (triplet ha hb hc (by omega) (by omega)) (
      insert_subset (triplet hb hc hd (by omega) (by omega)) (
      insert_subset (triplet hc hd he (by omega) (by omega)) (
      insert_subset (triplet hd he hf (by omega) (by omega)) (
      insert_subset (triplet he hf hg (by omega) (by omega)) (
      insert_subset (triplet hf hg hh (by omega) (by omega)) (
      insert_subset (triplet ha hc he (by omega) (by omega)) (
      insert_subset (triplet hb hd hf (by omega) (by omega)) (
      insert_subset (triplet hc he hg (by omega) (by omega)) (
      insert_subset (triplet hd hf hh (by omega) (by omega)) (
      insert_subset (triplet ha hd hg (by omega) (by omega)) (
      singleton_subset_iff.mpr (triplet hb he hh (by omega) (by omega)))))))))))))
    have ht : 12 ≤ #(tri S) := by
      simpa (disch := simp only [mem_insert,mem_singleton,Prod.mk.injEq];omega) only
        [card_insert_of_notMem,card_singleton] using card_le_card hu
    exact_mod_cast ht
  have h4 : (7:ℚ) ≤ #(quad S) := by
    have hu : ({(a,b),(b,c),(c,d),(d,e),(e,f),(a,c),(b,d)} : Finset (ℕ × ℕ)) ⊆ quad S :=
      insert_subset (quartet ha hb hc hd (by omega) (by omega) (by omega)) (
      insert_subset (quartet hb hc hd he (by omega) (by omega) (by omega)) (
      insert_subset (quartet hc hd he hf (by omega) (by omega) (by omega)) (
      insert_subset (quartet hd he hf hg (by omega) (by omega) (by omega)) (
      insert_subset (quartet he hf hg hh (by omega) (by omega) (by omega)) (
      insert_subset (quartet ha hc he hg (by omega) (by omega) (by omega)) (
      singleton_subset_iff.mpr (quartet hb hd hf hh (by omega) (by omega) (by omega))))))))
    have ht : 7 ≤ #(quad S) := by
      simpa (disch := simp only [mem_insert,mem_singleton,Prod.mk.injEq];omega) only
        [card_insert_of_notMem,card_singleton] using card_le_card hu
    exact_mod_cast ht
  rw [defect,edge_exact,hs,show (8:ℕ).choose 2 = 28 by decide]
  push_cast
  linarith

end Erdos272.Diagram
