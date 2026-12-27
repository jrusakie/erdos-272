import Solution.SixScore
import Solution.Excess

namespace Erdos272.Diagram
open Finset
variable {S : Row} {a b c d e f g : ℕ}

lemma seven_upper (hs : #S = 7)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hab : a < b) (h1 : a+c=2*b) (h2 : b+d=2*c) (hu : c+e=2*d)
    (hv : d+f=2*e) (hw : e+g=2*f) : defect S ≤ 1 := by
  have h3 : (9:ℚ) ≤ #(tri S) := by
    have hu : ({(a,d),(a,b),(a,c),(b,c),(b,d),(c,d),(c,e),(d,e),(e,f)} : Finset (ℕ × ℕ)) ⊆ tri S :=
      insert_subset (triplet ha hd hg (by omega) (by omega)) (
      insert_subset (triplet ha hb hc (by omega) (by omega)) (
      insert_subset (triplet ha hc he (by omega) (by omega)) (
      insert_subset (triplet hb hc hd (by omega) (by omega)) (
      insert_subset (triplet hb hd hf (by omega) (by omega)) (
      insert_subset (triplet hc hd he (by omega) (by omega)) (
      insert_subset (triplet hc he hg (by omega) (by omega)) (
      insert_subset (triplet hd he hf (by omega) (by omega)) (
      singleton_subset_iff.mpr (triplet he hf hg (by omega) (by omega))))))))))
    have ht : 9 ≤ #(tri S) := by
      simpa (disch := simp only [mem_insert,mem_singleton,Prod.mk.injEq];omega) only
        [card_insert_of_notMem,card_singleton] using card_le_card hu
    exact_mod_cast ht
  have h4 : (5:ℚ) ≤ #(quad S) := by
    have hu : ({(a,b),(a,c),(b,c),(c,d),(d,e)} : Finset (ℕ × ℕ)) ⊆ quad S :=
      insert_subset (quartet ha hb hc hd (by omega) (by omega) (by omega)) (
      insert_subset (quartet ha hc he hg (by omega) (by omega) (by omega)) (
      insert_subset (quartet hb hc hd he (by omega) (by omega) (by omega)) (
      insert_subset (quartet hc hd he hf (by omega) (by omega) (by omega)) (
      singleton_subset_iff.mpr (quartet hd he hf hg (by omega) (by omega) (by omega))))))
    have ht : 5 ≤ #(quad S) := by
      simpa (disch := simp only [mem_insert,mem_singleton,Prod.mk.injEq];omega) only
        [card_insert_of_notMem,card_singleton] using card_le_card hu
    exact_mod_cast ht
  rw [defect,edge_exact,hs,show (7:ℕ).choose 2 = 21 by decide]
  push_cast
  linarith

lemma seven_exact (hs : #S = 7) (hg : Good S) : defect S = 1 := by
  apply le_antisymm _ (six_lower (by omega))
  obtain ⟨a,d,hd,ha⟩ := extract_run hg (by omega)
  exact seven_upper hs (ha 0 (by omega)) (ha 1 (by omega)) (ha 2 (by omega))
    (ha 3 (by omega)) (ha 4 (by omega)) (ha 5 (by omega)) (ha 6 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

noncomputable def corrected (S : Row) : ℚ := score S + #(sept S)

lemma corrected_zero (hg : Good S) (hs : #S ≤ 7) : corrected S = 0 := by
  by_cases h : #S = 7
  · have he : sept S = {S} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_sept.mpr ⟨Subset.rfl,h,hg⟩,?_⟩
      intro P hp
      obtain ⟨hp,hp7,_⟩ := mem_sept.mp hp
      exact eq_of_subset_of_card_le hp (by omega)
    have h2 := excess (show #S ≤ 8 by omega)
    rw [he,card_singleton] at h2
    have h3 := lt_of_not_ge (fun hh ↦ (show ¬ #S ≤ 6 by omega) (good_short hg hh))
    rw [corrected,score,seven_exact h hg,he,card_singleton,
      show #(windows S)=2 by omega]
    norm_num
  have he : sept S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro P hp
    obtain ⟨hp,hp7,_⟩ := mem_sept.mp hp
    have := card_le_card hp
    omega
  have h1 := excess (show #S ≤ 8 by omega)
  rw [he,card_empty] at h1
  rw [corrected,score_zero hg h1,he,card_empty,Nat.cast_zero,add_zero]

lemma corr_nonneg (hn : S.Nonempty) (hs : #S ≤ 8) : 0 ≤ corrected S := by
  by_cases hc : #(windows S) ≤ 1
  · exact add_nonneg (nonneg hn hc) (Nat.cast_nonneg _)
  have he : (#(windows S) : ℚ) ≤ #(sept S) + 1 := by exact_mod_cast excess hs
  obtain ⟨P,hP⟩ := card_pos.mp (by omega : 0 < #(windows S))
  obtain ⟨hp,hp6,_⟩ := mem_windows.mp hP
  have h6 := six_lower (show 6 ≤ #S by have := card_le_card hp;omega)
  unfold corrected score
  linarith

lemma size_corrected (hn : S.Nonempty) (hs : #S ≤ 8) (hz : corrected S = 0) : #S ≤ 7 := by
  by_contra! h
  have hw := defect_width hn
  have hh : #S + #(tri S) + #(quad S) + 1 ≤ #(edges S) := by omega
  have hl : (#S : ℚ) + #(tri S) + #(quad S) + 1 ≤ #(edges S) := by exact_mod_cast hh
  have he : (#(windows S) : ℚ) ≤ #(sept S) + 1 := by exact_mod_cast excess hs
  unfold corrected score defect at hz
  linarith

end Erdos272.Diagram
