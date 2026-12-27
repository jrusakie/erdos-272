import Solution.UnitDefect

namespace Erdos272.Diagram
open Finset
variable {S T U : Row} {a b c d e f : ℕ}

lemma six_lower (hs : 6 ≤ #S) : 1 ≤ defect S := by
  have hn := card_pos.mp (by omega : 0 < #S)
  have he : ¬ Tight S := by
    intro ht
    rcases tight_shape hn ht with h|h
    · have := four_size h;omega
    · have := five_size h;omega
  unfold Tight at he
  have h := diagram_bound hn
  have h' : (#S : ℚ) + #(tri S) + #(quad S) ≤ #(edges S) := by
    exact_mod_cast (show #S + #(tri S) + #(quad S) ≤ #(edges S) by omega)
  unfold defect
  linarith

lemma six_upper (hs : #S = 6)
    (i : a ∈ S) (j : b ∈ S) (k : c ∈ S) (l : d ∈ S) (m : e ∈ S) (o : f ∈ S)
    (h : a < b) (u : a+c=2*b) (v : b+d=2*c) (w : c+e=2*d) (z : d+f=2*e) :
    defect S ≤ 1 := by
  have hu : ({(a,b),(b,c),(c,d),(d,e),(a,c),(b,d)} : Finset (ℕ × ℕ)) ⊆ tri S :=
    insert_subset (triplet i j k h u) (insert_subset (triplet j k l (by omega) v)
      (insert_subset (triplet k l m (by omega) w) (insert_subset (triplet l m o (by omega) z)
      (insert_subset (triplet i k m (by omega) (by omega)) (singleton_subset_iff.mpr
      (triplet j l o (by omega) (by omega)))))))
  have hv : ({(a,b),(b,c),(c,d)} : Finset (ℕ × ℕ)) ⊆ quad S :=
    insert_subset (quartet i j k l h u v) (insert_subset (quartet j k l m (by omega) v w)
      (singleton_subset_iff.mpr (quartet k l m o (by omega) w z)))
  have ht : 6 ≤ #(tri S) := by
    simpa (disch := simp only [mem_insert,mem_singleton,Prod.mk.injEq];omega) only
      [card_insert_of_notMem,card_singleton] using card_le_card hu
  have hq : 3 ≤ #(quad S) := by
    simpa (disch := simp only [mem_insert,mem_singleton,Prod.mk.injEq];omega) only
      [card_insert_of_notMem,card_singleton] using card_le_card hv
  rw [defect,edge_exact,hs,show (6:ℕ).choose 2 = 15 by decide]
  have h1 : (6:ℚ) ≤ #(tri S) := by exact_mod_cast ht
  have h2 : (3:ℚ) ≤ #(quad S) := by exact_mod_cast hq
  push_cast
  linarith

lemma six_exact (hs : #S = 6) (hg : Good S) : defect S = 1 := by
  apply le_antisymm _ (six_lower hs.ge)
  obtain ⟨a,d,hd,ha⟩ := extract_run hg (by omega)
  exact six_upper hs (ha 0 (by omega)) (ha 1 (by omega)) (ha 2 (by omega))
    (ha 3 (by omega)) (ha 4 (by omega)) (ha 5 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega)

noncomputable def score (S : Row) : ℚ := defect S - #(windows S)

lemma nonneg (hs : S.Nonempty) (hc : #(windows S) ≤ 1) :
    0 ≤ score S := by
  apply sub_nonneg.mpr
  rcases (windows S).eq_empty_or_nonempty with h|h
  · simpa [h] using defect_nonneg hs
  obtain ⟨P,hP⟩ := h
  obtain ⟨hp,he,_⟩ := mem_windows.mp hP
  exact le_trans (by exact_mod_cast hc) (six_lower (he ▸ card_le_card hp))

lemma score_zero (hg : Good S) (hc : #(windows S) ≤ 1) : score S = 0 := by
  have h := good_short hg hc
  rw [score,sub_eq_zero]
  rcases eq_or_lt_of_le h with hs|hs
  · have hl := card_pos.mpr (show (windows S).Nonempty from
      ⟨S,mem_windows.mpr ⟨Subset.rfl,hs,hg⟩⟩)
    rw [six_exact hs hg,show #(windows S) = 1 by omega,Nat.cast_one]
  · have he : windows S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro P hp
      obtain ⟨hp,he,_⟩ := mem_windows.mp hp
      have := card_le_card hp
      omega
    rw [he,card_empty,Nat.cast_zero,defect_zero.mpr (short_tight hg (by omega))]

lemma score_bound (hn : S.Nonempty) (hc : #(windows S) ≤ 1) (hs : score S = 0) :
    #S ≤ 6 := by
  rw [score,sub_eq_zero] at hs
  by_contra! h
  have hu : (#(windows S) : ℚ) ≤ 1 := by exact_mod_cast hc
  linarith [defect_gap hn h hc]

end Erdos272.Diagram
