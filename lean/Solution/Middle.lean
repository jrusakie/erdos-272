import Solution.Pivot

namespace Erdos272.Diagram
open Finset Construction

variable {U : Row} {f : Row → ℚ} {p d e : ℕ}

lemma middle_size (hd : 0 < d) (hh : d ≤ p) : #(middle p d) = 3 := by
  simp (disch := simp only [mem_insert,mem_singleton]; omega) only
    [middle,card_insert_of_notMem,card_singleton]

lemma middle_four (hd : 0 < d) (hh : d ≤ p) : FirstFour (middle p d) :=
  .inr (.inl ⟨p-d,p,p+d,by omega,by omega,rfl⟩)

lemma middle_eq (hd : 0 < d) (he : 0 < e) :
    middle p e = middle p d ↔ e = d := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  have ha : p+e ∈ middle p d := h ▸ (show p+e ∈ middle p e by simp [middle])
  simp only [middle,mem_insert,mem_singleton] at ha
  omega

lemma middle_eval (hd : 0 < d) (hh : d ≤ p) (he : d ≤ e) (hp : 2*e ≤ p)
    (hu : allFive p e ⊆ U) (hs : Selects U (middle p d) f) (ht : Exchange f) :
    f (allFive p e) ≠ 0 ↔ e = d := by
  have he' : 0 < e := by omega
  have he2 : 0 < 2*e := by omega
  have hz : ∀ S ⊆ allFive p e, FirstFour S → #S ≠ 3 → f S = 0 := by
    intro S hS h4 h3
    have hn : S ≠ middle p d := fun h ↦ h3 (h ▸ middle_size hd hh)
    rw [hs S (hS.trans hu) h4,ite_eq_right hn]
  have hL : f (lo p e) = 0 := hz _ (by simp [lo,allFive,subset_iff])
    (.inr (.inr ⟨p-2*e,p-e,p,p+e,by omega,by omega,by omega,rfl⟩))
    (by have := large he' hp (show lo p e ∈ block p e by simp [block]); omega)
  have hR : f (hi p e) = 0 := hz _ (by simp [hi,allFive,subset_iff])
    (.inr (.inr ⟨p-e,p,p+e,p+2*e,by omega,by omega,by omega,rfl⟩))
    (by have := large he' hp (show hi p e ∈ block p e by simp [block]); omega)
  have hW : f (west p e) = 0 := hz _ (by simp [west,allFive,subset_iff]) (.inl card_le_two)
    (by have hh' : #(west p e) ≤ 2 := card_le_two; omega)
  have hE : f (east p e) = 0 := hz _ (by simp [east,allFive,subset_iff]) (.inl card_le_two)
    (by have hh' : #(east p e) ≤ 2 := card_le_two; omega)
  have hO : f {p} = 0 := hz _ (by simp [allFive]) (.inl (by simp)) (by simp)
  have hsub : middle p e ⊆ U := Subset.trans (s₂:=allFive p e)
    (by simp [middle,allFive,subset_iff]) hu
  have hsub' : middle p (2*e) ⊆ U := Subset.trans (s₂:=allFive p e)
    (by simp [middle,allFive,subset_iff]) hu
  have hS : f (spread p e) = 0 := by
    change f (middle p (2*e)) = 0
    rw [hs _ hsub' (middle_four he2 hp),ite_eq_right (mt (middle_eq hd he2).mp (by omega))]
  rw [ht p e he' hp,hL,hR,hS,hW,hE,hO,hs _ hsub (middle_four he' (by omega))]
  simp only [middle_eq hd he']
  split_ifs <;> norm_num <;> omega

end Erdos272.Diagram
