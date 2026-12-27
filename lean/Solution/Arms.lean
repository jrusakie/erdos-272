import Solution.Selector

namespace Erdos272.Diagram
open Finset Construction
variable {U S : Row} {f : Row → ℚ} {h d x y : ℕ}

lemma ordered_eq {a b : ℕ} (hab : a < b) (hxy : x < y) :
    ({a,b} : Row) = {x,y} ↔ a=x ∧ b=y := by
  constructor
  · intro he
    have ha : a ∈ ({x,y} : Row) := he ▸ mem_insert_self _ _
    have hb : b ∈ ({x,y} : Row) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at ha hb
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

lemma smaller_zero (hxy : x < y) (hs : Selects U {x,y} f)
    (hu : S ⊆ U) (hf : FirstFour S) (hn : #S ≠ 2) : f S = 0 := by
  have he : S ≠ {x,y} := fun h ↦ hn (by simp [h,hxy.ne])
  rw [hs S hu hf,ite_eq_right he]

lemma arm_eval (hd : 0 < d) (hh : 2*d ≤ h) (hu : allFive h d ⊆ U)
    (hxy : x < y) (hs : Selects U {x,y} f) (he : Exchange f) :
    f (allFive h d) ≠ 0 ↔ (x = h-2*d ∧ y=h) ∨ (x=h ∧ y=h+2*d) := by
  have hL : f (lo h d) = 0 := by
    refine smaller_zero hxy hs (Subset.trans (s₂:=allFive h d) ?_ hu)
      (.inr (.inr ⟨h-2*d,h-d,h,h+d,by omega,by omega,by omega,rfl⟩)) ?_
    · simp [lo,allFive,subset_iff]
    · have hsize := large hd hh (show lo h d ∈ block h d by simp [block])
      omega
  have hR : f (hi h d) = 0 := by
    refine smaller_zero hxy hs (Subset.trans (s₂:=allFive h d) ?_ hu)
      (.inr (.inr ⟨h-d,h,h+d,h+2*d,by omega,by omega,by omega,rfl⟩)) ?_
    · simp [hi,allFive,subset_iff]
    · have hsize := large hd hh (show hi h d ∈ block h d by simp [block])
      omega
  have hM : f (middle h d) = 0 := by
    refine smaller_zero hxy hs (Subset.trans (s₂:=allFive h d) ?_ hu)
      (.inr (.inl ⟨h-d,h,h+d,by omega,by omega,rfl⟩)) ?_
    · simp [middle,allFive,subset_iff]
    · simp (disch := simp only [mem_insert,mem_singleton]; omega) only
        [middle,card_insert_of_notMem,card_singleton]
      omega
  have hS : f (spread h d) = 0 := by
    refine smaller_zero hxy hs (Subset.trans (s₂:=allFive h d) ?_ hu)
      (.inr (.inl ⟨h-2*d,h,h+2*d,by omega,by omega,rfl⟩)) ?_
    · simp [spread,allFive,subset_iff]
    · simp (disch := simp only [mem_insert,mem_singleton]; omega) only
        [spread,card_insert_of_notMem,card_singleton]
      omega
  have hO : f {h} = 0 := smaller_zero hxy hs
    (by simpa using hu (show h ∈ allFive h d by simp [allFive])) (.inl (by simp)) (by simp)
  have hw : west h d ⊆ U := Subset.trans (s₂:=allFive h d) (by simp [west,allFive,subset_iff]) hu
  have ha : east h d ⊆ U := Subset.trans (s₂:=allFive h d) (by simp [east,allFive,subset_iff]) hu
  rw [he h d hd hh,hL,hR,hM,hS,hO,hs _ hw (.inl card_le_two),hs _ ha (.inl card_le_two)]
  have hw' : west h d = {x,y} ↔ x=h-2*d ∧ y=h := by
    rw [west,ordered_eq (by omega) hxy]
    omega
  have ha' : east h d = {x,y} ↔ x=h ∧ y=h+2*d := by
    rw [east,ordered_eq (by omega) hxy]
    omega
  simp only [hw',ha']
  split_ifs <;> norm_num <;> omega

end Erdos272.Diagram
