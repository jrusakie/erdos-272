import Solution.Base

open Finset
namespace Erdos272.Construction

def lo (h d : ℕ) : Row := {h-2*d,h-d,h,h+d}
def hi (h d : ℕ) : Row := {h-d,h,h+d,h+2*d}
def allFive (h d : ℕ) : Row := {h-2*d,h-d,h,h+d,h+2*d}
def block (h d : ℕ) : Family := {lo h d,hi h d,allFive h d}
def deleted (h d : ℕ) : Family := {{h,h-2*d,h+d},{h,h-d,h+2*d}}

variable {n h d e : ℕ} {S T : Row}

theorem mem_block (H : S ∈ block h d) :
    h ∈ S ∧ h+d ∈ S ∧ S ⊆ allFive h d := by
  simp only [block,mem_insert,mem_singleton] at H
  rcases H with rfl|rfl|rfl <;> simp [lo,hi,allFive,subset_iff]

theorem block_card (hd : 0 < d) (hh : 2*d ≤ h) :
    #(block h d) = 3 := by
  have a : h-2*d ∉ hi h d := by simp [hi]; omega
  have b : h+2*d ∉ lo h d := by simp [lo]; omega
  have c : lo h d ≠ hi h d := fun he ↦ a (he ▸ (show h-2*d ∈ lo h d by simp [lo]))
  have f : lo h d ≠ allFive h d := fun he ↦ b (he.symm ▸ (show h+2*d ∈ allFive h d by simp [allFive]))
  have g : hi h d ≠ allFive h d := fun he ↦ a (he.symm ▸ (show h-2*d ∈ allFive h d by simp [allFive]))
  simp [block,c,f,g]

theorem large (hd : 0 < d) (hh : 2*d ≤ h) (H : S ∈ block h d) :
    4 ≤ #S := by
  simp only [block,mem_insert,mem_singleton] at H
  rcases H with rfl|rfl|rfl <;>
    simp (disch := simp only [mem_insert,mem_singleton]; omega) only
      [lo,hi,allFive,card_insert_of_notMem,card_singleton] <;> decide

theorem pitch_unique (hS : S ∈ block h d) (hT : S ∈ block h e) : d=e := by
  obtain ⟨_,u,f⟩ := mem_block hS
  obtain ⟨_,v,g⟩ := mem_block hT
  have p := f v
  have q := g u
  simp only [allFive,mem_insert,mem_singleton] at p q
  omega

theorem block_bound (hh : 2*d < h) (hu : h+2*d ≤ n) (hS : S ∈ block h d) :
    S ⊆ Icc 1 n := by
  intro x hx
  have hm := (mem_block hS).2.2 hx
  simp only [allFive,mem_insert,mem_singleton] at hm
  rw [mem_Icc]
  omega

theorem meet_across (lt : d < e) (hh : 2*e ≤ h) (hS : S ∈ block h d) (hT : T ∈ block h e) :
    Good (S ∩ T) := by
  obtain ⟨m,_,u⟩ := mem_block hS
  obtain ⟨n',_,v⟩ := mem_block hT
  by_cases sm : #(S ∩ T) ≤ 2
  · exact good_small ⟨h,mem_inter.mpr ⟨m,n'⟩⟩ sm
  let A : Row := {h-e,h,h+e}
  have sub : S ∩ T ⊆ A := by
    intro x hx
    have a := u (mem_inter.mp hx).1
    have b := v (mem_inter.mp hx).2
    simp only [A,allFive,mem_insert,mem_singleton] at a b ⊢
    omega
  have ca : #A ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  rw [eq_of_subset_of_card_le sub (by omega)]
  exact good_three (by omega) (by omega)

theorem meet_same (hd : 0 < d) (hh : 2*d ≤ h)
    (hS : S ∈ block h d) (hT : T ∈ block h d) (hne : S ≠ T) :
    Good (S ∩ T) := by
  have l : lo h d ⊆ allFive h d := (mem_block (show lo h d ∈ block h d by simp [block])).2.2
  have r : hi h d ⊆ allFive h d := (mem_block (show hi h d ∈ block h d by simp [block])).2.2
  have m : lo h d ∩ hi h d = {h-d,h,h+d} := by
    ext x
    simp only [lo,hi,mem_inter,mem_insert,mem_singleton]
    omega
  have gg : Good {h-d,h,h+d} := good_three (by omega) (by omega)
  have gl : Good (lo h d) := good_four (by omega) (by omega) (by omega)
  have gr : Good (hi h d) := good_four (by omega) (by omega) (by omega)
  simp only [block,mem_insert,mem_singleton] at hS hT
  rcases hS with rfl|rfl|rfl <;> rcases hT with rfl|rfl|rfl
  · exact False.elim (hne rfl)
  · rwa [m]
  · rwa [inter_eq_left.mpr l]
  · rwa [inter_comm,m]
  · exact False.elim (hne rfl)
  · rwa [inter_eq_left.mpr r]
  · rwa [inter_eq_right.mpr l]
  · rwa [inter_eq_right.mpr r]
  · exact False.elim (hne rfl)

end Erdos272.Construction
