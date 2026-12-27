import Solution.Blocks

open Finset
namespace Erdos272.Construction
variable {h d x y : ℕ} {S T : Row}

theorem triple_good (hd : 0 < d) (hh : 2*d ≤ h)
    (hx : x ∈ allFive h d) (hy : y ∈ allFive h d)
    (hxh : x ≠ h) (hyh : y ≠ h) (lt : x < y)
    (ok : ({h,x,y} : Row) ∉ deleted h d) : Good {h,x,y} := by
  simp only [allFive,mem_insert,mem_singleton] at hx hy
  have a : ¬(x=h-2*d ∧ y=h+d) := by
    rintro ⟨rfl,rfl⟩
    exact ok (by simp [deleted])
  have b : ¬(x=h-d ∧ y=h+2*d) := by
    rintro ⟨rfl,rfl⟩
    exact ok (by simp [deleted])
  rcases lt_trichotomy h x with h₁ | h₁ | h₁
  · exact good_three h₁ (by omega)
  · exact False.elim (hxh h₁.symm)
  · rcases lt_trichotomy y h with h₂|h₂|h₂
    · rw [insert_comm,show ({h,y} : Row) = {y,h} from Finset.pair_comm _ _]
      exact good_three lt (by omega)
    · exact False.elim (hyh h₂)
    · rw [insert_comm]
      exact good_three h₁ (by omega)

theorem meet_short (hd : 0 < d) (hh : 2*d ≤ h) (m : h ∈ S) (cs : #S ≤ 3)
    (ok : S ∉ deleted h d) (hT : T ∈ block h d) : Good (S ∩ T) := by
  obtain ⟨mh,_,sub⟩ := mem_block hT
  by_cases sm : #(S ∩ T) ≤ 2
  · exact good_small ⟨h,mem_inter.mpr ⟨m,mh⟩⟩ sm
  have eq := eq_of_subset_of_card_le (show S ∩ T ⊆ S from inter_subset_left) (by omega)
  have st : S ⊆ allFive h d := by
    exact (inter_eq_left.mp eq).trans sub
  rw [eq] at sm ⊢
  have ca : #(S.erase h) = 2 := by rw [card_erase_of_mem m]; omega
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp ca
  have xx : x ∈ S.erase h := he.symm ▸ (show x ∈ ({x,y} : Row) by simp)
  have yy : y ∈ S.erase h := he.symm ▸ (show y ∈ ({x,y} : Row) by simp)
  obtain ⟨xh,xs⟩ := mem_erase.mp xx
  obtain ⟨yh,ys⟩ := mem_erase.mp yy
  have se : S = {h,x,y} := by rw [← he,insert_erase m]
  rw [se] at ok ⊢
  rcases hxy.lt_or_gt with u|u
  · exact triple_good hd hh (st xs) (st ys) xh yh u ok
  · rw [Finset.pair_comm x y] at ok ⊢
    exact triple_good hd hh (st ys) (st xs) yh xh u ok
end Erdos272.Construction
