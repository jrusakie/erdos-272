import Solution.LeafSeal
import Solution.CrossReplace

namespace Erdos272
open Finset
open scoped Classical
variable {F : Family} {h n x y : ℕ} {S T : Row}

lemma Cross.Dual.to_right (c : Cross.Dual n h x y F) (hx : h < x) : False := by
  by_cases hn : n ≤ 10
  · have hh := exact_ten c.npos hn
    exact c.strict.not_ge ((max_le_iff _ _).mp hh.le F c.legal)
  obtain ⟨m,s,Z,u,hu⟩ := c.scalar hx
  exact Cross.Solver.closed hu (by rw [c.splitN.1];omega)

lemma Reflection.leaf (hh : h ∈ Icc 1 n) (hx : x ∈ leaves n h F) :
    mirror n x ∈ leaves n (mirror n h) (flipFamily n F) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨hne,hx⟩ := mem_erase.mp ha
  have he : mirror n x ≠ mirror n h := fun he ↦ hne (inj n hx hh he)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨he,mirror_mem hx⟩,
    mem_image.mpr ⟨_,hb,by simp [flipRow]⟩⟩

theorem Cross.Dual.impossible (c : Cross.Dual n h x y F) : False := by
  have hh := mem_Icc.mp c.board
  have he := c.ends
  have ho := c.order
  have hx := (mem_erase.mp (mem_filter.mp c.left).1).1
  have hy := (mem_erase.mp (mem_filter.mp c.right).1).1
  by_cases ha : h < x
  · exact c.to_right ha
  by_cases hb : h < y
  · exact c.strict.not_ge (crossing_pairs_upper c.board c.legal c.left c.right (by omega) hb)
  have cq : Cross.Dual n (mirror n h) (mirror n y) (mirror n x) (flipFamily n F) :=
    ⟨Reflection.mirror_mem c.board,Reflection.legal c.legal,
      by rw [Reflection.card c.legal.1]; exact c.strict,
      Reflection.leaf c.board c.right,Reflection.leaf c.board c.left,by unfold mirror;omega⟩
  exact cq.to_right (by unfold mirror;omega)

theorem two_pairs_upper (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hx : x ∈ leaves n h F) (hy : y ∈ leaves n h F) (hne : x ≠ y) :
    #F ≤ erdos_272.answer n := by
  by_contra! hst
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact (Cross.Dual.impossible (F:=F) (x:=x) (y:=y) (n:=n) (h:=h)
      ⟨hh,hf,hst,hx,hy,hlt⟩)
  exact Cross.Dual.impossible (n:=n) (h:=h) (x:=y) (y:=x) (F:=F) ⟨hh,hf,hst,hy,hx,hlt⟩

end Erdos272
