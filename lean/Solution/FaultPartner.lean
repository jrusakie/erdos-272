import Solution.FaultAxis
import Solution.DoublePath

namespace Erdos272.Faults.Few
open Finset Intervals Erdos272.Star Scale Balance
open scoped Classical
variable {H : Family} {n h x y z d : ℕ} {S : Row} {D : Finset Pair}
variable (a : Few H S h x d D)
include a

lemma partner (hy : y ∈ loose S h d) :
    ∃ z ∈ S, z ≠ h ∧ y ≠ z ∧ witnessed h S y z := by
  obtain ⟨hy0,_,_⟩ := a.off hy
  have hym := (mem_sdiff.mp hy).1
  by_contra! hbad
  have hu : #((S.erase h).erase y) ≤ 2 := by
    refine degree_two (x := y) a.cut a.mem a.positive a.two ?_
    intro z hz
    obtain ⟨hzy,hz⟩ := mem_erase.mp hz
    obtain ⟨hzh,hz⟩ := mem_erase.mp hz
    exact arc_fault hym hz hzy.symm hy0 hzh (notMem_empty _) (hbad z hz hzh hzy.symm)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hy0,hym⟩),card_erase_of_mem a.root] at hu
  have := a.size
  omega

lemma double_ratio (hy : y ∈ loose S h d) (hu : #(loose S h d) ≤ 1) :
    d ∣ 2*Nat.dist h y := by
  by_cases hd : d ∣ Nat.dist h y
  · exact dvd_mul_of_dvd_right hd _
  have hon : ∀ z ∈ S, y ≠ z → d ∣ Nat.dist h z := by
    intro z hz hne
    by_cases hz' : z ∈ axis S h d
    · exact path_divides (mem_filter.mp hz').2
    exact (hne (card_le_one.mp hu _ hy _ (mem_sdiff.mpr ⟨hz,hz'⟩))).elim
  obtain ⟨z,hz,hzh,hyz,A,ha,hA,hh,hyA,hzA⟩ := a.partner hy
  obtain ⟨q,hq⟩ := good_paths hA ha hh
  obtain ⟨hq0,v,hv,heq⟩ := path_step (hq _ hyA) (a.off hy).1
  have hdq : ¬d ∣ q := fun h ↦ hd (h.trans (path_divides (hq _ hyA)))
  have hey : y=v := by
    by_contra hne
    exact hdq (heq ▸ hon v hv hne)
  subst v
  have hvz := hon z hz hyz
  have hz0 := Nat.dist_pos_of_ne hzh.symm
  have h2 : q*2 ≤ Nat.dist h z := by
    obtain ⟨k,hk⟩ := path_divides (hq _ hzA)
    rw [hk] at hz0 hvz ⊢
    apply Nat.mul_le_mul_left
    by_contra! h
    interval_cases k
    · simp at hz0
    · exact hdq (by simpa using hvz)
  obtain ⟨t,ht,het,_⟩ := on_path hq0 (hq _ hzA) h2
  have hyt : y ≠ t := by intro e;rw [← e] at het;omega
  rw [heq,mul_comm,← het]
  exact hon _ ht hyt

lemma find_fault (hb : S ⊆ Icc 1 n) (hg : ¬ Good S) :
    ∃ y ∈ S, y ≠ h ∧ d ∣ 2*Nat.dist h y ∧ arc x y ∈ faults S h ∅ := by
  by_cases hal : ∀ u ∈ loose S h d, ¬d ∣ Nat.dist h u
  · obtain ⟨y,hy,hy0,_,hp⟩ := obstruction hb a.root a.chosen a.different hg
    rw [← a.dist] at hp
    have hu : y ∈ loose S h d := mem_sdiff.mpr ⟨hy,fun h ↦ hp (mem_filter.mp h).2⟩
    exact ⟨_,hy,hy0,a.double_ratio hu (a.unique_off hal),a.star_fault hu⟩
  push Not at hal
  obtain ⟨y,hy,hd⟩ := hal
  exact ⟨_,(mem_sdiff.mp hy).1,(a.off hy).1,dvd_mul_of_dvd_right hd _,a.star_fault hy⟩

end Erdos272.Faults.Few

