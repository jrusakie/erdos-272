import Solution.LeafGain
import Solution.BillSpot
namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star
open scoped Classical
variable {F H : Family} {h n x y g m k s d w t z : ℕ} {S T : Row}

def gate (D m d : ℕ) := D < m ∨ ¬m ∣ d

def hold (L R D m : ℕ) :=
  if D < m then 0 else (L/m+R/m).choose 2 - (R/m-D/m)^2/4

structure FirstOff (F : Family) (h x D m : ℕ) : Prop where
  low : 2 ≤ m
  branch : m = D+1 ∨ m ∈ steps F h D ∧ x%m ≠ h%m
  below : ∀ d ∈ steps F h D, d < m → x%d=h%d

namespace Dual
variable (c : Dual n h x y F)
include c

lemma far : 2 ≤ y-x := by
  obtain ⟨d,hd,_,e,he,hne⟩ := c.two_genuine
  have := mem_Icc.mp (mem_filter.mp hd).1
  have := mem_Icc.mp (mem_filter.mp he).1
  omega

lemma leading : ∃ m, FirstOff F h x (y-x) m := by
  let V := (steps F h (y-x)).filter (fun d ↦ x%d ≠ h%d)
  rcases V.eq_empty_or_nonempty with h0|hne
  · refine ⟨y-x+1,by have := c.far;omega,Or.inl rfl,?_⟩
    intro d hd _
    by_contra he
    have hh : d ∈ V := mem_filter.mpr ⟨hd,he⟩
    rw [h0] at hh
    exact notMem_empty _ hh
  let m := V.min' hne
  have hm : m ∈ V := min'_mem V hne
  obtain ⟨hd,he⟩ := mem_filter.mp hm
  have hl := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hh : m ≠ 1 := fun h1 ↦ he (by rw [h1];omega)
  refine ⟨m,by omega,Or.inr ⟨hd,he⟩,?_⟩
  intro d hd hu
  by_contra he
  exact hu.not_ge (min'_le V d (mem_filter.mpr ⟨hd,he⟩))

lemma flagged (hx : h < x) (hd : d ∈ steps F h (y-x)) (he : x%d ≠ h%d) : Off F h d := by
  obtain ⟨_,S,hs⟩ := mem_filter.mp hd
  have ht := (mem_filter.mp (mem_filter.mp hs).1).1
  refine ⟨S,mem_filter.mpr ⟨omit_sub _ _ ht,c.no_triangle hx ht,?_⟩,x,(c.touch hs).1,he⟩
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  refine ⟨a,?_⟩
  intro z
  conv_lhs => rw [ha]
  simp only [Check.runs,mem_image,mem_range]

lemma gate_test (hm : FirstOff F h x (y-x) m) : Test (longRows F h) h (gate (y-x) m) := by
  refine ⟨?_,?_⟩
  · rintro d e hd (he|he)
    · exact .inl he
    exact .inr (fun hr ↦ he (hr.trans hd))
  intro S hs
  rcases hm.branch with he|⟨hd,he⟩
  · obtain ⟨T,ht⟩ := card_pos.mp ((by decide : 0 < 2).trans_le c.multi)
    obtain ⟨w,hw,hn,_⟩ := (test_of_omit c.meet ht).contact _ hs
    exact ⟨w,hw,hn,Or.inl (by omega)⟩
  obtain ⟨w,hw,hn,hp⟩ := (c.offstep hd he).contact _ hs
  exact ⟨w,hw,hn,Or.inr hp⟩

lemma gate_hold (hx : h < x) (hm : FirstOff F h x (y-x) m) :
    hold (h-1) (n-h) (y-x) m ≤ #(held n h F (gate (y-x) m) (gate (y-x) m)) := by
  unfold hold
  split
  · exact Nat.zero_le _
  next hle =>
    obtain ⟨hd,he⟩ := hm.branch.resolve_left (by omega)
    have hp : 0 < m := (by have := hm.low;omega)
    have h1 := column_blocked (c.flagged hx hd he) c.meet n
    have h2 := Nat.choose_le_choose 2 (size_column c.board hp)
    have h3 := c.exclude hx hp
    have h4 : barred n h m F ⊆ held n h F (gate (y-x) m) (gate (y-x) m) := by
      rintro ⟨i,j⟩ ht
      obtain ⟨hu,hi,hj⟩ := mem_filter.mp ht
      have hf := (mem_sdiff.mp hu).1
      refine mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hf,fun hg ↦ hg.1.resolve_left hle ?_⟩⟩
      exact Nat.dvd_gcd (residue_iff.mp hi) (residue_iff.mp hj)
    have := card_le_card h4
    omega

end Dual
end Erdos272.Cross
