import Solution.StepTrace
import Mathlib.Data.Nat.ModEq

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {H : Family} {h x y c e : ℕ} {S : Row} {D : Finset Pair}

lemma last_fault (hc : Cut H D h c) (hs : S ∈ H) (hd : (x,y) ∈ D)
    (he : (x,y) ∈ edges S) (hw : ¬ witnessed h S x y) :
    ∃ w, x < w ∧ y-w ∣ y-x ∧ (w,y) ∈ faults S h D := by
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  obtain ⟨⟨z,hz,hxz,hzy⟩,hg⟩ := hc.inside _ hd _ hs he
  obtain ⟨w,hw',hxw,hwy,hdiv,hgap⟩ := penultimate hg hx hy hz hxz hzy
  have hx1 : h < x := (hc.position _ hd).1
  have hp := mem_edges.mpr ⟨hw',hy,hwy⟩
  have hn : (w,y) ∉ D := by
    intro ht
    obtain ⟨t,ht',hwt,hty⟩ := (hc.inside _ ht _ hs hp).1
    exact hgap t ht' hwt hty
  refine ⟨w,hxw,hdiv,mem_filter.mpr ⟨hp,⟨(hx1.trans hxw).ne',(hx1.trans hxy).ne',hn⟩,?_⟩⟩
  rintro ⟨A,ha,hA,hh,hwA,hyA⟩
  exact hw ⟨A,ha,hA,hh,close_step hA hh hwA hyA hx1.le hxy hwy hdiv,hyA⟩

lemma exposed (hc : protectedCut H D h) (hs : S ∈ H)
    (he : (x,y) ∈ edges S) (hx : x ≠ h) (hy : y ≠ h) (hw : ¬ witnessed h S x y)
    (hb : ¬ blocked h e (x,y)) : ∃ p ∈ faults S h D, ¬ blocked h e p := by
  by_cases hd : (x,y) ∈ D
  · rcases hc with rfl|⟨c,hc⟩
    · exact (notMem_empty _ hd).elim
    obtain ⟨w,hxw,hdiv,hp⟩ := last_fault hc hs hd he hw
    refine ⟨_,hp,?_⟩
    rintro ⟨hw',hy'⟩
    have hwy := (mem_edges.mp (mem_filter.mp hp).1).2.2
    have he' : e ∣ y-w := (Nat.modEq_iff_dvd' hwy.le).mp (hw'.trans hy'.symm)
    exact hb ⟨((Nat.modEq_iff_dvd' (hxw.trans hwy).le).mpr (he'.trans hdiv)).trans hy',hy'⟩
  exact ⟨_,mem_filter.mpr ⟨he,⟨hx,hy,hd⟩,hw⟩,hb⟩

lemma no_reserved (hc : protectedCut H D h) (hs : S ∈ H) (hh : 0 < h)
    (hn : #(faults S h D) ≤ 1) (he : (x,y) ∈ edges S) (hw : ¬ witnessed h S x y) :
    (x,y) ∉ D := by
  intro hd
  rcases hc with rfl|⟨c,hc⟩
  · exact notMem_empty _ hd
  obtain ⟨w,hxw,_,hp⟩ := last_fault hc hs hd he hw
  obtain ⟨a,_,_,ha⟩ := first_fault hc hs hh hd he hw
  exact hxw.ne (congrArg Prod.fst (card_le_one.mp hn _ ha _ hp))

lemma arc_exclusive (hc : protectedCut H D h) (hs : S ∈ H) (hh : 0 < h)
    (hn : #(faults S h D) ≤ 1) (hx : x ∈ S) (hy : y ∈ S)
    (hx0 : x ≠ h) (hy0 : y ≠ h) (hxy : x ≠ y) (hw : ¬ witnessed h S x y) :
    arc x y ∈ faults S h D := by
  refine arc_fault hx hy hxy hx0 hy0 ?_ hw
  rcases lt_or_gt_of_ne hxy with hl|hl
  · rw [arc_eq hl.le]
    exact no_reserved hc hs hh hn (mem_edges.mpr ⟨hx,hy,hl⟩) hw
  · rw [arc_comm,arc_eq hl.le]
    exact no_reserved hc hs hh hn (mem_edges.mpr ⟨hy,hx,hl⟩) (fun ht ↦ hw (witness_swap ht))

end Erdos272.Scale
