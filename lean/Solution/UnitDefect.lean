import Solution.SixWindows

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p x y : ℕ}

lemma third_distance (hp : p ∈ S) (hx : x ∈ right S p)
    (hx' : 2*x-p ∈ S) (hm : ∀ a ∈ right S p, x ≤ a) (hu : #(unfilled S p) ≤ 1)
    (hl : #(left S p) = 3) (hr : #(right S p) = 3)
    (ht : (tri S).image (triCode p) = triBox S p) :
    ∃ y ∈ right S p, y+2*p=3*x := by
  have hpx := (mem_filter.mp hx).2
  have hsub : ¬ right S p ⊆ ({x,2*x-p} : Row) := fun h ↦
    (by have := (card_le_card h).trans card_le_two;omega)
  obtain ⟨y,hy,hny⟩ := not_subset.mp hsub
  simp only [mem_insert,mem_singleton,not_or] at hny
  have he : x < y := lt_of_le_of_ne (hm _ hy) (Ne.symm hny.1)
  obtain ⟨z,hz,hzy⟩ := before_pair ht hx hy he
  have hzp : z < p := by
    by_contra! h
    have := hm _ (mem_filter.mpr ⟨hz,show p < z by omega⟩)
    omega
  have h3 := hm _ (reflect_lower ht hp (mem_filter.mpr ⟨hz,hzp⟩))
  have hfar : 2*x-p < y := by omega
  have hn : 2*x-p ∈ right S p := mem_filter.mpr ⟨hx',by omega⟩
  have hR : right S p = {x,2*x-p,y} :=
    (eq_of_subset_of_card_le (insert_subset hx (insert_subset hn (singleton_subset_iff.mpr hy)))
      (by simp [hr,show x ≠ 2*x-p by omega,he.ne,hfar.ne])).symm
  have hpar := partners ht hp (hl.trans hr.symm)
  obtain ⟨a,ha,hay⟩ := hpar y hy
  obtain ⟨b,hb,hbx⟩ := hpar x hx
  have h4 := left_used hx hm hr hu ha hb (by omega)
  have he' : 3*b-2*a ∈ right S p := mem_filter.mpr ⟨h4,by omega⟩
  simp only [hR,mem_insert,mem_singleton] at he'
  exact ⟨y,hy,by omega⟩

theorem unit_defect (hn : S.Nonempty) (hs : 7 ≤ #S)
    (he : #(edges S) ≤ #S + #(tri S) + #(quad S)) : 2 ≤ #(windows S) := by
  obtain ⟨p,x,hp,hx,hpx,hx',hm,hu,hl,hr,ht⟩ := seven_shape hn hs he
  have hx0 : x ∈ right S p := mem_filter.mpr ⟨hx,hpx⟩
  have hx1 : 2*x-p ∈ right S p := mem_filter.mpr ⟨hx',by omega⟩
  obtain ⟨y,hy,hey⟩ := third_distance hp hx0 hx' hm hu hl hr ht
  have hpar := partners ht hp (hl.trans hr.symm)
  obtain ⟨a,ha,hay⟩ := hpar y hy
  obtain ⟨b,hb,hbx⟩ := hpar (2*x-p) hx1
  obtain ⟨c,hc,hcx⟩ := hpar x hx0
  apply windows_of_seven (a:=a) (d:=x-p) (by omega)
  intro i hi
  interval_cases i
  · simpa using (mem_filter.mp ha).1
  · rw [show a+(x-p)*1=b by omega];exact (mem_filter.mp hb).1
  · rw [show a+(x-p)*2=c by omega];exact (mem_filter.mp hc).1
  · rwa [show a+(x-p)*3=p by omega]
  · rwa [show a+(x-p)*4=x by omega]
  · rwa [show a+(x-p)*5=2*x-p by omega]
  · rw [show a+(x-p)*6=y by omega];exact (mem_filter.mp hy).1

lemma defect_gap (hn : S.Nonempty) (hs : 7 ≤ #S) (hc : #(windows S) ≤ 1) :
    2 ≤ defect S := by
  have he := lt_of_not_ge (fun h ↦ (not_le_of_gt (show 1 < 2 by decide))
    ((unit_defect hn hs h).trans hc))
  unfold defect
  have hh : #S + #(tri S) + #(quad S) + 1 ≤ #(edges S) := he
  have hl : (#S : ℚ) + #(tri S) + #(quad S) + 1 ≤ #(edges S) := by exact_mod_cast hh
  linarith

end Erdos272.Diagram
