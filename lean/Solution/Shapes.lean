import Solution.Defect

namespace Erdos272.Diagram
open Finset
open Construction

def FirstFour (T : Row) : Prop :=
  #T ≤ 2 ∨ (∃ a b c, a < b ∧ a+c=2*b ∧ T = {a,b,c}) ∨
    (∃ a b c d, a < b ∧ a+c=2*b ∧ b+d=2*c ∧ T = {a,b,c,d})

def Five (T : Row) : Prop := ∃ h d, 0 < d ∧ 2*d ≤ h ∧ T = allFive h d

variable {S : Row} {p a b c e : ℕ}

lemma from_three (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a < b) (he : a+c = 2*b) (hs : #S = 3) : FirstFour S := by
  refine .inr (.inl ⟨a,b,c,hab,he,(eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) ?_).symm⟩)
  simp [hs,hab.ne,show b ≠ c by omega,show a ≠ c by omega]

lemma from_four (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (hab : a < b) (h1 : a+c = 2*b) (h2 : b+e = 2*c) (hs : #S = 4) : FirstFour S := by
  refine .inr (.inr ⟨a,b,c,e,hab,h1,h2,(eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr he)))) ?_).symm⟩)
  simp (disch := simp only [mem_insert,mem_singleton]; omega) only
    [hs,card_insert_of_notMem,card_singleton]
  omega

lemma from_five (ha : a ∈ S) (hb : b ∈ S) (hp : p ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (hab : a < b) (h1 : a+p = 2*b) (h2 : b+c = 2*p) (h3 : p+e = 2*c)
    (hs : #S = 5) : Five S := by
  refine ⟨p,c-p,by omega,by omega,?_⟩
  rw [allFive,show p-2*(c-p) = a by omega,show p-(c-p)=b by omega,
    show p+(c-p)=c by omega,show p+2*(c-p)=e by omega]
  exact (eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (insert_subset hp
    (insert_subset hc (singleton_subset_iff.mpr he))))) (by
      simp (disch := simp only [mem_insert,mem_singleton]; omega) only
        [hs,card_insert_of_notMem,card_singleton]
      omega)).symm

lemma ordered_two {V : Row} (hc : #V = 2) : ∃ x y, x < y ∧ V = {x,y} := by
  obtain ⟨x,y,hne,he⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨x,y,h,he⟩
  · exact ⟨y,x,h,he.trans (pair_comm _ _)⟩

lemma shape_two (hp : p ∈ S) (ht : (tri S).image (triCode p) = triBox S p)
    (hq : (quad S).image (quadCode p) = quadBox S p)
    (hL : #(left S p) ≤ 2) (hR : #(right S p) = 2) (hL' : 1 ≤ #(left S p)) :
    FirstFour S ∨ Five S := by
  obtain ⟨x,y,hxy,he⟩ := ordered_two hR
  have hx : x ∈ right S p := he.symm ▸ mem_insert_self _ _
  have hy : y ∈ right S p := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hc : ∀ z ∈ right S p, z=x ∨ z=y := by
    intro z hz
    simpa only [he,mem_insert,mem_singleton] using hz
  have hm : ∀ z ∈ right S p, x ≤ z := fun z hz ↦ by have := hc z hz; omega
  obtain ⟨hpy,z,hz,hzx⟩ := right_spacing hq hx hm hy hxy.ne'
  obtain ⟨hx',hpx⟩ := mem_filter.mp hx
  obtain ⟨hy',_⟩ := mem_filter.mp hy
  have hs := size_split hp
  rcases (show #(left S p) = 1 ∨ #(left S p) = 2 by omega) with hl|hl
  · exact .inl (from_four hz hp hx' hy' (by omega) hzx hpy (by omega))
  · obtain ⟨a,b,hab,hℓ⟩ := ordered_two hl
    have ha : a ∈ left S p := hℓ.symm ▸ mem_insert_self _ _
    have hb : b ∈ left S p := hℓ.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have h1 := hc _ (reflect_lower ht hp ha)
    have h2 := hc _ (reflect_lower ht hp hb)
    obtain ⟨ha',_⟩ := mem_filter.mp ha
    obtain ⟨hb',hbp⟩ := mem_filter.mp hb
    exact .inr (from_five ha' hb' hp hx' hy' hab (by omega) (by omega) hpy (by omega))

theorem tight_shape (hn : S.Nonempty) (ht : Tight S) : FirstFour S ∨ Five S := by
  obtain ⟨p,hp,hl,hr⟩ := median hn
  obtain ⟨ht,hq⟩ := full_boxes ht hp hl hr
  have hw := width_two hq
  have hs := size_split hp
  by_cases h : #(right S p) = 2
  · exact shape_two hp ht hq (by omega) h (by omega)
  left
  by_cases hsmall : #S ≤ 2
  · exact .inl hsmall
  have hL : #(left S p) = 1 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #(left S p))
  have hc := (mem_filter.mp (reflect_lower ht hp hx)).1
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  exact from_three ha hp hc hb (by omega) (by omega)

lemma four_size (h : FirstFour S) : #S ≤ 4 := by
  rcases h with hs|⟨a,b,c,_,_,rfl⟩|⟨a,b,c,d,_,_,_,rfl⟩
  · omega
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two.trans (by decide)))
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ card_le_two)))

lemma all_size (hd : 0 < a) (hh : 2*a ≤ p) : #(allFive p a) = 5 := by
  simp (disch := simp only [mem_insert,mem_singleton]; omega) only
    [allFive,card_insert_of_notMem,card_singleton]

lemma five_size (h : Five S) : #S = 5 := by
  obtain ⟨_,_,hd,hh,rfl⟩ := h
  exact all_size hd hh

end Erdos272.Diagram
