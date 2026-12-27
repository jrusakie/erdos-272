import Solution.SixDensity
import Solution.BillTheorem

namespace Erdos272.Balance
open Finset Erdos272.Star
variable {a b d i j l u v : ℕ}

lemma copairs_compl (a b : ℕ) : #(copairs a b)+#(bad a b) = a*b := by
  have he : copairs a b = (segment a ×ˢ segment b).filter fun p ↦ p.1.Coprime p.2 := by
    ext ⟨i,j⟩
    rw [copairs,mem_mixed,mem_filter]
    refine ⟨fun h ↦ ⟨h.1,h.2.2.2⟩,fun h ↦ ⟨h.1,?_,?_,h.2⟩⟩
    · exact (mem_Icc.mp (mem_product.mp h.1).1).1
    · exact (mem_Icc.mp (mem_product.mp h.1).2).1
  rw [he,bad,card_filter_add_card_filter_not,card_product,segment_card,segment_card]

lemma positive_wing (a : ℕ) :
    #(copairs a a) = 2*#(outer a) + if a=0 then 0 else 1 := by
  by_cases ha : a = 0
  · subst a
    have hc : outer 0 = ∅ := by
      ext ⟨i,j⟩
      simp only [mem_outer,mem_wing,notMem_empty,iff_false]
      omega
    simp [hc,copairs,mixed,segment]
  have h : copairs a a = outer a ∪ (outer a).image Prod.swap ∪ {(1,1)} := by
    ext ⟨i,j⟩
    rw [copairs,mem_mixed,mem_product,mem_union,mem_union,mem_singleton]
    constructor
    · rintro ⟨⟨hi,hj⟩,hi',hj',hp⟩
      rcases lt_trichotomy i j with hl|rfl|hl
      · exact .inl (.inl (mem_outer.mpr ⟨mem_wing.mpr ⟨hl,(mem_Icc.mp hj).2,hp⟩,hi'⟩))
      · exact .inr (by simp [(Nat.coprime_self _).mp hp])
      · exact .inl (.inr (mem_image.mpr
          ⟨(j,i),mem_outer.mpr ⟨mem_wing.mpr ⟨hl,(mem_Icc.mp hi).2,hp.symm⟩,hj'⟩,rfl⟩))
    rintro ((hp|hp)|hp)
    · simp only [mem_outer,mem_wing] at hp
      exact ⟨⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
        by omega,by omega,hp.1.2.2⟩
    · obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp hp
      simp only [Prod.swap_prod_mk,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      simp only [mem_outer,mem_wing] at hx
      exact ⟨⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
        by omega,by omega,hx.1.2.2.symm⟩
    · simp only [Prod.mk.injEq] at hp
      simp [hp.1,hp.2,segment,show 1 ≤ a by omega]
  have hs : ∀ i j, (i,j) ∈ (outer a).image Prod.swap → j < i := by
    rintro i j hp
    obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp hp
    simp only [Prod.swap_prod_mk,Prod.mk.injEq] at he
    exact he.2 ▸ he.1 ▸ (mem_wing.mp (mem_outer.mp hx).1).1
  have h1 : Disjoint (outer a) ((outer a).image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hi hj
    exact (hs _ _ hj).not_ge (mem_wing.mp (mem_outer.mp hi).1).1.le
  have h2 : Disjoint (outer a ∪ (outer a).image Prod.swap) {(1,1)} := by
    rw [disjoint_singleton_right]
    intro hp
    rcases mem_union.mp hp with hi|hj
    · exact lt_irrefl _ (mem_wing.mp (mem_outer.mp hi).1).1
    exact lt_irrefl _ (hs _ _ hj)
  rw [h,card_union_of_disjoint h2,card_union_of_disjoint h1,
    card_image_of_injective _ (show Function.Injective (Prod.swap : Pair → Pair) from fun _ _ hxy ↦ congrArg Prod.swap hxy),card_singleton,ite_eq_right ha,two_mul]

lemma primitive_output (i u v : ℕ) (hv : 1 ≤ v) :
    3*(i+(u+v))^2 ≤ 10*(output i (u+v) u + u*v + if u=0 then 1 else 0) := by
  have hw (k : ℕ) : 3*k^2 ≤ 10*#(outer k)+5 := by
    have hc := copairs_compl k k
    rw [positive_wing] at hc
    have := Density.sharp k k
    rw [sq]
    split at hc <;> omega
  have hu := safe_size u v hv
  have hh : #(outer (u+v)) + 1 ≤ #(safe u (u+v)) + u*v + (if u=0 then 1 else 0) := by
    by_cases h : u=0 <;> simp [h] at hu ⊢ <;> omega
  unfold output
  linarith only [hh,hw i,hw (u+v),Density.sharp i (u+v),copairs_compl i (u+v)]

end Erdos272.Balance
