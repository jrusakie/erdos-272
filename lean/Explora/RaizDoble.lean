import Explora.PlanoEnunciados

/- lem:double (D. O'Keefe, `roots.tex`, §6): count of crooked rows through a root with a
   single deficient pair. The classification into three shapes is `Scale.Lone.shape`; here it is added
   that `h+d·{0,1,2,4}` and `h+d·{0,1,2,3,4,6}` do not coexist at the same scale and orientation. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {C : Family} {n h x y d : ℕ} {S T : Row} {p : ℕ × ℕ}

/-- Codes of the rows with a single deficient pair: `d·(-1,2)`, `d·(1,-2)` and `d·(1,4)`. -/
def lonePairs (n h : ℕ) : Finset (ℕ × ℕ) :=
  let v := min (h-1) (n-h)/2
  (((segment v).image fun d ↦ arc (h-d) (h+2*d)) ∪
    ((segment v).image fun d ↦ arc (h+d) (h-2*d))) ∪ tips n h 4

lemma lonePairs_card (n h : ℕ) :
    #(lonePairs n h) ≤ 2*(min (h-1) (n-h)/2) + ((h-1)/4 + (n-h)/4) := by
  unfold lonePairs tips
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (two_images _ _ _ _) (two_images _ _ _ _))

/-- From the pair `d·(1,4)` to the pair `d·(1,6)`, with the same orientation. -/
def stretch (h : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if h < p.1 then (p.1,p.2+2*(p.1-h)) else (p.1-2*(h-p.2),p.2)

/-- Code of a row with a single deficient pair: a pair of the row in `lonePairs` that is
    deficient, or whose stretched pair is. -/
lemma lone_code (hb : S ⊆ Icc 1 n) (hh : h ∈ S) (hg : ¬ Good S) (hl : 4 ≤ #S)
    (hn : #(faults S h ∅) ≤ 1) :
    ∃ p ∈ edges S, p ∈ lonePairs n h ∧
      (p ∈ faults S h ∅ ∨ stretch h p ∈ faults S h ∅) := by
  obtain ⟨x,y,d,he,a⟩ := lone_of_small (H:={S}) (Or.inl rfl) (mem_singleton_self S) hb hh hg hl hn
  have hd := a.pos
  have hx := a.value
  have hyb := mem_Icc.mp (hb a.hy)
  have hxb := mem_Icc.mp (hb a.hx)
  have hhb := mem_Icc.mp (hb hh)
  unfold Nat.dist at hx
  have hedge := (mem_filter.mp he).1
  rcases a.shape hb with ⟨hy,hs,h1,h2⟩|⟨hy,hs⟩
  · unfold Nat.dist at hy
    refine ⟨_,hedge,mem_union_left _ ?_,Or.inl he⟩
    rcases hs with hs|hs
    · exact mem_union_left _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,
        congrArg₂ arc (by omega) (by omega)⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,
        congrArg₂ arc (by omega) (by omega)⟩)
  rcases hy with hy|hy
  · unfold Nat.dist at hy
    refine ⟨_,hedge,mem_union_right _ ?_,Or.inl he⟩
    rcases hs with hs|hs
    · exact mem_union_left _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,
        congrArg₂ arc (by omega) (by omega)⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,
        congrArg₂ arc (by omega) (by omega)⟩)
  · -- with `y = h ± 6d` the row contains `h ± 4d`
    obtain ⟨z,hz,hz',hside⟩ := on_path (i:=2) (show 0 < 2*d by omega) a.even_path (by omega)
    unfold Nat.dist at hy hz'
    refine ⟨arc x z,arc_mem a.hx hz (by omega),mem_union_right _ ?_,Or.inr ?_⟩
    · rcases hs with hs|hs
      · exact mem_union_left _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,
          congrArg₂ arc (by omega) (by omega)⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,
          congrArg₂ arc (by omega) (by omega)⟩)
    · have he' : stretch h (arc x z) = arc x y := by
        rcases hs with hs|hs
        · rw [arc_comm x z,arc_eq (show z ≤ x by omega),arc_comm x y,arc_eq (show y ≤ x by omega)]
          simp only [stretch,ite_eq_right (show ¬ h < z by omega)]
          exact Prod.ext (by change z-2*(h-x) = y; omega) rfl
        · rw [arc_eq (show x ≤ z by omega),arc_eq (show x ≤ y by omega)]
          simp only [stretch,ite_eq_left (show h < x by omega)]
          exact Prod.ext rfl (by change z+2*(x-h) = y; omega)
      rw [he']
      exact he

/-- Sum of deficient pairs of rows through `h`: they are private, so they fit in `Z`. -/
lemma faults_sum (hf : IsArithInterSet n C) (hc : Centered C h) (h3 : ∀ S ∈ C, 3 ≤ #S)
    {Z : Finset (ℕ × ℕ)} (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) : ∑ S ∈ C, #(faults S h ∅) ≤ #Z := by
  have hl : ∀ S ∈ C, S ∈ longRows C h := fun S hS ↦ mem_filter.mpr ⟨hS,hc S hS,h3 S hS⟩
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr hZ)
  · intro S hS T hT hne
    refine disjoint_left.mpr fun p hp hq ↦ hne ?_
    exact exclusive hf (hl S hS) (hl T hT) hp (mem_filter.mp hq).1

/-- **lem:double**, count. -/
theorem doble : Doble := by
  intro n h C Z _ hf hc hC hZ
  have h3 : ∀ S ∈ C, 3 ≤ #S := fun S hS ↦ (by decide : 3 ≤ 4).trans (hC S hS).1
  have hl : ∀ S ∈ C, S ∈ longRows C h := fun S hS ↦ mem_filter.mpr ⟨hS,hc S hS,h3 S hS⟩
  have hb := board_sub hf
  let K := C.filter fun S ↦ #(faults S h ∅) ≤ 1
  have hK : ∀ S ∈ K, ∃ p ∈ edges S, p ∈ lonePairs n h ∧
      (p ∈ faults S h ∅ ∨ stretch h p ∈ faults S h ∅) := fun S hS ↦ by
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    exact lone_code (hb S h1) (hc S h1) (hC S h1).2 (hC S h1).1 h2
  choose! f hedge hlone hfault using hK
  have hinj : Set.InjOn f K := by
    intro S hS T hT he
    have h1 := (mem_filter.mp (mem_coe.mp hS)).1
    have h2 := (mem_filter.mp (mem_coe.mp hT)).1
    rcases hfault S hS with hp|hp
    · exact exclusive hf (hl S h1) (hl T h2) hp (he ▸ hedge T hT)
    rcases hfault T hT with hq|hq
    · exact (exclusive hf (hl T h2) (hl S h1) hq (he ▸ hedge S hS)).symm
    · exact exclusive hf (hl S h1) (hl T h2) hp (he ▸ (mem_filter.mp hq).1)
  have h4 : #K ≤ 2*(min (h-1) (n-h)/2) + ((h-1)/4 + (n-h)/4) :=
    (card_le_card_of_injOn f hlone hinj).trans (lonePairs_card n h)
  have h5 := faults_sum hf hc h3 hZ
  have h6 : 2*#C ≤ ∑ S ∈ C, #(faults S h ∅) + #K := by
    have h7 : #K = ∑ S ∈ C, if #(faults S h ∅) ≤ 1 then 1 else 0 := card_filter _ _
    rw [h7,← sum_add_distrib,Nat.mul_comm,← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun S hS ↦ ?_
    by_cases h8 : #(faults S h ∅) ≤ 1
    · rw [ite_eq_left h8]
      have : 0 < #(faults S h ∅) := by
        obtain ⟨p,_,_,h9⟩ := lone_code (hb S hS) (hc S hS) (hC S hS).2 (hC S hS).1 h8
        rcases h9 with h9|h9 <;> exact card_pos.mpr ⟨_,h9⟩
      omega
    · rw [ite_eq_right h8]
      omega
  omega

end Erdos272.Plano

#print axioms Erdos272.Plano.doble
