import Solution.FlowSide
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

namespace Root
variable (p : Root N h F)
include p

lemma layers_cap (hf : Side N h L F) (he : Branch F h e) (hd : 2 ≤ d)
    (hs : ∀ S ∈ secondary F h, s ≤ #S) :
    #(rows F h d) ≤ area (Scale.span e N L d/d+1) 0 s := by
  rcases (rows F h d).eq_empty_or_nonempty with h0|hne
  · simp [h0]
  have hp : 0 < d := by omega
  obtain ⟨x,_,hx⟩ := Stock.common_pitch hp p.meet (hne.mono (p.lines d))
  have hc : Centered (rows F h d) x := fun S hS ↦ hx S (p.lines d hS)
  obtain ⟨w,hw,hc'⟩ := p.span_size hf he hp
  have hh := p.layer_card hc hp hw hc'
  let m := Scale.span e N L d/d+1
  let G := fun k ↦ (rows F h d).filter fun S ↦ #S=k
  have hu : rows F h d ⊆ (Icc s m).biUnion G := by
    intro S ht
    have hu : 0 < #(G #S) := card_pos.mpr ⟨S,mem_filter.mpr ⟨ht,rfl⟩⟩
    have hv : 0 < min (#S-0) (m+1-#S) := hu.trans_le (hh #S)
    exact mem_biUnion.mpr ⟨#S,mem_Icc.mpr ⟨hs _ (p.secondary_row ht hd),by omega⟩,mem_filter.mpr ⟨ht,rfl⟩⟩
  rw [← layers_eq]
  exact ((card_le_card hu).trans card_biUnion_le).trans (sum_le_sum (fun k _ ↦ hh k))

lemma length (hd : 0 < d) (hs : S ∈ rows F h d) : #S ≤ N/d+1 := by
  have ht := (mem_filter.mp (mem_filter.mp hs).1).1
  have hb := board_sub p.legal _ (omit_sub _ _ ht)
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  have hh := p.triple ht
  have h1 := (mem_Icc.mp (hb (ha.ge (mem_image.mpr
    ⟨0,mem_range.mpr (by omega),by simp⟩) : a ∈ S))).1
  have h2 := (mem_Icc.mp (hb (ha.ge (mem_image.mpr
    ⟨#S-1,mem_range.mpr (by omega),rfl⟩) : a+d*(#S-1) ∈ S))).2
  have h3 : #S-1 ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)
  omega

lemma spread (hs : S ∈ secondary F h) :
    ∃ d ∈ Icc 2 12, S ∈ rows F h d ∧ #S ≤ N/d+1 := by
  obtain ⟨ht,hg,ho⟩ := secondary_mem.mp hs
  have h3 := p.triple ht
  obtain ⟨a,d,hd,ha⟩ := Check.run_set (by omega) hg
  have hu : S ∈ rows F h d := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hg⟩,a,ha⟩
  have h2 : 2 ≤ d := by
    by_contra! hh
    rw [show d=1 by omega] at hu
    exact ho (line_unit (mem_filter.mp (p.lines 1 hu)).2)
  have he := p.length hd hu
  exact ⟨d,mem_Icc.mpr ⟨h2,twelve (D:=d) (p.long ht) h3 ⟨h2,dvd_refl _,he⟩⟩,hu,he⟩

lemma upper (hs : S ∈ secondary F h) : #S ≤ N/2+1 := by
  obtain ⟨d,hd,_,hu⟩ := p.spread hs
  exact hu.trans (Nat.add_le_add_right (Nat.div_le_div_left (mem_Icc.mp hd).1 (by decide)) _)

lemma cap (hf : Side N h L F) (he : Branch F h e) (hs : ∀ S ∈ secondary F h, s ≤ #S) :
    #(secondary F h) ≤ ∑ d ∈ Icc 2 12, area (Scale.span e N L d/d+1) 0 s := by
  have hc : secondary F h ⊆ (Icc 2 12).biUnion (rows F h) := by
    intro S hS
    obtain ⟨d,hd,hu,_⟩ := p.spread hS
    exact mem_biUnion.mpr ⟨d,hd,hu⟩
  exact ((card_le_card hc).trans card_biUnion_le).trans
    (sum_le_sum (fun d hd ↦ p.layers_cap hf he (mem_Icc.mp hd).1 hs))

end Root
end Erdos272.Flow
