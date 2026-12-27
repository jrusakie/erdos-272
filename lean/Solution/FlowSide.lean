import Solution.FlowRows
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

def Face (F : Family) (h : ℕ) :=
  ∀ S ∈ Omits F h, ∃ x ∈ S, h < x
def Anchor (F : Family) (h : ℕ) :=
  ∃ S ∈ Omits F h, ∀ x ∈ S, h < x

lemma faced (hf : Face F h) : Oriented F h := by
  rcases (ordinaryRows (Omits F h)).eq_empty_or_nonempty with h0|⟨T,ht⟩
  · exact .inr h0
  obtain ⟨ht,ho⟩ := mem_filter.mp ht
  obtain ⟨x,hx,hx'⟩ := hf _ ht
  refine .inl ⟨T,ht,ho,?_⟩
  by_contra! hu
  apply (mem_filter.mp ht).2
  rw [regular ho]
  exact mem_Icc.mpr ⟨hu,hx'.le.trans (site_bounds hx).2⟩

lemma free (hf : Face F h) (ha : ¬Anchor F h) : reserved (Omits F h) = ∅ := by
  rcases faced hf with ⟨T,ht,_,hh⟩|h0
  · exact (ha ⟨T,ht,fun _ hx ↦ hh.trans_le (site_bounds hx).1⟩).elim
  exact no_reserve h0

def Side (N h L : ℕ) (F : Family) :=
  Face F h ∧ (L=h-1 ∨ L=N ∧ ¬Anchor F h)

namespace Root
variable (p : Root N h F)
include p

lemma turn (hf : ¬Face F h) :
    Root N (mirror (N+1) h) (flipFamily (N+1) F) ∧
    Face (flipFamily (N+1) F) (mirror (N+1) h) := by
  have hh := p.board
  have hs : Omits (crooked (flipFamily (N+1) F)) (mirror (N+1) h) ⊆
      flipFamily (N+1) (Omits (crooked F) h) := by
    intro S hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨hs,hg⟩ := mem_filter.mp hs
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    have hu := board_sub p.legal _ ht
    refine mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,fun he ↦ hg (Reflection.good hu he)⟩,
      fun hw ↦ hx (mem_image_of_mem _ hw)⟩,rfl⟩
  have hc := (card_le_card hs).trans card_image_le
  refine ⟨⟨p.large,Reflection.mirror_mem hh,Reflection.legal p.legal,
    p.strict.trans_eq (Reflection.card p.legal.1).symm,(Nat.mul_le_mul_left _ hc).trans p.few⟩,?_⟩
  unfold Face at hf
  push Not at hf
  obtain ⟨T,ht,hu⟩ := hf
  intro S hs
  obtain ⟨R,hr,rfl⟩ := pull_omit p.legal hh hs
  obtain ⟨x,hx⟩ := p.meet T (omit_sub _ _ ht) R (omit_sub _ _ hr)
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have he := hu x hx
  have hn : x ≠ h := fun hi ↦ (mem_filter.mp ht).2 (hi ▸ hx)
  have := mem_Icc.mp hh
  exact ⟨mirror (N+1) x,mem_image_of_mem _ hx',by unfold mirror;omega⟩

lemma aligned_right (hf : Face F h) (hs : S ∈ rows F h d) (hd : 0 < d) (he : ¬Off F h d) :
    ∀ x ∈ S, h < x := by
  have ht := (mem_filter.mp (mem_filter.mp hs).1).1
  obtain ⟨y,hy,hy'⟩ := hf _ ht
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  have hb : Band d S := (congrArg (Band d) ha).mpr
    (run_band _ _ hd ((by decide : 0 < 3).trans_le (p.triple ht)))
  intro x hx
  have hu : x%d=h%d := by_contra fun hne ↦ he ⟨S,p.lines d hs,x,hx,hne⟩
  exact lt_of_not_ge (fun hl ↦ (mem_filter.mp ht).2 (hb.2.2 x hx y hy h hl hy'.le hu.symm))

lemma span_size (hf : Side N h L F) (he : Branch F h e) (hd : 0 < d) :
    ∃ w, (N+1-w)/d+1 ≤ Scale.span e N L d/d+1 ∧ ∀ S ∈ rows F h d, w ≤ first S := by
  unfold Scale.span
  split
  next hh =>
    refine ⟨L+1,by rw [Nat.add_sub_add_right],?_⟩
    intro S hs
    have hu := p.aligned_right hf.1 hs hd (he.2.2 d hh.1 hh.2)
    have ht := (mem_filter.mp (mem_filter.mp hs).1).1
    have hl := hu _ (first_mem (card_pos.mp ((by decide : 0 < 3).trans_le (p.triple ht))))
    rcases hf.2 with rfl|⟨_,ha⟩
    · omega
    exact (ha ⟨_,ht,hu⟩).elim
  refine ⟨1,by simp,?_⟩
  intro S hs
  have ht := (mem_filter.mp (mem_filter.mp hs).1).1
  have hb := board_sub p.legal _ (omit_sub _ _ ht)
  exact (mem_Icc.mp (hb (first_mem (card_pos.mp ((by decide : 0 < 3).trans_le (p.triple ht)))))).1

end Root
end Erdos272.Flow
