import Solution.EndFill
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}
open Scale
variable {i j r t p g : ℕ}


lemma Start.rooted (c₀ : Start S a a d) (hy : y ∈ S) : path a d S y := by
  by_cases he : y=a
  · rw [he]
    exact .inr ⟨0,by simp,fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj];simpa using c₀.root⟩
  have hd := c₀.pos
  have h := c₀.low _ hy
  have hl := c₀.next.2.2 _ hy (by omega)
  rcases hl.eq_or_lt with he'|hu
  · rw [← he']
    exact beginning c₀.next
  by_cases ht : y=a+2*d
  · refine .inr ⟨2,by omega,?_⟩
    intro j hj
    interval_cases j
    · simpa using c₀.root
    · simpa using c₀.next.2.1
    rwa [show a+d*2=y by omega]
  obtain ⟨P,hP,hg,ha,hx,hy'⟩ := c₀.quiet _ c₀.next.2.1 y hy hu (by omega)
    he (pair_clear c₀.next c₀.low ht)
  exact first_path hd c₀.next c₀.low hg hP ha hx hy'

theorem Quiet.good (h : Quiet S b) (hs : 2 ≤ #S) (hu : S ⊆ Icc 1 n) (hb : b ∈ S) :
    Good S := by
  obtain ⟨a,d,c⟩ := start_exists hs hb h
  have he : S ⊆ axis S a d := by
    intro y hy
    refine mem_filter.mpr ⟨hy,?_⟩
    rcases (c.low _ hb).eq_or_lt with ha|ha
    · subst b
      exact c.rooted hy
    exact c.grounded ha hy
  exact (Subset.antisymm he (axis_sub _ _ _)).symm ▸
    axis_good c.pos hu c.next.1 c.next.2.1

theorem private_fault (hf : IsArithInterSet n G) (hb : Centered G b)
    (hs : S ∈ G) (hl : 2 ≤ #S) (hn : ¬Good S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ b ∧ y ≠ b ∧ x < y ∧ ¬Tail S (x,y) ∧
      ∀ T ∈ G, x ∈ T → y ∈ T → T=S := by
  have hh : ¬ Quiet S b := fun h ↦ hn (h.good hl (board_sub hf _ hs) (hb S hs))
  unfold Quiet at hh
  push Not at hh
  obtain ⟨x,hx,y,hy,hxy,hxb,hyb,ht,hw⟩ := hh
  refine ⟨x,hx,y,hy,hxb,hyb,hxy,ht,?_⟩
  intro T hT h1 h2
  by_contra he
  exact hw ⟨S ∩ T,inter_subset_left,hf.2 hs hT (Ne.symm he),mem_inter.mpr ⟨hb S hs,hb T hT⟩,
    mem_inter.mpr ⟨hx,h1⟩,mem_inter.mpr ⟨hy,h2⟩⟩

end Erdos272.EndTransfer
