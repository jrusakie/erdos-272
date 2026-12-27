import Solution.RightShell

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d c e : ℕ} {S T : Row} {D : Finset Pair}

def Across (F : Family) (h e : ℕ) : Prop :=
  ∀ S ∈ F, ∃ x ∈ S, x % e ≠ h % e

lemma all_cells (hs : ∀ S ∈ H, S ⊆ Icc 1 n)
    (hg : ∀ S ∈ H, Good S) (hc : Centered H h) (ho : Across H h e) :
    #H ≤ ∑ d ∈ segment n, #(cells n h H d) := by
  let rows := fun d ↦ (cells n h H d).image (fun p ↦ grid h d p.1 p.2)
  have hu : H ⊆ (segment n).biUnion rows := by
    intro S hS
    obtain ⟨x,hx,hx'⟩ := ho _ hS
    have hn : x ≠ h := fun he ↦ hx' (he ▸ rfl)
    obtain ⟨d,hp⟩ := good_paths (hg _ hS) (Subset.refl _) (hc _ hS)
    have hd := (path_step (hp _ hx) hn).1
    obtain ⟨l,r,hl,hr,hpos,hg⟩ := paths_grid (hs _ hS) (hc _ hS) hx hn hd hp
    have hdn : d ≤ n := by
      have u := Nat.mul_le_mul_left d (show 1 ≤ l+r from hpos)
      rw [Nat.mul_one,Nat.mul_add] at u
      omega
    refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,hdn⟩,?_⟩
    exact mem_image.mpr ⟨(l,r),(mem_cells hd).mpr ⟨hl,hr,hpos,hg ▸ hS⟩,hg.symm⟩
  exact (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))

lemma no_multiple (hd : 0 < d) (ho : Across H h e)
    (hu : (cells n h H d).Nonempty) : ¬ e ∣ d := by
  obtain ⟨⟨i,j⟩,hp⟩ := hu
  obtain ⟨hl,_,_,hs⟩ := (mem_cells hd).mp hp
  obtain ⟨x,hx,hx'⟩ := ho _ hs
  exact fun hdiv ↦ hx' (residue_iff.mpr (hdiv.trans (grid_dvd hl hx)))

noncomputable def unblocked (H : Family) (h e : ℕ) :=
  (shadow H).filter fun p ↦ ¬ blocked h e p

lemma unblocked_cost (hs : ∀ S ∈ H, S ⊆ Icc 1 n)
    (hg : ∀ S ∈ H, Good S) (hc : Centered H h) (ho : Across H h e) :
    #H ≤ #(unblocked H h e) + (n-1)/4 := by
  let f := fun d ↦ (paid H h d).filter fun p ↦ ¬ blocked h e p
  have hp : ∀ d ∈ segment n, #(cells n h H d) ≤ #(f d) + if bonus n h H d then 1 else 0 := by
    intro d hd
    rcases (cells n h H d).eq_empty_or_nonempty with h0|hne
    · simp [h0]
    have hpos := (mem_Icc.mp hd).1
    have hfree := no_multiple hpos ho hne
    have he : paid H h d ⊆ f d := by
      intro p ht
      refine mem_filter.mpr ⟨ht,?_⟩
      rintro ⟨ha,hb⟩
      apply hfree
      rw [← (mem_filter.mp ht).2]
      exact Nat.dvd_gcd (residue_iff.mp ha) (residue_iff.mp hb)
    have hbound : ∀ p ∈ cells n h H d, 0 < p.1 + p.2 :=
      fun _ ht ↦ ((mem_cells hpos).mp ht).2.2.1
    exact (cell_card _ hbound).trans (Nat.add_le_add_right
      ((charge n h H hpos).trans (card_le_card he)) _)
  have hdis : (segment n : Set ℕ).PairwiseDisjoint f := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro a _ b _ ⟨p,hp⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    exact (mem_filter.mp (mem_filter.mp ha).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hb).1).2
  have hu : (segment n).biUnion f ⊆ unblocked H h e := by
    intro p hp
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  have h1 := (all_cells hs hg hc ho).trans (sum_le_sum hp)
  rw [sum_add_distrib,← sum_filter,← card_biUnion hdis] at h1
  simp only [sum_const,smul_eq_mul,mul_one] at h1
  exact h1.trans (Nat.add_le_add (card_le_card hu) (bonus_count n h H))

end Erdos272.Lanes
