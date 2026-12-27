import Solution.Primitive
import Solution.RefinedGrid

namespace Erdos272.Claims
open Finset Intervals Erdos272.Star Scale Lanes
open scoped Classical

variable {F H : Family} {n h x y z d i j : ℕ} {S T : Row} {p : Pair}

noncomputable def congruent (H : Family) (h d : ℕ) :=
  H.filter fun S ↦ ∀ z ∈ S, d ∣ Nat.dist h z

lemma aligned (H : Family) (h : ℕ) (hd : 0 < d) :
    cells n h (congruent H h d) d = cells n h H d := by
  ext ⟨i,j⟩
  rw [mem_cells hd,mem_cells hd,congruent,mem_filter]
  exact ⟨fun ⟨hl,hr,h0,hs,_⟩ ↦ ⟨hl,hr,h0,hs⟩,
    fun ⟨hl,hr,h0,hs⟩ ↦ ⟨hl,hr,h0,hs,fun _ hz ↦ grid_dvd hl hz⟩⟩

noncomputable def fees (H : Family) (h d : ℕ) := paid (congruent H h d) h d

def built (n h : ℕ) (H : Family) :=
  (segment n).filter fun d ↦ (2,2) ∈ cells n h H d

lemma dues (n h : ℕ) (H : Family) :
    ∑ d ∈ segment n, #(cells n h H d) ≤
      #((segment n).biUnion (fees H h)) + #(built n h H) := by
  have hp : ∀ d ∈ segment n, #(cells n h H d) ≤
      #(fees H h d) + if (2,2) ∈ cells n h H d then 1 else 0 := by
    intro d hd
    have hpos := (mem_Icc.mp hd).1
    have hc : ∀ p ∈ cells n h H d, 0 < p.1 + p.2 :=
      fun _ ht ↦ ((mem_cells hpos).mp ht).2.2.1
    have h1 := charge n h (congruent H h d) hpos
    rw [aligned H h hpos] at h1
    unfold fees
    split
    · have h2 := cell_card _ hc
      split at h2 <;> omega
    next hn =>
      have h2 := Forks.cell_strict _ hc hn
      omega
  have hdis : (segment n : Set ℕ).PairwiseDisjoint (fees H h) := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro a _ b _ ⟨p,hp⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
  have h1 := sum_le_sum hp
  rw [sum_add_distrib,← sum_filter,← card_biUnion hdis] at h1
  simp only [sum_const,smul_eq_mul,mul_one] at h1
  exact h1

abbrev widened (H : Family) (n h : ℕ) := H ∪ spokes (outside n h) h

lemma genuine_bill (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hs : H ⊆ longRows F h) (hg : ∀ S ∈ H, Good S) :
    #H ≤ #(grants H h) + #(built n h (widened H n h)) := by
  let V := outside n h
  let A := spokes V h
  let G := widened H n h
  have ha : ∀ S ∈ A, h ∈ S ∧ Good S ∧ S ⊆ Icc 1 n ∧ ∃ x ∈ S, x ≠ h := by
    intro S hS
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    refine ⟨mem_insert_self _ _,good_small ⟨_,mem_insert_self _ _⟩ (spoke_mem
      (show ({h,x} : Row) ∈ A from mem_image_of_mem _ hx)).2,?_,x,by simp,(mem_erase.mp hx).1⟩
    exact insert_subset hh (singleton_subset_iff.mpr (outside_sub _ _ hx))
  have hc : Centered G h := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · exact long_center _ _ _ (hs h1)
    · exact (ha _ h1).1
  have hu : ∀ S ∈ G, S ⊆ Icc 1 n := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · exact board_sub hf _ (long_sub _ _ (hs h1))
    · exact (ha _ h1).2.2.1
  have hi : ∀ S ∈ G, Good S := by
    intro S hS
    exact (mem_union.mp hS).elim (hg _) (fun h1 ↦ (ha _ h1).2.1)
  have he : Across G h 0 := by
    simp only [Across,Nat.mod_zero]
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · have hhh := long_center _ _ _ (hs h1)
      have hl := long_size _ _ _ (hs h1)
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(S.erase h) by rw [card_erase_of_mem hhh];omega)
      exact ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hx).1⟩
    · exact (ha _ h1).2.2.2
  have hd : Disjoint H A := disjoint_left.mpr fun S hS hT ↦
    (show ¬ 3 ≤ 2 by decide) ((long_size _ _ _ (hs hS)).trans (spoke_mem hT).2)
  have hsub : (segment n).biUnion (fees G h) ⊆ grants H h ∪ V.image (arc h) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨d,_,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hw,hf'⟩ := mem_filter.mp hp
    obtain ⟨S,hS,hp'⟩ := mem_biUnion.mp hw
    obtain ⟨hS,hd'⟩ := mem_filter.mp hS
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp'
    by_cases h0 : x=h
    · subst x
      exact mem_union_right _ (mem_image.mpr ⟨y,mem_erase.mpr
        ⟨hxy.ne',hu _ hS hy⟩,arc_eq hxy.le⟩)
    by_cases h1 : y=h
    · subst y
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_erase.mpr
        ⟨hxy.ne,hu _ hS hx⟩,(arc_comm _ _).trans (arc_eq hxy.le)⟩)
    have h2 : S ∈ H := by
      refine (mem_union.mp hS).resolve_right ?_
      intro hT
      obtain ⟨z,_,heq⟩ := mem_image.mp hT
      change ({h,z} : Row) = S at heq
      rw [← heq] at hx hy
      exact hxy.ne ((mem_singleton.mp ((mem_insert.mp hx).resolve_left h0)).trans
        (mem_singleton.mp ((mem_insert.mp hy).resolve_left h1)).symm)
    exact mem_union_left _ (grant_iff.mpr ⟨S,h2,hp',h0,h1,hf'.symm ▸ hd'⟩)
  have h1 := (all_cells hu hi hc he).trans (dues n h G)
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : #(V.image (arc h)) ≤ #V := card_image_le
  have h4 : #V = n-1 := outside_card hh
  have h5 : #A = n-1 := spokes_card hh
  rw [show #G = #H + #A from card_union_of_disjoint hd] at h1
  change #H ≤ #(grants H h) + #(built n h G)
  omega

end Erdos272.Claims

