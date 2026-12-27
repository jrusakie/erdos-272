import Solution.ExteriorGrid
import Solution.StrictBill
namespace Erdos272
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical

variable {F H K : Family} {h n d : ℕ} {S T : Row}

def Forks.enlarge (F H : Family) (h : ℕ) (D : Row) :=
  H ∪ D.image (vacancy F h)

lemma Forks.enlargement (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hu : H ⊆ longRows F h)
    {D : Row} (hD : D ⊆ Forks.windows n h H) :
    let G := enlarge F H h D
    IsArithInterSet n G ∧ Centered G h ∧ (∀ S ∈ G, 3 ≤ #S) ∧
    Forks.windows n h G ⊆ Forks.windows n h H ∧ visible G h ⊆ visible H h ∧ #G = #H + #D := by
  let V := D.image (vacancy F h)
  let G := H ∪ V
  have hs := hu.trans (long_sub F h)
  have he : ∀ S ∈ V, h ∈ S ∧ Good S ∧ #S = 3 ∧ S ∉ F ∧ ∃ T ∈ H, S ⊆ T := by
    intro S hS
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
    obtain ⟨hd,hW⟩ := mem_filter.mp (hD hd)
    have hp := (mem_Icc.mp hd).1
    obtain ⟨ha,hb,_,hc⟩ := vacancy_spec hf hp (hs hW)
    exact ⟨ha,hb,vacancy_size hf hp (hs hW),absent hf hst hp (hs hW),_,hW,hc⟩
  have hc : Centered G h := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · exact long_center _ _ _ (hu h1)
    · exact (he _ h1).1
  have hl : ∀ S ∈ G, 3 ≤ #S := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · exact long_size _ _ _ (hu h1)
    · exact (he _ h1).2.2.1.ge
  have ht : ∀ S ∈ G, ∃ T ∈ H, S ⊆ T := by
    intro S hS
    rcases mem_union.mp hS with h1|h1
    · exact ⟨S,h1,Subset.refl _⟩
    · exact (he _ h1).2.2.2.2
  have hg : IsArithInterSet n G := by
    constructor
    · intro S hS
      obtain ⟨T,hT,hsub⟩ := ht S hS
      exact mem_powerset.mpr (hsub.trans (board_sub hf _ (hs hT)))
    · intro S hS T hT hn
      have hh' : (S ∩ T).Nonempty := ⟨h,mem_inter.mpr ⟨hc S hS,hc T hT⟩⟩
      change Good (S ∩ T)
      rcases mem_union.mp hS with h1|h1
      · rcases mem_union.mp hT with h2|h2
        · exact hf.2 (hs h1) (hs h2) hn
        rw [inter_comm] at hh' ⊢
        exact meet_triple (he _ h2).2.1 (he _ h2).2.2.1.le hh'
      exact meet_triple (he _ h1).2.1 (he _ h1).2.2.1.le hh'
  have hw : Forks.windows n h G ⊆ Forks.windows n h H := by
    intro d hd
    obtain ⟨hd,hS⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨hd,(mem_union.mp hS).resolve_right ?_⟩
    intro hT
    have := (he _ hT).2.2.1
    have := window_card hg (mem_Icc.mp hd).1 hS
    omega
  have hp : visible G h ⊆ visible H h := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    obtain ⟨S,hS,he⟩ := mem_biUnion.mp hp
    obtain ⟨T,hT,hsub⟩ := ht S hS
    obtain ⟨hi,hj,hij⟩ := mem_edges.mp he
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨T,hT,mem_edges.mpr ⟨hsub hi,hsub hj,hij⟩⟩,ha⟩
  have hd : Disjoint H V := disjoint_left.mpr fun S hS hT ↦ (he _ hT).2.2.2.1 (hs hS)
  have hcard : #V = #D := card_image_iff.mpr (fun _ hx _ hy ↦
    vacancy_inj hf hst hs h (hD hx) (hD hy))
  exact ⟨hg,hc,hl,hw,hp,(card_union_of_disjoint hd).trans (congrArg (#H+·) hcard)⟩

/-- In a hypothetical global violation, every subfamily of members
    of size at least three through any one site can be paid by its
    own exterior pairs. No two-sided pitch allowance remains. -/
theorem no_surplus (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hu : H ⊆ longRows F h) :
    #H ≤ #(visible H h) := by
  obtain ⟨hg,hc,hl,hw,hp,hcard⟩ := enlargement hf hst hu (Subset.refl _)
  have h1 := (exterior_window hh hg hc hl).trans (Nat.add_le_add (card_le_card hp) (card_le_card hw))
  rw [hcard] at h1
  omega

theorem strict_many_omitters (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    n + (n-1)/4 + #(edges (outside n h) \ visible (longRows F h) h) <
      #(Omits F h) + #(leaves n h F) := by
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hm := strict_meets hn hf hst
  have ho : (Omits F h).Nonempty := by
    by_contra he
    apply strict_no_center hn hf hst h
    intro S hs
    exact by_contra (fun hn ↦ he ⟨S,mem_filter.mpr ⟨hs,hn⟩⟩)
  have hc := root_partition hf hm ho
  have hl := no_surplus hh hf hst (Subset.refl _)
  have h1 := card_sdiff_add_card_eq_card (view_subset hf (h:=h) (Subset.refl _))
  rw [edges_exact,outside_card hh] at h1
  have he := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  rw [positive_rounding n hn] at hst
  omega

end Erdos272

