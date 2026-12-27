import Solution.Forced

/- A local proof of the short-intersection case of Bie's rank bound.
   The ambient family is allowed to supply the omitter. -/
namespace Erdos272
open Finset
namespace Diagram

def row (F : Family) (S : Row) : Option ↥(shadow F) → ℚ
  | none => 1
  | some x => inc (two x.val) S

variable {F G : Family} {n : ℕ}

lemma kills {w : Row → ℚ} (hz : ∑ S ∈ F, w S • row F S = 0) (U : Row) :
    Kills F w U := by
  constructor
  · have hh := congrFun hz none
    simpa [sum_apply,row] using hh
  · intro x hx
    by_cases h : x ∈ shadow F
    · have he := congrFun hz (some ⟨x,h⟩)
      simpa [weight,sum_apply,row] using he
    · apply sum_eq_zero
      intro A ha
      have hn : ¬ two x ⊆ A := by
        intro he
        apply h
        refine mem_biUnion.mpr ⟨A,ha,?_⟩
        obtain ⟨i,j⟩ := x
        exact mem_edges.mpr ⟨he (mem_insert_self _ _),
          he (mem_insert_of_mem (mem_singleton_self _)),(mem_edges.mp hx).2.2⟩
      simp [inc,hn]

lemma independent (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : CompactMeets G) :
    LinearIndepOn ℚ (row G) ↑G := by
  obtain ⟨p,hp⟩ := pivot (meets_sub hm hG)
  apply linearIndepOn_finset_iff.mpr
  intro w hz
  have hu := (legal_sub hf hG).1
  obtain ⟨ht,hr⟩ := support hu (meets_sub hm hG) hc (kills hz _)
  apply separate hu hp ht hr
  intro d hd hdG
  by_contra hn
  have hpos := (mem_Icc.mp hd).1
  have hm' := mem_powerset.mp (hu hdG)
  have he := mem_Icc.mp (hm' (show p-2*d ∈ Construction.allFive p d by simp [Construction.allFive]))
  have ha : Active G w p := ⟨d,hpos,by omega,hdG,hn⟩
  obtain ⟨e,he',hh,h1,h2,h3,h4⟩ := active_rows hu hp ht hr ha
  exact hnc p (forced_center hf hm he' hh (hG h1) (hG h2) (hG h3) (hG h4))

theorem compact_shadow (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : CompactMeets G) :
    #G ≤ #(shadow G) + 1 := by
  have hlin : LinearIndependent ℚ (fun x : ↥G ↦ row G x.val) :=
    independent hf hm hnc hG hc
  have hb := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at hb
  exact hb

end Diagram

variable {F G : Family} {n : ℕ}

theorem short_intersection_rank (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F)
    (hg : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → #(S ∩ T) ≤ 5) :
    #G ≤ #(shadow G) + 1 :=
  Diagram.compact_shadow hf hm hnc hG (Diagram.compact_of_short (legal_sub hf hG) hg)

theorem strict_meets (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : Meets F := by
  rw [positive_rounding n hn] at hst
  exact legal_meets hf (by omega)

theorem strict_no_center (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : ∀ p, ¬ Centered F p :=
  fun _ hc ↦ hst.not_ge (centered_upper hn hf hc)

theorem long_meet_cost (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F)
    (hg : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → #(S ∩ T) ≤ 5) :
    (n-1)/4 + n.choose 2 < #(F \ G) + #(shadow G) := by
  have h1 := short_intersection_rank hf (strict_meets hn hf hst) (strict_no_center hn hf hst) hG hg
  have h2 := card_sdiff_add_card_eq_card hG
  rw [positive_rounding n hn] at hst
  omega

theorem long_meet_cover (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F)
    (hg : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → #(S ∩ T) ≤ 5) :
    (n-1)/4 < #(F \ G) := by
  have h := long_meet_cost hn hf hst hG hg
  have := shadow_card (legal_sub hf hG).1
  omega

theorem after_few_deletions (hn : 1 ≤ n) (hf : IsArithInterSet n F) (hG : G ⊆ F)
    (hd : #(F \ G) ≤ (n-1)/4)
    (hg : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → #(S ∩ T) ≤ 5) :
    #F ≤ erdos_272.answer n :=
  le_of_not_gt fun h ↦ (long_meet_cover hn hf h hG hg).not_ge hd

theorem six_rows_upper (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hs : ∀ S ∈ F, #S ≤ 6) : #F ≤ erdos_272.answer n := by
  refine after_few_deletions hn hf (Subset.refl _) (by simp) ?_
  intro S hS T hT hn'
  by_contra! h
  have hx := eq_of_subset_of_card_le inter_subset_left (le_trans (hs _ hS) h)
  have hy := eq_of_subset_of_card_le inter_subset_right (le_trans (hs _ hT) h)
  exact hn' (hx.symm.trans hy)

end Erdos272
