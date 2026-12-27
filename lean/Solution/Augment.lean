import Solution.CorrectedGram

namespace Erdos272
open Finset
variable {F G : Family} {n : ℕ}
namespace Diagram
variable {w : Row → ℚ}

theorem corr_support {n : ℕ} (hf : IsArithInterSet n F) (hm : Meets F)
    (hc : Eight F) (hk : Kills F w (Icc 1 n))
    (hz : ∀ P ∈ reserve F, weight F w P = 0) : Restricted F w ∧ Relation F w := by
  have hs := corr_form hf hc w hz
  rw [hk.1,show (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) = 0 from
    sum_eq_zero fun x hx ↦ by rw [hk.2 x hx]; norm_num] at hs
  have hD : ∀ S ∈ F, 0 ≤ w S ^ 2 * corrected S :=
    fun S hS ↦ mul_nonneg (sq_nonneg _) (corr_nonneg (meets_pos hm hS) (hc _ hS))
  have h0 := sum_nonneg hD
  have h1 : 0 ≤ ∑ i ∈ Icc 1 n, weight F w (one i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (three i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (four i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h6 : 0 ≤ ∑ i ∈ windows (Icc 1 n), weight F w i^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · refine corr_eliminate hf hm hc ?_ hz ?_
    · have he : (∑ S ∈ F, w S ^ 2 * corrected S) = 0 := by linarith
      intro S hS hw
      have hz := (sum_eq_zero_iff_of_nonneg hD).mp he S hS
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hw)
    · apply squares (f:=fun i ↦ weight F w i)
      linarith
  · apply recover hf.1 hk
    · apply squares (f:=fun i ↦ weight F w (one i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (three i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (four i))
      linarith

noncomputable def extended (F : Family) (S : Row) :
    Option ↥(shadow F) ⊕ ↥(reserve F) → ℚ
  | .inl x => row F S x
  | .inr P => inc P.val S

lemma aug_independent (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Eight G) :
    LinearIndepOn ℚ (extended G) ↑G := by
  obtain ⟨p,hp⟩ := pivot (meets_sub hm hG)
  apply linearIndepOn_finset_iff.mpr
  intro w hz
  have hu := (legal_sub hf hG).1
  have hz0 : ∑ S ∈ G, w S • row G S = 0 := by
    funext x
    simpa [sum_apply,extended] using congrFun hz (.inl x)
  have hz1 : ∀ P ∈ reserve G, weight G w P = 0 := by
    intro P hP
    simpa [sum_apply,extended,weight] using congrFun hz (.inr ⟨P,hP⟩)
  obtain ⟨ht,hr⟩ := corr_support (legal_sub hf hG) (meets_sub hm hG) hc
    (kills hz0 (Icc 1 n)) hz1
  apply separate hu hp ht hr
  intro d hd hdG
  by_contra hn
  have hpos := (mem_Icc.mp hd).1
  have hm' := mem_powerset.mp (hu hdG)
  have he := mem_Icc.mp (hm' (show p-2*d ∈ Construction.allFive p d by simp [Construction.allFive]))
  have ha : Active G w p := ⟨d,hpos,by omega,hdG,hn⟩
  obtain ⟨e,he',hh,h1,h2,h3,h4⟩ := active_rows hu hp ht hr ha
  exact hnc p (forced_center hf hm he' hh (hG h1) (hG h2) (hG h3) (hG h4))

theorem aug_shadow (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Eight G) :
    #G ≤ #(shadow G) + 1 + #(reserve G) := by
  have hlin : LinearIndependent ℚ (fun x : ↥G ↦ extended G x.val) :=
    aug_independent hf hm hnc hG hc
  have hb := hlin.fintype_card_le_finrank
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_option,Fintype.card_coe] at hb
  exact hb

end Diagram
open Diagram

theorem reserve_cost (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F) (hg : Eight G) :
    (n-1)/4 + n.choose 2 < #(F \ G) + #(shadow G) + #(reserve G) := by
  have h1 := aug_shadow hf (strict_meets hn hf hst) (strict_no_center hn hf hst) hG hg
  have h2 := card_sdiff_add_card_eq_card hG
  rw [positive_rounding n hn] at hst
  omega

theorem reserve_many (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hg : Eight F) :
    (n-1)/4 < #(reserve F) := by
  have h := reserve_cost hn hf hst (Subset.refl _) hg
  simp only [Finset.sdiff_self,card_empty] at h
  have := shadow_card hf.1
  omega

end Erdos272
