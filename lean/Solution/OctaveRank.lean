import Solution.BlockForm

namespace Erdos272
open Finset
variable {F G : Family} {n : ℕ}
namespace Diagram
variable {w : Row → ℚ}

theorem block_support {n : ℕ} (hf : IsArithInterSet n F) (hm : Meets F)
    (hc : Octaves F) (hk : Kills F w (Icc 1 n))
    (hz : ∀ P ∈ reserve F, weight F w P = 0) : Restricted F w ∧ Relation F w := by
  have hs := block_form hf hc w
  rw [sum_eq_zero (s:=reserve F) (f:=fun i ↦ weight F w i ^ 2)
    (fun i hi ↦ by rw [hz i hi];norm_num)] at hs
  rw [hk.1,show (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) = 0 from
    sum_eq_zero fun x hx ↦ by rw [hk.2 x hx]; norm_num] at hs
  have hD : ∀ S ∈ F, 0 ≤ w S ^ 2 * surplus S :=
    fun S hS ↦ mul_nonneg (sq_nonneg _) (surplus_nonneg (meets_pos hm hS))
  have h0 := sum_nonneg hD
  have hc' : 0 ≤ ∑ A ∈ classes F, total F w A ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : 0 ≤ ∑ i ∈ Icc 1 n, weight F w (one i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (three i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (four i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h6 : 0 ≤ ∑ i ∈ windows (Icc 1 n), weight F w i^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · refine long_eliminate hf hm ?_ hz ?_
    · have he : (∑ S ∈ F, w S ^ 2 * surplus S) = 0 := by linarith
      have hb : (∑ A ∈ classes F, total F w A ^ 2) = 0 := by linarith
      refine block_small hm ?_ (squares (f:=total F w) hb.le)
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

theorem octave_support (hf : IsArithInterSet n F) (hm : Meets F)
    (hc : Octaves F) (hk : Kills F w (Icc 1 n))
    (hz : ∀ P ∈ critical F, weight F w P = 0) : Restricted F w ∧ Relation F w := by
  refine block_support hf hm hc hk (all_zero hf.1 hz ?_)
  have hs := block_form hf hc w
  rw [hk.1,show (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) = 0 from
    sum_eq_zero fun x hx ↦ by rw [hk.2 x hx]; norm_num] at hs
  have hD : 0 ≤ ∑ S ∈ F, w S ^ 2 * surplus S :=
    sum_nonneg fun _ hS ↦ mul_nonneg (sq_nonneg _) (surplus_nonneg (meets_pos hm hS))
  have hc' : 0 ≤ ∑ A ∈ classes F, total F w A ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : 0 ≤ ∑ i ∈ Icc 1 n, weight F w (one i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

lemma octave_independent (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Octaves G) :
    LinearIndepOn ℚ (selected G) ↑G := by
  obtain ⟨p,hp⟩ := pivot (meets_sub hm hG)
  apply linearIndepOn_finset_iff.mpr
  intro w hz
  have hu := (legal_sub hf hG).1
  have hz0 : ∑ S ∈ G, w S • row G S = 0 := by
    funext x
    simpa [sum_apply,selected] using congrFun hz (.inl x)
  have hz1 : ∀ P ∈ critical G, weight G w P = 0 := by
    intro P hP
    simpa [sum_apply,selected,weight] using congrFun hz (.inr ⟨P,hP⟩)
  obtain ⟨ht,hr⟩ := octave_support (legal_sub hf hG) (meets_sub hm hG) hc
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

theorem octave_shadow (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Octaves G) :
    #G ≤ #(shadow G) + 1 + #(critical G) := by
  have hlin : LinearIndependent ℚ (fun x : ↥G ↦ selected G x.val) :=
    octave_independent hf hm hnc hG hc
  have hb := hlin.fintype_card_le_finrank
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_option,Fintype.card_coe] at hb
  exact hb

end Diagram
open Diagram

theorem octave_cost (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F) (hg : Octaves G) :
    (n-1)/4 + n.choose 2 < #(F \ G) + #(shadow G) + #(critical G) := by
  have h1 := octave_shadow hf (strict_meets hn hf hst) (strict_no_center hn hf hst) hG hg
  have h2 := card_sdiff_add_card_eq_card hG
  rw [positive_rounding n hn] at hst
  omega

theorem octave_many (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hg : Octaves F) :
    (n-1)/4 < #(critical F) := by
  have h := octave_cost hn hf hst (Subset.refl _) hg
  simp only [Finset.sdiff_self,card_empty] at h
  have := shadow_card hf.1
  omega

end Erdos272


