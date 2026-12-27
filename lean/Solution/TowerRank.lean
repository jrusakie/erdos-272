import Solution.TowerDetect

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}
lemma short_support (hf : IsArithInterSet n F) (hm : Meets F)
    (ht : ∀ S ∈ F, #S ≠ 2) (hh : Trace F w) : Restricted F w ∧ Relation F w := by
  refine ⟨?_,hh.short⟩
  intro S hs hw
  have hl := hh.ceiling hs hw
  have hn := no_pairs hh hf hm ht hs hw
  apply hh.short_row hs hw _ (meets_pos hm hs)
  by_contra! h
  obtain ⟨_,T,hu,hv,he,_⟩ := hh.six hf hs hw (by omega)
  exact no_pairs hh hf hm ht hu hv he

lemma independent_no_pair (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : ∀ w, Kills G w (Icc 1 n) → Trace G w) (ht : ∀ S ∈ G, #S ≠ 2) :
    LinearIndepOn ℚ (row G) ↑G := by
  obtain ⟨p,hp⟩ := pivot (meets_sub hm hG)
  apply linearIndepOn_finset_iff.mpr
  intro w hz
  have hu := (legal_sub hf hG).1
  obtain ⟨ht,hr⟩ := short_support (legal_sub hf hG) (meets_sub hm hG) ht (hc w (kills hz _))
  apply separate hu hp ht hr
  intro d hd hdG
  by_contra hn
  have hpos := (mem_Icc.mp hd).1
  have hm' := mem_powerset.mp (hu hdG)
  have he := mem_Icc.mp (hm' (show p-2*d ∈ Construction.allFive p d by simp [Construction.allFive]))
  have ha : Active G w p := ⟨d,hpos,by omega,hdG,hn⟩
  obtain ⟨e,he',hh,h1,h2,h3,h4⟩ := active_rows hu hp ht hr ha
  exact hnc p (forced_center hf hm he' hh (hG h1) (hG h2) (hG h3) (hG h4))

theorem shadow_criterion (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : ∀ w, Kills G w (Icc 1 n) → Trace G w) (ht : ∀ S ∈ G, #S ≠ 2) :
    #G ≤ #(shadow G) + 1 := by
  have hlin : LinearIndependent ℚ (fun x : ↥G ↦ row G x.val) :=
    independent_no_pair hf hm hnc hG hc ht
  have hb := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at hb
  exact hb



theorem shadow_bound (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Nested G) (ht : ∀ S ∈ G, #S ≠ 2) :
    #G ≤ #(shadow G) + 1 :=
  shadow_criterion hf hm hnc hG
    (fun _ hw ↦ trace (legal_sub hf hG) (meets_sub hm hG) hc hw) ht

lemma nested_mono (h : G ⊆ F) (hc : Nested F) : Nested G :=
  fun k hk S hs T ht U hu ↦ hc k hk S (h hs) T (h ht) U (h hu)

theorem any_cut (hn : 1 ≤ n) (hf : IsArithInterSet n F) (hG : G ⊆ F)
    (ht : ∀ S ∈ G, #S ≠ 2)
    (hcost : #(F \ G) + #(shadow G) ≤ (n-1)/4 + n.choose 2) (hc : Nested G) :
    #F ≤ erdos_272.answer n := by
  by_contra! h
  have hh := shadow_bound hf (strict_meets hn hf h) (strict_no_center hn hf h) hG hc ht
  have := card_sdiff_add_card_eq_card hG
  rw [positive_rounding n hn] at h
  omega

end Tower
end Erdos272.Diagram
