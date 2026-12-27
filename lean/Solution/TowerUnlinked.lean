import Solution.TowerPitch

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def Mark (F : Family) (S : Row) : Prop :=
  ∃ a d, 0 < d ∧ S = runs a d 7 ∧ ∃ b k, runs b (6*d) k ∈ F ∧ a ∈ runs b (6*d) k

def Clear (F : Family) : Prop := ∀ S ∈ F, ¬ Mark F S

lemma no_seven (hf : IsArithInterSet n F) (ht : Trace F w) (hc : Clear F)
    (hs : S ∈ F) (hw : w S ≠ 0) : #S ≠ 7 := by
  intro he
  let G := F.filter fun T ↦ w T ≠ 0 ∧ #T = 7
  have hh : S ∈ G := mem_filter.mpr ⟨hs,hw,he⟩
  obtain ⟨T,hu,hv⟩ := exists_max_image G stride ⟨S,hh⟩
  obtain ⟨hT,hw',he'⟩ := mem_filter.mp hu
  obtain ⟨a,d,hd,hr⟩ := repr_good (ht.seven hT hw' he') (by omega)
  rw [he'] at hr
  have hm : Top F w d := by
    intro Q hQ hw he
    have := hv Q (mem_filter.mpr ⟨hQ,hw,he⟩)
    rwa [hr,stride_runs] at this
  apply hc T hT
  exact ⟨_,_,hd,hr,big_link ht hf hd hm (hr ▸ hT) (hr ▸ hw')⟩

lemma off_support (hf : IsArithInterSet n F) (hm : Meets F)
    (hc : Nested F) (ht : Clear F) (hk : Kills F w (Icc 1 n)) : Restricted F w ∧ Relation F w := by
  have hh := trace hf hm hc hk
  refine ⟨?_,hh.short⟩
  intro S hs hw
  have hl := hh.ceiling hs hw
  have hn := no_seven hf hh ht hs hw
  apply hh.short_row hs hw _ (meets_pos hm hs)
  by_contra! h
  obtain ⟨_,T,hu,hv,he,_⟩ := hh.six hf hs hw (by omega)
  exact no_seven hf hh ht hu hv he

lemma independent_off (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Nested G) (ht : Clear G) :
    LinearIndepOn ℚ (row G) ↑G := by
  obtain ⟨p,hp⟩ := pivot (meets_sub hm hG)
  apply linearIndepOn_finset_iff.mpr
  intro w hz
  have hu := (legal_sub hf hG).1
  obtain ⟨ht,hr⟩ := off_support (legal_sub hf hG) (meets_sub hm hG) hc ht (kills hz _)
  apply separate hu hp ht hr
  intro d hd hdG
  by_contra hn
  have hpos := (mem_Icc.mp hd).1
  have hm' := mem_powerset.mp (hu hdG)
  have he := mem_Icc.mp (hm' (show p-2*d ∈ Construction.allFive p d by simp [Construction.allFive]))
  have ha : Active G w p := ⟨d,hpos,by omega,hdG,hn⟩
  obtain ⟨e,he',hh,h1,h2,h3,h4⟩ := active_rows hu hp ht hr ha
  exact hnc p (forced_center hf hm he' hh (hG h1) (hG h2) (hG h3) (hG h4))

theorem off_shadow (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Nested G) (ht : Clear G) :
    #G ≤ #(shadow G) + 1 := by
  have hlin : LinearIndependent ℚ (fun x : ↥G ↦ row G x.val) :=
    independent_off hf hm hnc hG hc ht
  have hb := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at hb
  exact hb


end Tower
end Erdos272.Diagram
