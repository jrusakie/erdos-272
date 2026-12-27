import Solution.InteriorIsolate

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma Shared.mono (h : Shared F p S) (hg : F ⊆ G) : Shared G p S := by
  obtain ⟨A,ha,B,hb,hn,hq⟩ := h
  exact ⟨A,hg ha,B,hg hb,hn,hq⟩

lemma Unique.mono (hc : Unique F) (hg : G ⊆ F) : Unique G :=
  fun p S T hs ht ↦ hc p S T (hs.mono hg) (ht.mono hg)

theorem independent (hf : IsArithInterSet n F) (hm : Meets F)
    (ht : ∀ S ∈ F, 3 ≤ #S) (hc : Unique F) :
    LinearIndepOn ℚ (row F) ↑F := by
  apply linearIndepOn_finset_iff.mpr
  intro w hz S hs
  by_contra hn
  let G := F.filter fun T ↦ w T ≠ 0
  have hg : G ⊆ F := filter_subset _ _
  have hk : Kills G w (Icc 1 n) := by
    have hu := kills hz (Icc 1 n)
    have h0 : ∀ T ∈ F, T ∉ G → w T = 0 := by
      intro T hT hn'
      by_contra hq
      exact hn' (mem_filter.mpr ⟨hT,hq⟩)
    refine ⟨(sum_subset hg h0).trans hu.1,?_⟩
    intro p hp
    refine Eq.trans ?_ (hu.2 p hp)
    unfold weight
    exact sum_subset hg (fun U hU h ↦ by rw [h0 U hU h,zero_mul])
  have ha : System n G w := ⟨legal_sub hf hg,meets_sub hm hg,
    fun _ h ↦ ht _ (hg h),hc.mono hg,hk,fun _ h ↦ (mem_filter.mp h).2⟩
  exact ha.empty ⟨S,mem_filter.mpr ⟨hs,hn⟩⟩

theorem shadow_bound (hf : IsArithInterSet n F) (hm : Meets F)
    (ht : ∀ S ∈ F, 3 ≤ #S) (hc : Unique F) :
    #F ≤ #(shadow F) + 1 := by
  have hlin : LinearIndependent ℚ (fun x : ↥F ↦ row F x.val) :=
    independent hf hm ht hc
  have hb := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe,Fintype.card_coe] at hb
  exact hb

theorem any_cut (hn : 1 ≤ n) (hf : IsArithInterSet n F) (hG : G ⊆ F)
    (ht : ∀ S ∈ G, #S ≠ 2)
    (hcost : #(F \ G) + #(shadow G) ≤ (n-1)/4 + n.choose 2) (hc : Unique G) :
    #F ≤ erdos_272.answer n := by
  by_contra! h
  have hu : ∀ S ∈ G, 3 ≤ #S := by
    intro S hs
    have := strict_minimum hn hf h _ (hG hs)
    have := ht _ hs
    omega
  have hh := shadow_bound (legal_sub hf hG) (meets_sub (strict_meets hn hf h) hG) hu hc
  have := card_sdiff_add_card_eq_card hG
  rw [positive_rounding n hn] at h
  omega

theorem survives (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F)
    (hd : #(F \ G) + 1 ≤ (n-1)/4) :
    ∃ p R Q, Shared G p R ∧ Shared G p Q ∧ ∃ z ∈ R, p.1 < z ∧ z < p.2 ∧ z ∉ Q := by
  by_contra! h
  have hq : Unique G := by
    intro p R Q hr hq z hz h1 h2
    exact h p R Q hr hq z hz h1 h2
  let A := F.filter fun S ↦ #S = 2
  have ha : #A ≤ 1 := pairs_le_one hf hst
  have hi : G \ A ⊆ F := Subset.trans sdiff_subset hG
  have hj : F \ (G \ A) ⊆ (F \ G) ∪ A := by
    intro S hs
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    by_cases h : S ∈ A
    · exact mem_union.mpr (.inr h)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hs,fun hu ↦ hn (mem_sdiff.mpr ⟨hu,h⟩)⟩))
  have hc := (card_le_card hj).trans (card_union_le _ _)
  have hv := shadow_card (Subset.trans hi hf.1)
  have hh : ∀ S ∈ G \ A, #S ≠ 2 :=
    fun S hs he ↦ (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨hi hs,he⟩)
  exact hst.not_ge (any_cut hn hf hi hh (by omega) (hq.mono sdiff_subset))

end Interior
end Erdos272.Diagram
