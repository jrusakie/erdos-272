import Solution.Middle

namespace Erdos272.Diagram
open Finset Construction
open scoped Classical

variable {F G : Family} {w : Row → ℚ} {n p d x y : ℕ}

def Live (F : Family) (w : Row → ℚ) (p d : ℕ) : Prop :=
  0 < d ∧ 2*d ≤ p ∧ allFive p d ∈ F ∧ w (allFive p d) ≠ 0

lemma live_min (hf : F ⊆ (Icc 1 n).powerset) (ha : Active F w p) :
    ∃ d, Live F w p d ∧ ∀ e, Live F w p e → d ≤ e := by
  let D := (Icc 1 ((n-1)/4)).filter (Live F w p)
  have he : ∀ i, i ∈ D ↔ Live F w p i := by
    intro i
    exact ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h.1,upper_pitch hf h.2.1 h.2.2.1⟩,h⟩⟩
  obtain ⟨e,hl⟩ := ha
  have hn : D.Nonempty := ⟨e,(he e).mpr hl⟩
  exact ⟨D.min' hn,(he _).mp (min'_mem _ _),fun i hi ↦ min'_le _ _ ((he i).mpr hi)⟩

lemma force (hf : F ⊆ (Icc 1 n).powerset) (hp : Across F p) (ht : Restricted F w)
    (hr : Relation F w) (hl : Live F w p d) (hmin : ∀ e, Live F w p e → d ≤ e)
    {T : Row} (hT : FirstFour T)
    (hval : ∀ f, Selects (Icc 1 n) T f → Exchange f →
      ∀ e, Live F w p e → d ≤ e → (f (allFive p e) ≠ 0 ↔ e = d)) : T ∈ F := by
  obtain ⟨f,htest,hsel⟩ := selector hr (Icc 1 n) hT
  have hv := hval f hsel htest.2
  obtain ⟨A,hA,hne,hw,hf'⟩ := test_isolate hl.2.2.1 hl.2.2.2 htest ((hv d hl le_rfl).mpr rfl)
  rcases ht A hA hw with h4|⟨k,e,he,hk,rfl⟩
  · have eq : A = T := by
      by_contra hn
      rw [hsel _ (mem_powerset.mp (hf hA)) h4,ite_eq_right hn] at hf'
      exact hf' rfl
    exact eq ▸ hA
  · have eq := active_pivot hf hp ht hr (h:=k) ⟨e,he,hk,hA,hw⟩
    subst k
    have hu : Live F w p e := ⟨he,hk,hA,hw⟩
    exact (hne (congrArg (allFive p) ((hv e hu (hmin e hu)).mp hf'))).elim

lemma active_rows (hf : F ⊆ (Icc 1 n).powerset) (hp : Across F p) (ht : Restricted F w)
    (hr : Relation F w) (ha : Active F w p) :
    ∃ d, 0 < d ∧ 2*d ≤ p ∧ allFive p d ∈ F ∧ west p d ∈ F ∧ east p d ∈ F ∧ middle p d ∈ F := by
  obtain ⟨d,hl,hmin⟩ := live_min hf ha
  have hd := hl.1
  have hh := hl.2.1
  refine ⟨d,hd,hh,hl.2.2.1,?_,?_,?_⟩
  · refine force hf hp ht hr hl hmin (.inl card_le_two) ?_
    intro f hs he e hu _
    have hb := arm_eval hu.1 hu.2.1 (mem_powerset.mp (hf hu.2.2.1))
      (show p-2*d < p by omega) hs he
    have := hu.2.1
    rw [hb]
    omega
  · refine force hf hp ht hr hl hmin (.inl card_le_two) ?_
    intro f hs he e hu _
    have hb := arm_eval hu.1 hu.2.1 (mem_powerset.mp (hf hu.2.2.1))
      (show p < p+2*d by omega) hs he
    have := hu.2.1
    rw [hb]
    omega
  · refine force hf hp ht hr hl hmin (middle_four hd (by omega)) ?_
    intro f hs he e hu hde
    exact middle_eval hd (by omega) hde hu.2.1 (mem_powerset.mp (hf hu.2.2.1)) hs he

lemma forced_center (hf : IsArithInterSet n G) (hm : Meets G)
    (hd : 0 < d) (hh : 2*d ≤ p) (ha : allFive p d ∈ G)
    (hw : west p d ∈ G) (he : east p d ∈ G) (ht : middle p d ∈ G) : Centered G p := by
  intro T hT
  by_contra hn
  obtain ⟨x,hx⟩ := hm T hT _ hw
  obtain ⟨y,hy⟩ := hm T hT _ he
  obtain ⟨z,hz⟩ := hm T hT _ ht
  obtain ⟨hxt,hxw⟩ := mem_inter.mp hx
  obtain ⟨hyt,hye⟩ := mem_inter.mp hy
  obtain ⟨hzt,hzm⟩ := mem_inter.mp hz
  have hL : p-2*d ∈ T := by
    rcases mem_insert.mp hxw with rfl|e
    · exact hxt
    exact (hn ((mem_singleton.mp e) ▸ hxt)).elim
  have hR : p+2*d ∈ T := by
    rcases mem_insert.mp hye with rfl|e
    · exact (hn hyt).elim
    exact mem_singleton.mp e ▸ hyt
  let A := T ∩ allFive p d
  have hp : p ∈ allFive p d := by simp [allFive]
  have hg := hf.2 hT ha (fun e ↦ hn (e.symm ▸ hp))
  have hs : A ⊂ allFive p d := ⟨inter_subset_right,fun h ↦ hn (mem_inter.mp (h hp)).1⟩
  have hc : #A < 5 := (card_lt_card hs).trans_eq (all_size hd hh)
  have h4 : FirstFour A := (tight_shape (good_nonempty hg)
    (short_tight hg hc.le)).resolve_right (fun h ↦ hc.ne (five_size h))
  have hsub := short_span hd hh h4 inter_subset_right
    (mem_inter.mpr ⟨hL,by simp [allFive]⟩) (mem_inter.mpr ⟨hR,by simp [allFive]⟩)
  have hz' := hsub (mem_inter.mpr ⟨hzt,(show middle p d ⊆ allFive p d by
    simp [middle,allFive,subset_iff]) hzm⟩)
  have hne : z ≠ p := fun e ↦ hn (e ▸ hzt)
  simp only [middle,spread,mem_insert,mem_singleton] at hzm hz'
  omega

end Erdos272.Diagram
