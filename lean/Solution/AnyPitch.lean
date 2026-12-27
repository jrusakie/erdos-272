import Solution.BandMirror

namespace Erdos272
open Finset Intervals Lanes
open scoped Classical

variable {F : Family} {n h x y d : ℕ} {S T : Row}

/-- The omitting members need not be progressions themselves. Singletons
    are intervals at every pitch, and a two-site trace must have gap d. -/
theorem one_pitch_upper (hh : h ∈ Icc 1 n) (hd : 0 < d) (hf : IsArithInterSet n F)
    (hi : SameStep (Omits F h) d) : #F ≤ erdos_272.answer n := by
  by_contra! hst
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hm := strict_meets hn hf hst
  have ho : (Omits F h).Nonempty := by
    by_contra he
    apply strict_no_center hn hf hst h
    intro S hs
    exact by_contra (fun hn ↦ he ⟨S,mem_filter.mpr ⟨hs,hn⟩⟩)
  rcases (shells (Omits F h) d).eq_empty_or_nonempty with h0|hne
  · have hb := band_rank hh hd hf hm hi
    rw [h0,card_empty] at hb
    have := root_omitters hh hf hm ho hst
    omega
  obtain ⟨S,hS⟩ := hne
  obtain ⟨hr,hb⟩ := shell_in hS
  by_cases he : h%d=first S%d
  · have hnot := (mem_filter.mp hr).2
    have hbound : #F ≤ n.choose 2 + 1 := by
      by_cases hl : h < first S
      · exact right_shell hh hd hf hm hi hr hb hl he
      have hr' : last S < h := lt_of_not_ge (fun hu ↦ hnot
        (hb.2.2 _ (first_mem hb.1) _ (last_mem hb.1) h (le_of_not_gt hl) hu he))
      exact left_shell hh hd hf hm hi hr hb hr' he
    rw [positive_rounding n hn] at hst
    omega
  exact displaced hh hd hf hm hi hr hb he hst

lemma run_band (a k : ℕ) (hd : 0 < d) (hk : 0 < k) : Band d (Check.runs a d k) := by
  have hc : ∀ i ∈ Check.runs a d k, i%d=a%d := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    simp [Nat.add_mul_mod_self_left]
  refine ⟨good_nonempty (Diagram.run_good _ hd hk),
    fun _ hx _ hy ↦ (hc _ hx).trans (hc _ hy).symm,?_⟩
  intro i hi j hj z hl hr hz
  exact (Check.segment_iff hd hi hj hl hr).mpr ((Nat.modEq_iff_dvd' hl).mp hz.symm)

/-- In a strict family, for each site there must be two omitting
    intersections which cannot be intervals at a common pitch. -/
theorem distinct_pitches (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) :
    ∃ S ∈ Omits F h, ∃ T ∈ Omits F h, S ≠ T ∧
    ∃ U ∈ Omits F h, ∃ V ∈ Omits F h, U ≠ V ∧
    ∃ d e, 0 < d ∧ 0 < e ∧ d ≠ e ∧ Band d (S ∩ T) ∧ Band e (U ∩ V) ∧
      2 ≤ #(S ∩ T) ∧ 2 ≤ #(U ∩ V) := by
  have find (d : ℕ) (hd : 0 < d) :
      ∃ S ∈ Omits F h, ∃ T ∈ Omits F h, S ≠ T ∧
      ∃ e, 0 < e ∧ d ≠ e ∧ Band e (S ∩ T) ∧ 2 ≤ #(S ∩ T) := by
    have hn : ¬ SameStep (Omits F h) d := fun hi ↦ hst.not_ge (one_pitch_upper hh hd hf hi)
    unfold SameStep at hn
    push Not at hn
    obtain ⟨S,hs,T,ht,hne,hb⟩ := hn
    have hg := hf.2 (omit_sub _ _ hs) (omit_sub _ _ ht) hne
    have hl : 2 ≤ #(S ∩ T) := by
      by_contra! hc
      have := card_pos.mpr (good_nonempty hg)
      obtain ⟨x,hx⟩ := card_eq_one.mp (show #(S ∩ T)=1 by omega)
      apply hb
      rw [hx]
      refine ⟨singleton_nonempty _,?_,?_⟩
      · simp
      · simp only [mem_singleton];intros;omega
    obtain ⟨a,e,he,hq⟩ := Check.run_set hl hg
    have hb' : Band e (S ∩ T) := (congrArg (Band e) hq).mpr (run_band _ _ he (by omega))
    exact ⟨S,hs,T,ht,hne,e,he,fun eq ↦ hb (eq ▸ hb'),hb',hl⟩
  obtain ⟨S,hs,T,ht,hne,d,hd,_,h1,h2⟩ := find 1 (by decide)
  obtain ⟨U,hu,V,hv,hne',e,he,hde,h3,h4⟩ := find d hd
  exact ⟨S,hs,T,ht,hne,U,hu,V,hv,hne',d,e,hd,he,hde,h1,h3,h2,h4⟩

end Erdos272
