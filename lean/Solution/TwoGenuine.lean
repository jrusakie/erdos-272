import Solution.SupportTwo

namespace Erdos272
open Finset Lanes
open scoped Classical
variable {F H : Family} {h n x y g t d : ℕ} {S T : Row}

namespace Cross
noncomputable def rail (F : Family) (h d : ℕ) := (goodRows F h).filter (Band d)

lemma Dual.aligned_band (c : Dual n h x y F) :
    ∃ d ∈ steps F h (y-x), x%d=h%d ∧ ∃ S ∈ goodRows F h, Band d S := by
  obtain ⟨d,hd,he⟩ := c.aligned
  obtain ⟨S,hs⟩ := (mem_filter.mp hd).2
  obtain ⟨_,_,h2,_⟩ := c.touch hs
  obtain ⟨hs,a,ha⟩ := mem_filter.mp hs
  exact ⟨d,hd,he,S,hs,(congrArg (Band d) ha).mpr
    (run_band _ _ (mem_Icc.mp (mem_filter.mp hd).1).1 (by omega))⟩

lemma Dual.makeRail (c : Dual n h x y F) (hd : 0 < d) (he : x%d=h%d)
    (hs : S ∈ goodRows F h) (hb : Band d S) :
    ∃ z g t, RailSet n h z g d t F (rail F h d) := by
  obtain ⟨z,hz,g,hg,hw,ha⟩ := Wu.consecutive c.pair
  have ht := all_leaves (n:=n) c.meet (mem_filter.mp hs).1
  have hdv : d ∣ g := by
    have := (Nat.modEq_iff_dvd' (show z ≤ z+g by omega)).mp (hb.2.1 _ (ht hz) _ (ht hw))
    rwa [Nat.add_sub_cancel_left] at this
  obtain ⟨t,hgt⟩ := hdv
  exact ⟨z,g,t,⟨c.board,c.legal,c.strict,hz,hw,by omega⟩,ha,hd,hgt,
    he.symm.trans (hb.2.1 _ (ht c.left) _ (ht hz)),filter_subset _ _,fun _ hu ↦ (mem_filter.mp hu).2,
    S,mem_filter.mpr ⟨hs,hb⟩⟩

theorem Dual.odd_left (c : Dual n h x y F) (hd : ¬2 ∣ d) (he : x%d=h%d)
    (hs : S ∈ goodRows F h) (hb : Band d S) :
    (n-1)/4 < #(goodRows F h \ rail F h d) := by
  obtain ⟨_,_,_,ha⟩ := c.makeRail (by omega) he hs hb
  exact ha.odd hd

theorem Dual.two_genuine (c : Dual n h x y F) :
    ∃ d ∈ steps F h (y-x), x%d=h%d ∧ ∃ e ∈ steps F h (y-x), e ≠ d := by
  obtain ⟨d,hd,he,S,hs,hb⟩ := c.aligned_band
  obtain ⟨_,_,_,ha⟩ := c.makeRail (mem_Icc.mp (mem_filter.mp hd).1).1 he hs hb
  obtain ⟨T,ht⟩ := ha.other
  obtain ⟨ht,hno⟩ := mem_sdiff.mp ht
  obtain ⟨e,he',hr⟩ := mem_biUnion.mp (c.cover ht)
  obtain ⟨_,_,h2,_⟩ := c.touch hr
  obtain ⟨_,a,heq⟩ := mem_filter.mp hr
  have hh : Band e T := (congrArg (Band e) heq).mpr
    (run_band _ _ (mem_Icc.mp (mem_filter.mp he').1).1 (by omega))
  exact ⟨d,hd,he,e,he',fun eq ↦ hno (mem_filter.mpr ⟨ht,eq ▸ hh⟩)⟩

end Cross

theorem single_genuine_upper (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hp : 2 ≤ #(leaves n h F)) (d : ℕ)
    (hi : ∀ S ∈ Omits F h, Good S → Band d S) : #F ≤ erdos_272.answer n := by
  by_contra! hst
  obtain ⟨x,hx,g,hg,hy,_⟩ := Wu.consecutive hp
  have c : Cross.Dual n h x (x+g) F := ⟨hh,hf,hst,hx,hy,by omega⟩
  obtain ⟨e,he,ha,S,hs,hb⟩ := c.aligned_band
  have hs' := (mem_filter.mp hs).1
  have hd := hi S hs' (mem_filter.mp hs).2
  have hd0 : 0 < d := by
    have ht := all_leaves (n:=n) c.meet hs'
    have hc := hd.2.1 _ (ht hx) _ (ht hy)
    by_contra! hu
    rw [show d=0 by omega,Nat.mod_zero,Nat.mod_zero] at hc
    omega
  have hde : d=e := by
    have ht := all_leaves (n:=n) c.meet hs'
    have hu := (mem_Icc.mp (mem_filter.mp he).1).1
    have hv (r s : ℕ) (h1 : Band r S) (h2 : Band s S) (hr : 0 < r) (_ht' : 0 < s) : s ≤ r := by
      have hh := (Nat.modEq_iff_dvd' (show x ≤ x+g by omega)).mp (h1.2.1 _ (ht hx) _ (ht hy))
      rw [Nat.add_sub_cancel_left] at hh
      have hl := Nat.le_of_dvd hg hh
      have he := h1.2.2 _ (ht hx) _ (ht hy) (x+r) (by omega) (by omega) (by simp)
      have hdv := (Nat.modEq_iff_dvd' (Nat.le_add_right x r)).mp (h2.2.1 _ (ht hx) _ he)
      rw [Nat.add_sub_cancel_left] at hdv
      exact Nat.le_of_dvd hr hdv
    exact le_antisymm (hv e d hb hd hu hd0) (hv d e hd hb hd0 hu)
  obtain ⟨_,_,_,hz⟩ := c.makeRail hd0 (hde.symm ▸ ha) hs hd
  obtain ⟨T,hT⟩ := hz.other
  obtain ⟨hT,hn⟩ := mem_sdiff.mp hT
  exact hn (mem_filter.mpr ⟨hT,hi T (mem_filter.mp hT).1 (mem_filter.mp hT).2⟩)

end Erdos272
