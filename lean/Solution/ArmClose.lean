import Solution.ArmPattern
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star
open scoped Classical

variable {F H K : Family} {h v t x y z n b u w d : ℕ} {S T E : Row}

lemma make_room (hf : IsArithInterSet n F) (hr : Rail n h x y v t F H)
    (hu : E ⊆ outside n h) (he : 2+b ≤ #E) (ha : ∀ S ∈ H, ∀ z ∈ E, z ∉ S) :
    Lane n h x y v t b F H := by
  refine ⟨hr,outside n h \ E,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hu
    rw [outside_card hr.ends.board] at this
    omega
  · exact fun S hS z hz ↦ mem_sdiff.mpr ⟨omit_outside hf (hr.sub hS) hz,
      fun h ↦ ha S hS z h hz⟩

lemma Threat.front (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hx : Anchors n h (h-2*d) (h+d) v t) :
    Lane n h (h-2*d) (h+d) v t #(inner F h d) F (heads F h d) := by
  have hr : Rail n h (h-2*d) (h+d) v t F (heads F h d) :=
    ⟨hx,filter_subset _ _,fun _ hs ↦ (ha.inc hf hm hd hs).1,
      fun _ hs ↦ (ha.inc hf hm hd hs).2.1⟩
  obtain ⟨hl,hu⟩ := ha.toArms.bounds hf
  rcases (inner F h d).eq_empty_or_nonempty with h0|hne
  · refine make_room hf hr (E:={h-d,h+2*d}) ?_ ?_ ?_
    · simp [subset_iff,outside];omega
    · simp [h0,show h-d ≠ h+2*d by omega]
    · intro S hS
      simpa using (ha.inc hf hm hd hS).2.2
  obtain ⟨T,ht⟩ := hne
  have he := ha.larger hf hm hd ht
  have := he.bounds hf
  refine make_room hf hr (E:={h-d,h+2*d,h-2*(2*d)}) ?_ ?_ ?_
  · simp [subset_iff,outside];omega
  · have hh := ha.unique hf hm hd
    simp [show h-d ≠ h+2*d by omega,show h-d ≠ h-2*(2*d) by omega,
      show h+2*d ≠ h-2*(2*d) by omega]
    omega
  · intro S hS
    obtain ⟨_,_,h1,h2⟩ := ha.inc hf hm hd hS
    simp [h1,h2,ha.extra_left hf hm hd he hS]

lemma Threat.back (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hx : Anchors n h (h-d) (h+2*d) v t) :
    Lane n h (h-d) (h+2*d) v t #(inner F h d) F (tails F h d) := by
  have hr : Rail n h (h-d) (h+2*d) v t F (tails F h d) :=
    ⟨hx,filter_subset _ _,fun _ hs ↦ (ha.dec hf hm hd hs).1,
      fun _ hs ↦ (ha.dec hf hm hd hs).2.1⟩
  obtain ⟨hl,hu⟩ := ha.toArms.bounds hf
  rcases (inner F h d).eq_empty_or_nonempty with h0|hne
  · refine make_room hf hr (E:={h-2*d,h+d}) ?_ ?_ ?_
    · simp [subset_iff,outside];omega
    · simp [h0,show h-2*d ≠ h+d by omega]
    · intro S hS
      simpa using (ha.dec hf hm hd hS).2.2
  obtain ⟨T,ht⟩ := hne
  have he := ha.larger hf hm hd ht
  have := he.bounds hf
  refine make_room hf hr (E:={h-2*d,h+d,h+2*(2*d)}) ?_ ?_ ?_
  · simp [subset_iff,outside];omega
  · have hh := ha.unique hf hm hd
    simp [show h-2*d ≠ h+d by omega,show h-2*d ≠ h+2*(2*d) by omega,
      show d ≠ 2*(2*d) by omega]
    omega
  · intro S hS
    obtain ⟨_,_,h1,h2⟩ := ha.dec hf hm hd hS
    simp [h1,h2,ha.extra_right hf hm hd he hS]

theorem no_threat (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F)
    (hd : 0 < d) : ¬ Threat F h d := by
  intro ha
  obtain ⟨hl,hu⟩ := ha.toArms.bounds hf
  have hn : 1 ≤ n := by omega
  have hm := strict_meets hn hf hst
  have ho : (Omits F h).Nonempty := by
    by_contra he
    apply strict_no_center hn hf hst h
    intro S hs
    exact by_contra (fun hn ↦ he ⟨S,mem_filter.mpr ⟨hs,hn⟩⟩)
  obtain ⟨v,t,hv⟩ := thirds hd
  obtain ⟨hx,hy,hneq⟩ := anchors_of hd hl hu hv
  have hp : System n h (h-2*d) (h+d) (h-d) (h+2*d) v t #(inner F h d)
      F (heads F h d) (tails F h d) := by
    refine ⟨ha.front hf hm hd hx,ha.back hf hm hd hy,?_,fun _ hs ↦ (ha.inc hf hm hd hs).2.2,
      fun _ hs ↦ (ha.dec hf hm hd hs).2.2,ha.partition hf hm hd,ha.unique hf hm hd⟩
    exact disjoint_left.mpr fun _ h1 h2 ↦ hneq
      ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  exact hp.impossible hf hm hst ho

end Erdos272.Forks

