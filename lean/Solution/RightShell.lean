import Solution.BandRank
import Solution.FlexibleCut

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d c : ℕ} {S T : Row} {D : Finset Pair}

lemma shell_in (hs : S ∈ shells H d) : S ∈ H ∧ Band d S :=
  ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1⟩

lemma distinct_ends (hm : Meets H) (d : ℕ) :
    #((shells H d).image ends) = #(shells H d) := by
  apply card_image_iff.mpr
  intro S hs T ht he
  obtain ⟨hu,hb⟩ := shell_in hs
  obtain ⟨hv,hc⟩ := shell_in ht
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  exact Subset.antisymm (into hm hv hu hc hb hl.ge hr.le) (into hm hu hv hb hc hl.le hr.ge)

lemma shell_edges (hf : IsArithInterSet n F) :
    (shells (Omits F h) d).image ends ⊆ edges (outside n h) := by
  intro p hp
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
  obtain ⟨hu,hb,T,_,hc,hl,hr⟩ := mem_filter.mp hs
  have he := omit_outside hf hu
  exact mem_edges.mpr ⟨he (first_mem hb.1),he (last_mem hb.1),
    hl.trans_le ((site_bounds (first_mem hc.1)).2.trans hr.le)⟩

lemma last_step (hg : Good S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hl : x < z) (hr : z < y) : ∃ t ∈ S, x < t ∧ t < y ∧ y-t ∣ y-x := by
  obtain ⟨d,hD⟩ := descending hg hy
  obtain ⟨i,hi,_⟩ := hD x hx (by omega)
  obtain ⟨j,hj,hp⟩ := hD z hz hr.le
  have hj' : 1 ≤ j := by by_contra! h;rw [show j=0 by omega,mul_zero] at hj;omega
  have hd : 0 < d := by by_contra! h;rw [show d=0 by omega,zero_mul] at hj;omega
  have hw := hp 1 hj'
  rw [mul_one] at hw
  have hle : d ≤ d*j := by simpa using Nat.mul_le_mul_left d hj'
  refine ⟨y-d,hw,by omega,by omega,?_⟩
  rw [show y-(y-d)=d by omega]
  exact ⟨i,by omega⟩

lemma right_all (hm : Meets F) (hr : S ∈ Omits F h)
    (hb : Band d S) (hl : h < first S) (he : h%d=first S%d)
    (ht : T ∈ Omits F h) (hc : Band d T) : h < first T := by
  have hg := meets_sub hm (omit_sub F h)
  obtain ⟨u,hu⟩ := hg S hr T ht
  have hu1 := (site_bounds (mem_inter.mp hu).1).1
  have hu2 := (site_bounds (mem_inter.mp hu).2).2
  have he' := compare hg hr ht hb hc (first_mem hb.1) (first_mem hc.1)
  exact lt_of_not_ge (fun hle ↦ (mem_filter.mp ht).2
    (hc.2.2 _ (first_mem hc.1) _ (last_mem hc.1) h hle (by omega) (he.trans he')))

lemma shell_cut (hf : IsArithInterSet n F) (hm : Meets F)
    (hr : S ∈ Omits F h) (hb : Band d S) (hl : h < first S) (he : h%d=first S%d) :
    ∃ c, ContactCut F ((shells (Omits F h) d).image ends) h c := by
  have hg := meets_sub hm (omit_sub F h)
  obtain ⟨A,ha,hmax⟩ := exists_max_image F first ⟨S,omit_sub F h hr⟩
  have hmax' : ∀ T ∈ F, first A ≤ last T := by
    intro T ht
    obtain ⟨x,hx⟩ := hm A ha T ht
    exact (site_bounds (mem_inter.mp hx).1).1.trans (site_bounds (mem_inter.mp hx).2).2
  refine ⟨first A,hl.trans_le (hmax _ (omit_sub _ _ hr)),?_,?_,?_⟩
  · intro R hR
    have hu := long_sub _ _ hR
    exact ⟨_,last_mem (meets_pos hm hu),hmax' _ hu⟩
  · intro p hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hc,W,hw,_,h1,h2⟩ := mem_filter.mp ht
    have hW := omit_sub _ _ hw
    exact ⟨right_all hm hr hb hl he hu hc,h1.trans_le (hmax _ hW),(hmax' _ hW).trans_lt h2⟩
  · intro p hp R hR hed
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hc,W,hw,hw',h1,h2⟩ := mem_filter.mp ht
    obtain ⟨hx,hy,_⟩ := mem_edges.mp hed
    have hRf := long_sub _ _ hR
    have hn : R ≠ T := fun hrt ↦ (mem_filter.mp hu).2 (hrt ▸ long_center _ _ _ hR)
    obtain ⟨z,hz⟩ := hm R hRf W (omit_sub _ _ hw)
    obtain ⟨hzR,hzW⟩ := mem_inter.mp hz
    have hzT := into hg hu hw hc hw' h1.le h2.le hzW
    obtain ⟨t,ht',he'⟩ := last_step (hf.2 hRf (omit_sub _ _ hu) hn)
      (mem_inter.mpr ⟨hx,first_mem hc.1⟩) (mem_inter.mpr ⟨hy,last_mem hc.1⟩)
      (mem_inter.mpr ⟨hzR,hzT⟩) (h1.trans_le (site_bounds hzW).1)
      ((site_bounds hzW).2.trans_lt h2)
    exact ⟨t,(mem_inter.mp ht').1,he'⟩

lemma exterior (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (he : D ⊆ edges (outside n h)) :
    #(budget (longRows F h) h D) + #D ≤ (n-1).choose 2 := by
  have hu : budget (longRows F h) h D ⊆ edges (outside n h) \ D := by
    rintro ⟨i,j⟩ hp
    obtain ⟨ht,hi,hj,hn⟩ := mem_filter.mp hp
    obtain ⟨R,hs,hh⟩ := mem_biUnion.mp ht
    obtain ⟨hx,hy,hl⟩ := mem_edges.mp hh
    have hb := board_sub hf _ (long_sub _ _ hs)
    exact mem_sdiff.mpr ⟨mem_edges.mpr ⟨mem_erase.mpr ⟨hi,hb hx⟩,
      mem_erase.mpr ⟨hj,hb hy⟩,hl⟩,hn⟩
  exact (Nat.add_le_add_right (card_le_card hu) _).trans
    ((card_sdiff_add_card_eq_card he).le.trans ((edge_card _).trans (by rw [outside_card hh])))

lemma bound_shells (hh : h ∈ Icc 1 n) (hd : 0 < d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hi : SameStep (Omits F h) d) (ho : (Omits F h).Nonempty)
    {k : ℕ} (ht : #(longRows F h) + #(shells (Omits F h) d) ≤ (n-1).choose 2+k) :
    #F ≤ n.choose 2 + 1 + k := by
  have ha := band_rank hh hd hf hm hi
  have hb := root_partition hf hm ho
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have he : n.choose 2 = (n-1).choose 2 + (n-1) := by
    have h1 := Nat.choose_succ_succ (n-1) 1
    rw [show (n-1).succ = n by omega,Nat.choose_one_right,Nat.add_comm (n-1) (Nat.choose (n-1) 2)] at h1
    exact h1
  omega

theorem right_shell (hh : h ∈ Icc 1 n) (hd : 0 < d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hi : SameStep (Omits F h) d)
    (hr : S ∈ Omits F h) (hb : Band d S) (hl : h < first S) (he : h%d=first S%d) :
    #F ≤ n.choose 2 + 1 := by
  obtain ⟨c,hc⟩ := shell_cut hf hm hr hb hl he
  have h1 := flexible_cost hf hc
  have h2 := exterior hh hf (shell_edges (h:=h) (d:=d) hf)
  rw [distinct_ends (meets_sub hm (omit_sub _ _))] at h2
  exact bound_shells hh hd hf hm hi ⟨_,hr⟩ (k:=0) (by omega)

end Erdos272.Lanes
