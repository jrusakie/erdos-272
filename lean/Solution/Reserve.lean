import Solution.CutCount
import Solution.OmitterRank
import Solution.Rooted

namespace Erdos272.Intervals
open Finset
open scoped Classical

noncomputable def reserved (F : Family) := (drop F).image ends

variable {F : Family} {n h : ℕ} {S : Row}

lemma dropped {G : Family} (hs : S ∈ drop G) : S ∈ G ∧ Ordinary S := by
  obtain ⟨ht,_,_,he⟩ := mem_filter.mp hs
  exact ⟨ht,he.1⟩

lemma reserved_size (A : Family) : #(reserved A) = #(drop A) := by
  apply card_image_iff.mpr
  exact fun _ hs _ ht ↦ equal_of_ends (dropped hs).2 (dropped ht).2

lemma reserved_edges (hf : IsArithInterSet n F) :
    reserved (Omits F h) ⊆ edges (outside n h) := by
  intro p hp
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
  obtain ⟨ht,T,_,ho,ho',hl,hr⟩ := mem_filter.mp hs
  have hn := ordinary_pos ho
  have ht' := omit_outside hf ht
  exact mem_edges.mpr ⟨ht' (first_mem hn),ht' (last_mem hn),
    hl.trans_le (((site_bounds (first_mem (ordinary_pos ho'))).2).trans hr.le)⟩

lemma common_mark (hm : Meets F)
    (hR : ∃ T ∈ Omits F h, Ordinary T ∧ h < first T) :
    ∃ c, h < c ∧ (∀ S ∈ longRows F h, ∃ y ∈ S, c ≤ y) ∧
      ∀ T ∈ Omits F h, Ordinary T → first T ≤ c ∧ c ≤ last T := by
  let I := (Omits F h).filter Ordinary
  obtain ⟨R,hr,ho,hhr⟩ := hR
  have hr' : R ∈ I := mem_filter.mpr ⟨hr,ho⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image I first ⟨R,hr'⟩
  have haf := omit_sub F h (mem_filter.mp ha).1
  refine ⟨first A,hhr.trans_le (hmax R hr'),?_,?_⟩
  · intro S hs
    obtain ⟨y,hy⟩ := hm S (long_sub _ _ hs) A haf
    exact ⟨y,(mem_inter.mp hy).1,(site_bounds (mem_inter.mp hy).2).1⟩
  · intro T ht hot
    obtain ⟨y,hy⟩ := hm T (omit_sub F h ht) A haf
    exact ⟨hmax T (mem_filter.mpr ⟨ht,hot⟩),(site_bounds (mem_inter.mp hy).2).1.trans
      (site_bounds (mem_inter.mp hy).1).2⟩

lemma cut_exists (hf : IsArithInterSet n F) (hm : Meets F)
    (hR : ∃ T ∈ Omits F h, Ordinary T ∧ h < first T) :
    ∃ c, Star.Cut (longRows F h) (reserved (Omits F h)) h c := by
  obtain ⟨c,hc,hr,hmark⟩ := common_mark hm hR
  refine ⟨c,hc,hr,?_,?_⟩
  · intro p hp
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨ham,T,ht,hoa,hot,hl,hr⟩ := mem_filter.mp ha
    obtain ⟨hl',hr'⟩ := hmark T ht hot
    have hh : h ∉ A := (mem_filter.mp ham).2
    have he : h < first A := by
      by_contra! hle
      have hh' : h ∈ Icc (first A) (last A) := mem_Icc.mpr ⟨hle,by omega⟩
      exact hh ((regular hoa).symm ▸ hh')
    exact ⟨he,hl.trans_le hl',hr'.trans_lt hr⟩
  · intro p hp S hs _
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨ham,T,ht,hoa,_,hl,hr⟩ := mem_filter.mp ha
    have hsf := long_sub _ _ hs
    obtain ⟨z,hz⟩ := hm S hsf T (omit_sub _ _ ht)
    obtain ⟨hzs,hzt⟩ := mem_inter.mp hz
    refine ⟨⟨z,hzs,hl.trans_le (site_bounds hzt).1,(site_bounds hzt).2.trans_lt hr⟩,?_⟩
    have hn : S ≠ A := fun he ↦ (mem_filter.mp ham).2 (he ▸ long_center _ _ _ hs)
    change Good (S ∩ Icc (first A) (last A))
    rw [← regular hoa]
    exact hf.2 hsf (omit_sub _ _ ham) hn

lemma exterior_cost (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hR : ∃ T ∈ Omits F h, Ordinary T ∧ h < first T) :
    #(longRows F h) + #(drop (Omits F h)) ≤ (n-1).choose 2 := by
  obtain ⟨c,hc⟩ := cut_exists hf hm hR
  let D := reserved (Omits F h)
  let H := longRows F h
  have hb : #H ≤ #(Star.budget H h D) :=
    Star.cut_bound (legal_sub hf (long_sub _ _)) (long_center F h) hc (long_size F h)
  have he : Star.budget H h D ⊆ edges (outside n h) \ D := by
    rintro ⟨i,j⟩ hp
    obtain ⟨ht,hi,hj,hn⟩ := mem_filter.mp hp
    obtain ⟨S,hs,hh⟩ := mem_biUnion.mp ht
    obtain ⟨ix,jx,hij⟩ := mem_edges.mp hh
    have hsu := mem_powerset.mp (hf.1 (long_sub _ _ hs))
    exact mem_sdiff.mpr ⟨mem_edges.mpr ⟨mem_erase.mpr ⟨hi,hsu ix⟩,
      mem_erase.mpr ⟨hj,hsu jx⟩,hij⟩,hn⟩
  have hcard := hb.trans (card_le_card he)
  have hd : D ⊆ edges (outside n h) := reserved_edges hf
  have hs := card_sdiff_add_card_eq_card hd
  have hx := edge_card (outside n h)
  rw [outside_card hh] at hx
  rw [← reserved_size]
  exact ((Nat.add_le_add_right hcard _).trans hs.le).trans hx

lemma rank_cost (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hi : IntervalMeets (Omits F h)) :
    #(Omits F h) + #(leaves n h F) ≤ n + #(drop (Omits F h)) := by
  have he := omitter_rank (meets_sub hm (omit_sub F h)) hi
    (fun _ hs ↦ omit_outside hf hs) (fun _ hs ↦ all_leaves (n:=n) hm hs) (filter_subset _ _)
  have hn : 1 ≤ n := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  rw [outside_card hh,Nat.sub_add_cancel hn] at he
  exact he

theorem right_bound (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hi : IntervalMeets (Omits F h))
    (hR : ∃ T ∈ Omits F h, Ordinary T ∧ h < first T) :
    #F ≤ n.choose 2 + 1 := by
  have hp := root_partition hf hm (show (Omits F h).Nonempty from
    hR.elim (fun t ht ↦ ⟨t,ht.1⟩))
  have hr := rank_cost hh hf hm hi
  have hb := exterior_cost hh hf hm hR
  have hn : 1 ≤ n := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have he : n.choose 2 = (n-1).choose 2 + (n-1) := by
    have := Nat.choose_succ_succ (n-1) 1
    rw [show (n-1).succ = n by omega,Nat.choose_one_right,Nat.add_comm (n-1) (Nat.choose (n-1) 2)] at this
    exact this
  omega

end Erdos272.Intervals
