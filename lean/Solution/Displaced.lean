import Solution.ShiftPair

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d c e : ℕ} {S T : Row} {D : Finset Pair}

lemma displaced (hh : h ∈ Icc 1 n) (hd : 0 < d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hi : SameStep (Omits F h) d)
    (hr : S ∈ Omits F h) (hb : Band d S) (he : h%d≠first S%d)
    (hst : erdos_272.answer n < #F) : False := by
  let G := Omits F h
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hu : ∀ T ∈ G, T ⊆ Icc 1 n := fun _ hT ↦ board_sub hf _ (omit_sub _ _ hT)
  have h2 : ∀ T ∈ G, 2 ≤ #T := fun _ hT ↦ strict_minimum hn hf hst _ (omit_sub _ _ hT)
  have hg : Meets G := meets_sub hm (omit_sub _ _)
  obtain ⟨c,hc,hc',hshift⟩ := shift_exists _ _ hd he
  let E := (shells G d).image (pay h d c)
  have hsize : #E = #(shells G d) := card_image_iff.mpr (pay_inj hg h2 hu h d c)
  have hed : ∀ p ∈ E, p ∈ edges (outside n h) ∧ blocked h d p := by
    intro p hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨ht',htb⟩ := shell_in ht
    have hgap := gap_shell hg h2 ht
    have h1 := (mem_Icc.mp (hu T ht' (first_mem htb.1))).1
    have h3 := (mem_Icc.mp (hu T ht' (last_mem htb.1))).2
    have h4 : (first T+d)%d=first S%d := by
      rw [Nat.add_mod_right]
      exact compare hg ht' hr htb hb (first_mem htb.1) (first_mem hb.1)
    have h5 : (last T-d)%d=first S%d := by
      rw [← Nat.add_mod_right (last T-d) d,Nat.sub_add_cancel (by omega : d ≤ last T)]
      exact compare hg ht' hr htb hb (last_mem htb.1) (first_mem hb.1)
    have hx := good_move hc hc' (by omega) (by omega : first T+d+d ≤ n) (hshift _ h4)
    have hy := good_move hc hc' (by omega) (by omega : last T-d+d ≤ n) (hshift _ h5)
    exact ⟨mem_edges.mpr ⟨hx.1,hy.1,move_lt (by omega) hgap⟩,hx.2,hy.2⟩
  have ho : Across (longRows F h) h d := by
    intro T ht
    obtain ⟨x,hx⟩ := hm T (long_sub _ _ ht) S (omit_sub _ _ hr)
    exact ⟨x,(mem_inter.mp hx).1,fun h1 ↦ he (h1.symm.trans
      (hb.2.1 _ (mem_inter.mp hx).2 _ (first_mem hb.1)))⟩
  have ha := displaced_cost hh hf ho (D:=E) (fun _ hp ↦ (hed _ hp).2)
  have ht := exterior hh hf (D:=E) (fun _ hp ↦ (hed _ hp).1)
  have hc : #(longRows F h) + #(shells G d) ≤ (n-1).choose 2+(n-1)/4 := by omega
  have hk := bound_shells hh hd hf hm hi ⟨_,hr⟩ hc
  rw [positive_rounding n hn] at hst
  omega

end Erdos272.Lanes
