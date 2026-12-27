import Solution.BillBox

namespace Erdos272.Balance
open Finset Intervals Erdos272.Star Scale Claims Lanes
open scoped Classical
variable {F H : Family} {n h x y z d c a b u i j r s : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}
variable {P Q : ℕ → Prop}

noncomputable def pot (F : Family) (h : ℕ) (P Q : ℕ → Prop) (d : ℕ) :=
  (supportFund F h P Q).filter fun p ↦ pitch h p = d

lemma sum_pot (F : Family) (n h : ℕ) (P Q : ℕ → Prop) :
    (∑ d ∈ segment n, #(pot F h P Q d)) ≤ #(supportFund F h P Q) := by
  have hd : (segment n : Set ℕ).PairwiseDisjoint (pot F h P Q) := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro i _ j _ ⟨p,hp⟩
    obtain ⟨hi,hj⟩ := mem_inter.mp hp
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset_iff_forall_subset.mpr fun _ _ ↦ filter_subset _ _)

lemma pot_mem (hP : Test (longRows F h) h P) (hQ : Test (longRows F h) h Q)
    (hd : 0 < d) (hne : (cells n h (centerAP F h) d).Nonempty) :
    earnings (centerAP F h) (reserved (Omits F h)) h d ⊆ pot F h P Q d := by
  obtain ⟨⟨l,k⟩,hp⟩ := hne
  obtain ⟨hl,_,_,hs⟩ := (mem_cells hd).mp hp
  have hL := cap_sub _ _ hs
  obtain ⟨x,hx,_,hx'⟩ := hP.contact _ hL
  obtain ⟨y,hy,_,hy'⟩ := hQ.contact _ hL
  intro p hp
  obtain ⟨he,h1,h2,hn⟩ := mem_filter.mp hp
  obtain ⟨hv,ht⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h1,h2⟩,?_⟩,hn⟩,ht⟩
  rw [ht]
  exact ⟨hP.down (grid_dvd hl hx) hx',hQ.down (grid_dvd hl hy) hy'⟩

lemma cap_cover (hf : IsArithInterSet n F)
    (hs : H ⊆ centerAP F h) :
    #H ≤ ∑ d ∈ segment n, #(cells n h H d) := by
  have hh := hs.trans (cap_sub _ _)
  apply all_cells (e:=0) (fun _ ht ↦ board_sub hf _ (long_sub _ _ (hh ht)))
    (fun _ ht ↦ (mem_filter.mp (hs ht)).2) (fun _ ht ↦ long_center _ _ _ (hh ht))
  intro S ht
  have hu := long_size _ _ _ (hh ht)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(S.erase h) by
    rw [card_erase_of_mem (long_center _ _ _ (hh ht))]
    omega)
  exact ⟨x,(mem_erase.mp hx).2,by simpa using (mem_erase.mp hx).1⟩

lemma st_sub (F : Family) (h : ℕ) : straight F h ⊆ centerAP F h :=
  fun _ hs ↦ mem_filter.mpr ⟨high_sub _ _ (straight_sub _ _ hs),straight_good hs⟩

lemma full_charge (hh : h ∈ Icc 1 n) (hc : Cut (longRows F h) (reserved (Omits F h)) h c)
    (hP : Test (longRows F h) h P) (hQ : Test (longRows F h) h Q)
    (hd : 0 < d) (hcst : Control a b ((h-1)/d) ((n-h)/d) r) :
    (a+b)*#(cells n h (centerAP F h) d) + a*#(cells n h (straight F h) d) ≤
      (a+b)*#(pot F h P Q d) + r := by
  let D := cells n h (centerAP F h) d
  let l := leftSize D
  let k := rightSize D
  rcases D.eq_empty_or_nonempty with h0|hne
  · have he : cells n h (straight F h) d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j⟩ hp
      obtain ⟨hl,hr,ht,hs⟩ := (mem_cells hd).mp hp
      have hu : (i,j) ∈ D := (mem_cells hd).mpr ⟨hl,hr,ht,st_sub _ _ hs⟩
      exact notMem_empty _ (h0 ▸ hu)
    change (a+b)*#D+_ ≤ _
    simp [he,h0]
  obtain ⟨u,hu,hu'⟩ := cut_at hc.right hd
  have ha := reach_cell (n:=n) hc (cap_sub _ _) hd hu (long_size _ _)
  have he : ∀ p ∈ D, u < p.2 := fun _ hp ↦ (ha _ hp).1
  have h1 := (cut_revenue n hc (cap_sub _ _) hd hu hu' he).trans (card_le_card (pot_mem hP hQ hd hne))
  have h2 := supply_extend ha
  have h3 := card_le_card (straight_plot hd he)
  have h4 : u < k := by
    obtain ⟨p,hp⟩ := hne
    exact (he _ hp).trans_le (le_sup (f:=Prod.snd) hp)
  obtain ⟨hl,hk⟩ := cells_bound (H:=centerAP F h) hh hd
  have h5 := hcst l hl k hk u h4
  rw [premium,Nat.sub_le_iff_le_add,output] at h5
  unfold k l D at *
  linarith only [Nat.mul_le_mul_left (a+b) h1,Nat.mul_le_mul_left (a+b) h2,Nat.mul_le_mul_left a h3,h5]

end Erdos272.Balance
