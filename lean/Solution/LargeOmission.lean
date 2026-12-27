import Solution.LeafCost

/- A sharpened version of the very large omitter calculation of
   O'Keefe, combined here with the interval-omitter reduction. -/
namespace Erdos272
open Finset
open scoped Classical

variable {F : Family} {n h k s : ℕ}

theorem middle_edge_upper (hf : IsArithInterSet n F)
    (hh : h ∈ Icc 1 n) (hk : n ≤ 2*k) (hs : ∀ S ∈ Omits F h, k < #S)
    (hd : #(offMiddle (Omits F h) k) ≤ (n-1)/4) :
    #F ≤ erdos_272.answer n := by
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  by_contra! hst
  have h8 : 8 ≤ n := by by_contra! hu;exact hst.not_ge (upper_seven hn (by omega) hf)
  have hm := strict_meets hn hf hst
  have ho : (Omits F h).Nonempty := by
    obtain ⟨S,hs,_,_,hhS,_⟩ := paired_omitters hf hst h hh
    exact ⟨S,mem_filter.mpr ⟨hs,hhS⟩⟩
  let D := offMiddle (Omits F h) k
  let H := F \ D
  have hD : D ⊆ Omits F h := filter_subset _ _
  have hF := card_sdiff_add_card_eq_card (hD.trans (omit_sub F h))
  have hg := legal_sub hf (show H ⊆ F from sdiff_subset)
  have he : Omits H h = Omits F h \ D := by
    ext S
    simp only [Omits,H,mem_sdiff,mem_filter]
    tauto
  have hhs : Omits H h ⊆ Omits F h := he.symm ▸ sdiff_subset
  have hmark : ∀ S ∈ Omits H h, k ∈ S ∧ k+1 ∈ S := by
    intro S hS
    have hu := mem_sdiff.mp (he ▸ hS : S ∈ Omits F h \ D)
    exact by_contra fun hx ↦ hu.2 (mem_filter.mpr ⟨hu.1,hx⟩)
  have hmid : IntervalMeets (Omits H h) := by
    intro S hS T hT hn'
    exact ordinary_of_adjacent (hg.2 (omit_sub _ _ hS) (omit_sub _ _ hT) hn')
      (mem_inter.mpr ⟨(hmark _ hS).1,(hmark _ hT).1⟩)
      (mem_inter.mpr ⟨(hmark _ hS).2,(hmark _ hT).2⟩)
  change #H + #D = #F at hF
  change #D ≤ (n-1)/4 at hd
  have ht := positive_rounding n hn
  by_cases hI : ∃ T ∈ Omits H h, Ordinary T
  · have hb := Intervals.interval_present hh hg (by omega) hmid hI
    omega
  push Not at hI
  have hl := root_omitters hh hf hm ho hst
  by_cases hp : 2 ≤ #(leaves n h F)
  · have all : crooked (Omits F h) = Omits F h := by
      apply Subset.antisymm (crooked_sub _)
      intro S hS
      refine mem_filter.mpr ⟨hS,?_⟩
      intro hgood
      have hb := board_sub hf _ (omit_sub F h hS)
      have hs' := hs S hS
      have hkeep : S ∈ Omits H h := by
        rw [he]
        exact mem_sdiff.mpr ⟨hS,fun h ↦ (mem_filter.mp h).2 (good_middle hk hb hgood hs')⟩
      have := sparse_progression hb hgood (hI S hkeep)
      omega
    have hu := leaves_avoiders hf hm hh hp
    rw [all] at hu
    omega
  have hb := no_interval_retained (legal_sub hg (omit_sub H h)) hh hk
    (fun _ hS ↦ hs _ (hhs hS)) (fun _ hS ↦ omit_outside hg hS) hmark hI
  have hu := card_sdiff_add_card_eq_card hD
  rw [← he] at hu
  omega

theorem large_omission_upper (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hk : n ≤ 2*k) (hks : k < s) (hs : ∀ S ∈ Omits F h, s ≤ #S)
    (hc : 3*n*(n-1-k) < ((n-1)/4+1)*(3*s-(n+2))*(s-k)) :
    #F ≤ erdos_272.answer n :=
  middle_edge_upper hf hh hk (fun S hS ↦ hks.trans_le (hs S hS))
    (off_middle_bound hf hh hk hks.le hs hc)

/-- Uniform sufficient threshold for the shortest omitter. -/
theorem half_plus_twelve (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hs : ∀ S ∈ Omits F h, (n+1)/2+12 ≤ #S) :
    #F ≤ erdos_272.answer n := by
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  let k := (n+1)/2
  have hk : n ≤ 2*k := by unfold k;omega
  apply large_omission_upper hf hh hk (by omega : k < (n+1)/2+12) hs
  change 3*n*(n-1-k) < ((n-1)/4+1)*(3*(k+12)-(n+2))*(k+12-k)
  rw [Nat.add_sub_cancel_left]
  have h1 : 3*n ≤ ((n-1)/4+1)*12 := by omega
  have h2 : n-1-k < 3*(k+12)-(n+2) := by omega
  have hu := Nat.mul_le_mul_right (3*(k+12)-(n+2)) h1
  have hv := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < 3*n)
  linarith only [hu,hv]

end Erdos272
