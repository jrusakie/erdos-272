import Solution.FaultBins

namespace Erdos272.Faults
open Finset Intervals Erdos272.Star Scale Balance
open scoped Classical
variable {F H : Family} {n h x y z d k t : ℕ} {S : Row} {D : Finset Pair}

noncomputable def big (F : Family) (h : ℕ) :=
  (crooked (longRows F h)).filter fun S ↦ 5 ≤ #S
noncomputable def small (F : Family) (h : ℕ) :=
  (crooked (longRows F h)).filter fun S ↦ #S ≤ 4

lemma bin_nonempty (hc : protectedCut H D h) (hs : S ∈ H) (hb : S ⊆ Icc 1 n)
    (hh : h ∈ S) (hg : ¬ Good S) (hl : 5 ≤ #S) (hu : #(faults S h D) ≤ 2) :
    0 < #(faults S h ∅ ∩ bins n h) := by
  have hp : (S.erase h).Nonempty := card_pos.mp (by rw [card_erase_of_mem hh];omega)
  obtain ⟨x,hx,hmin⟩ := exists_min_image (S.erase h) (Nat.dist h) hp
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  have ha : Few H S h x (Nat.dist h x) D :=
    ⟨hc,hs,hh,(mem_Icc.mp (hb hh)).1,hl,hu,hx,hne,rfl,
      fun z hz hn ↦ hmin z (mem_erase.mpr ⟨hn,hz⟩)⟩
  obtain ⟨y,hy,_,hd,hp⟩ := ha.find_fault hb hg
  exact card_pos.mpr ⟨_,mem_inter.mpr ⟨hp,cover (hb hh) (hb hx) hne (hb hy) hd⟩⟩

lemma row_triple (hf : IsArithInterSet n F) (hc : protectedCut (longRows F h) D h)
    (hs : S ∈ big F h) :
    3 ≤ #(faults S h D) + #(faults S h D ∩ limited n h) + #(faults S h ∅ ∩ bins n h) := by
  obtain ⟨hs,hl⟩ := mem_filter.mp hs
  obtain ⟨ht,hg⟩ := mem_filter.mp hs
  have hb := board_sub hf _ (long_sub _ _ ht)
  have hh := long_center _ _ _ ht
  by_cases hu : #(faults S h D) ≤ 2
  · have := bin_nonempty hc ht hb hh hg hl hu
    by_cases hn : #(faults S h D) ≤ 1
    · obtain ⟨p,hp,hp'⟩ := sole_limited hc ht hb hh hg (by omega) hn
      have h1 := card_pos.mpr (show (faults S h D).Nonempty from ⟨_,hp⟩)
      have h2 := card_pos.mpr (show (faults S h D ∩ limited n h).Nonempty from
        ⟨_,mem_inter.mpr ⟨hp,hp'⟩⟩)
      omega
    omega
  omega

lemma sum_big (hf : IsArithInterSet n F) (h : ℕ) (D : Finset Pair) (f : Row → Finset Pair)
    (hs : ∀ S, f S ⊆ faults S h D) :
    ∑ S ∈ big F h, #(f S) = #((big F h).biUnion f) := by
  symm
  apply card_biUnion
  refine pairwiseDisjoint_iff.mpr ?_
  rintro S hS T hT ⟨p,hp⟩
  obtain ⟨hp1,hp2⟩ := mem_inter.mp hp
  exact exclusive hf (crooked_sub _ (mem_filter.mp hS).1) (crooked_sub _ (mem_filter.mp hT).1)
    (hs S hp1) (mem_filter.mp (hs T hp2)).1

lemma sum_extra (hf : IsArithInterSet n F) (h : ℕ) (D E : Finset Pair) :
    ∑ S ∈ big F h, #(faults S h D ∩ E) ≤ #E := by
  rw [sum_big hf h D _ (fun _ ↦ inter_subset_left)]
  apply card_le_card
  intro p hp
  obtain ⟨S,_,he⟩ := mem_biUnion.mp hp
  exact (mem_inter.mp he).2

theorem bill_triple (hf : IsArithInterSet n F) (hm : Meets F) (ho : Oriented F h)
    (hh : h ∈ Icc 1 n) :
    3*#(big F h) ≤ #(bill F h)+9*n+4*Gaps.harmonic n n := by
  let D := reserved (Omits F h)
  have he := sum_le_sum (s:=big F h) (fun _ hs ↦ row_triple hf (protected_of hf hm ho) hs)
  rw [sum_const,smul_eq_mul,Nat.mul_comm _ 3,sum_add_distrib,sum_add_distrib] at he
  have h1 : ∑ S ∈ big F h, #(faults S h D) ≤ #(bill F h) := by
    rw [sum_big hf h D _ (fun _ ↦ Subset.rfl)]
    apply card_le_card
    intro p hp
    obtain ⟨S,hs,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hs,hl⟩ := mem_filter.mp hs
    obtain ⟨ht,hg⟩ := mem_filter.mp hs
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by omega⟩,hg⟩,hp⟩
  have h2 := (sum_extra hf h D (limited n h)).trans (limited_size n h)
  have h3 := (sum_extra hf h ∅ (bins n h)).trans (bins_size n h)
  apply he.trans
  apply (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
  obtain ⟨_,_⟩ := mem_Icc.mp hh
  unfold exceptionCount
  omega

end Erdos272.Faults

