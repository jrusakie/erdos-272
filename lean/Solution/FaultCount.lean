import Solution.Rare

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D P : Finset Pair}

def high (F : Family) (h : ℕ) := (longRows F h).filter (fun S ↦ 4 ≤ #S)
noncomputable def straight (F : Family) (h : ℕ) := (high F h).filter Good
noncomputable def bill (F : Family) (h : ℕ) :=
  (crooked (high F h)).biUnion fun S ↦ faults S h (reserved (Omits F h))
noncomputable def freePairs (h e : ℕ) (P : Finset Pair) := P.filter fun p ↦ ¬ blocked h e p
noncomputable def usable (F : Family) (h e : ℕ) :=
  freePairs h e ((shadow (straight F h)).filter (allowed h (reserved (Omits F h))))

lemma high_sub (F : Family) (h : ℕ) : high F h ⊆ longRows F h := filter_subset _ _
lemma straight_sub (F : Family) (h : ℕ) : straight F h ⊆ high F h := filter_subset _ _
lemma high_size (hs : S ∈ high F h) : 4 ≤ #S := (mem_filter.mp hs).2
lemma straight_good (hs : S ∈ straight F h) : Good S := (mem_filter.mp hs).2
lemma bill_sub (hf : IsArithInterSet n F) : bill F h ⊆ unused n h F := by
  intro p hp
  obtain ⟨S,hs,hp⟩ := mem_biUnion.mp hp
  have hh := crooked_sub _ hs
  exact faults_unused hf (high_sub _ _ hh) (high_size hh) hp

lemma off_site (hm : Meets F) (he : Branch F h e) (hs : S ∈ high F h) :
    ∃ z ∈ S, z % e ≠ h % e := by
  by_cases h0 : e=0
  · have hh := long_center _ _ _ (high_sub _ _ hs)
    have hpos : (S.erase h).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hh];have := high_size hs;omega)
    obtain ⟨z,hz⟩ := hpos
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    exact ⟨z,hz,by simpa [h0] using hne⟩
  exact disjoint_off (he.2.1 h0) hm (long_sub _ _ (high_sub _ _ hs))

lemma row_bill (hf : IsArithInterSet n F) (hm : Meets F) (he : Branch F h e)
    (hc : protectedCut (longRows F h) D h) (hs : S ∈ crooked (high F h)) :
    6 ≤ #(faults S h D) + 4*#(freePairs h e (faults S h D)) + #((faults S h D) ∩ rare n h) := by
  obtain ⟨hs',hg⟩ := mem_filter.mp hs
  have ht := high_sub _ _ hs'
  have hb := board_sub hf _ (long_sub _ _ ht)
  have hh := long_center _ _ _ ht
  obtain ⟨p,hp,hp'⟩ := off_fault hc ht hb hh hg (off_site hm he hs')
  have h1 := card_pos.mpr (show (freePairs h e (faults S h D)).Nonempty from
    ⟨p,mem_filter.mpr ⟨hp,hp'⟩⟩)
  have h2 := card_pos.mpr (show (faults S h D).Nonempty from ⟨p,hp⟩)
  by_cases hn : #(faults S h D) ≤ 1
  · obtain ⟨p,hp,hp'⟩ := sole_rare hc ht hb hh hg (high_size hs') hn
    have := card_pos.mpr (show ((faults S h D) ∩ rare n h).Nonempty from
      ⟨p,mem_inter.mpr ⟨hp,hp'⟩⟩)
    omega
  · omega

lemma sum_faults (hf : IsArithInterSet n F) (h : ℕ) (D : Finset Pair)
    (f : Row → Finset Pair) (hsub : ∀ S, f S ⊆ faults S h D) :
    ∑ S ∈ crooked (high F h), #(f S) = #((crooked (high F h)).biUnion f) := by
  symm
  apply card_biUnion
  refine pairwiseDisjoint_iff.mpr ?_
  rintro S hs T ht ⟨p,hp⟩
  obtain ⟨hp1,hp2⟩ := mem_inter.mp hp
  exact exclusive hf (high_sub _ _ (crooked_sub _ hs)) (high_sub _ _ (crooked_sub _ ht))
    (hsub S hp1) (mem_filter.mp (hsub T hp2)).1

theorem bill_cost (hf : IsArithInterSet n F) (hm : Meets F) (he : Branch F h e)
    (ho : Oriented F h) :
    6*#(crooked (high F h)) ≤ #(bill F h) + 4*#(freePairs h e (bill F h)) + #(rare n h) := by
  let D := reserved (Omits F h)
  let H := crooked (high F h)
  let f := fun S ↦ faults S h D
  have hu := sum_le_sum (s:=H) (fun S hS ↦ row_bill hf hm he (protected_of hf hm ho) hS)
  rw [sum_const,smul_eq_mul,mul_comm _ 6,sum_add_distrib,sum_add_distrib,← mul_sum] at hu
  have h1 := sum_faults hf h D f (fun _ ↦ Subset.rfl)
  have h2 := sum_faults hf h D (fun S ↦ freePairs h e (f S)) (fun _ ↦ filter_subset _ _)
  have h3 := sum_faults hf h D (fun S ↦ f S ∩ rare n h) (fun _ ↦ inter_subset_left)
  have heq : freePairs h e (bill F h) = H.biUnion (fun S ↦ freePairs h e (f S)) := by
    unfold freePairs bill
    rw [filter_biUnion]
  have h4 : H.biUnion (fun S ↦ f S ∩ rare n h) ⊆ rare n h := by
    intro p hp
    obtain ⟨_,_,hp⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp hp).2
  rw [heq]
  apply hu.trans
  exact Nat.add_le_add (Nat.add_le_add h1.le (Nat.mul_le_mul_left _ h2.le))
    (h3.le.trans (card_le_card h4))

end Erdos272.Scale
