import Solution.RareTotal
import Solution.Separated
import Solution.StrictBill
import Solution.Account

namespace Erdos272.Balance
open Finset Intervals Erdos272.Star Scale Claims
open scoped Classical
variable {F H : Family} {n h x y z d c : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}
variable {P Q : ℕ → Prop}

theorem bill_double (hf : IsArithInterSet n F) (hm : Meets F) (ho : Oriented F h) :
    2*#(crooked (high F h)) ≤ #(bill F h)+exceptionCount (h-1) (n-h) := by
  let G := crooked (high F h)
  let f := fun S ↦ faults S h (reserved (Omits F h))
  have hr : ∀ S ∈ G, 2 ≤ #(f S) + #(f S ∩ limited n h) := by
    intro S hs
    by_cases hn : #(f S) ≤ 1
    · have ht := crooked_sub _ hs
      have ha := high_sub _ _ ht
      obtain ⟨p,hp,hp'⟩ := sole_limited (protected_of hf hm ho) ha
        (board_sub hf _ (long_sub _ _ ha)) (long_center _ _ _ ha)
        (crooked_rows _ _ hs) (high_size ht) hn
      have h1 : 0 < #(f S) := card_pos.mpr ⟨p,hp⟩
      have h2 : 0 < #(f S ∩ limited n h) := card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,hp'⟩⟩
      omega
    omega
  have he := sum_le_sum hr
  rw [sum_const,smul_eq_mul,Nat.mul_comm _ 2,sum_add_distrib] at he
  have h1 := sum_faults hf h (reserved (Omits F h)) f (fun _ ↦ Subset.rfl)
  have h2 := sum_faults hf h (reserved (Omits F h)) (fun S ↦ f S ∩ limited n h)
    (fun _ _ hp ↦ (mem_inter.mp hp).1)
  have h3 : G.biUnion (fun S ↦ f S ∩ limited n h) ⊆ limited n h := by
    intro p hp
    obtain ⟨S,_,he⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp he).2
  exact he.trans (Nat.add_le_add h1.le (h2.le.trans ((card_le_card h3).trans (limited_size n h))))

lemma ask_unreserved (hf : IsArithInterSet n F) (hm : Meets F) (ho : Oriented F h)
    (hc : Test (longRows F h) h P) (he : Test (longRows F h) h Q)
    (hs : S ∈ crooked (high F h)) :
    ∃ p ∈ faults S h (reserved (Omits F h)), P (pitch h p) ∧ Q (pitch h p) := by
  have ht := high_sub _ _ (crooked_sub _ hs)
  have hh := long_center _ _ _ ht
  have hu : ∃ p ∈ faults S h ∅, P (pitch h p) ∧ Q (pitch h p) := by
    by_cases hv : feasible h S
    · obtain ⟨p,hp,hf'⟩ := supported_fault (board_sub hf _ (long_sub _ _ ht))
        hh (crooked_rows _ _ hs) hv
      have hg := grant_iff.mpr ⟨S,ht,hf'⟩
      exact ⟨_,hp,test_grants hc hg,test_grants he hg⟩
    exact test_fault hc he hh ht (long_size _ _ _ ht) hv
  obtain ⟨⟨x,y⟩,hp,h1,h2⟩ := hu
  obtain ⟨hedge,⟨hx,hy,_⟩,hn⟩ := mem_filter.mp hp
  by_cases hq : (x,y) ∈ reserved (Omits F h)
  · rcases protected_of hf hm ho with h0|⟨c,hu⟩
    · simp [h0] at hq
    obtain ⟨z,_,hz,hp'⟩ := last_fault hu ht hq hedge hn
    have hzy := (mem_edges.mp (mem_filter.mp hp').1).2.2
    have hxy := (mem_edges.mp hedge).2.2
    have hdiv : pitch h (z,y) ∣ pitch h (x,y) := by
      have h3 : z ≡ h [MOD pitch h (z,y)] := residue_iff.mpr (Nat.gcd_dvd_left _ _)
      have h4 : y ≡ h [MOD pitch h (z,y)] := residue_iff.mpr (Nat.gcd_dvd_right _ _)
      have h5 := (Nat.modEq_iff_dvd' hzy.le).mp (h3.trans h4.symm)
      have h6 := (Nat.modEq_iff_dvd' hxy.le).mpr (h5.trans hz)
      exact Nat.dvd_gcd (residue_iff.mp (h6.trans h4)) (residue_iff.mp h4)
    exact ⟨_,hp',hc.down hdiv h1,he.down hdiv h2⟩
  exact ⟨_,mem_filter.mpr ⟨hedge,⟨hx,hy,hq⟩,hn⟩,h1,h2⟩

lemma bill_first (hf : IsArithInterSet n F) (hm : Meets F) (ho : Oriented F h)
    (hc : Test (longRows F h) h P) (he : Test (longRows F h) h Q) :
    #(crooked (high F h)) ≤ #(bill F h \ forbidden n h P Q) := by
  choose! f hfault hpq using (fun S (hs : S ∈ crooked (high F h)) ↦ ask_unreserved hf hm ho hc he hs)
  refine card_le_card_of_injOn f ?_ ?_
  · intro S hs
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hs,hfault _ hs⟩,fun ht ↦ (mem_filter.mp ht).2 (hpq _ hs)⟩
  · intro S hs T ht heq
    exact exclusive hf (high_sub _ _ (crooked_sub _ hs)) (high_sub _ _ (crooked_sub _ ht))
      (hfault _ hs) (heq.symm ▸ (mem_filter.mp (hfault _ ht)).1)

end Erdos272.Balance
