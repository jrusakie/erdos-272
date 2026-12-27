import Solution.SharedLine

namespace Erdos272
open Finset
open scoped Classical

variable {F G : Family} {n p x y : ℕ}

def pairRows (F : Family) := F.filter fun S ↦ #S = 2
noncomputable def crooked (F : Family) := F.filter fun S ↦ ¬ Good S

theorem upper_seven (hn : 1 ≤ n) (hu : n ≤ 7) (hf : IsArithInterSet n F) :
    #F ≤ erdos_272.answer n := by
  let G := F.erase (Icc 1 n)
  by_cases h : n ≤ 6
  · apply six_rows_upper hn hf
    intro S hs
    have hc := card_le_card (mem_powerset.mp (hf.1 hs))
    rw [Nat.card_Icc] at hc
    omega
  apply after_few_deletions hn hf (erase_subset (Icc 1 n) F)
  · have hsub : F \ G ⊆ ({Icc 1 n} : Family) := by
      intro S hs
      obtain ⟨hs',hn'⟩ := mem_sdiff.mp hs
      exact mem_singleton.mpr (by_contra fun he ↦ hn' (mem_erase.mpr ⟨he,hs'⟩))
    exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
  · have hs : ∀ S ∈ G, #S ≤ 6 := by
      intro S hs
      obtain ⟨hne,hs'⟩ := mem_erase.mp hs
      have hc := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp (hf.1 hs')) hne)
      rw [Nat.card_Icc] at hc
      omega
    intro S hS T hT hn'
    by_contra! h6
    have hx := eq_of_subset_of_card_le inter_subset_left (le_trans (hs _ hS) h6)
    have hy := eq_of_subset_of_card_le inter_subset_right (le_trans (hs _ hT) h6)
    exact hn' (hx.symm.trans hy)

theorem exact_seven (hn : 1 ≤ n) (hu : n ≤ 7) :
    maxArithInterCard n = erdos_272.answer n :=
  le_antisymm ((max_le_iff _ _).mpr (fun _ hf ↦ upper_seven hn hu hf)) (lower_bound _ hn)

namespace Stock

lemma incident (hf : F ⊆ (Icc 1 n).powerset) (hp : p ∈ Icc 1 n)
    (hc : Centered (pairRows F) p) : #(pairRows F) ≤ n-1 := by
  have he : pairRows F ⊆ spokes (outside n p) p := by
    intro S hS
    obtain ⟨hs,h2⟩ := mem_filter.mp hS
    have hh := hc S hS
    have h1 : #(S.erase p) = 1 := by rw [card_erase_of_mem hh,h2]
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have hmem : x ∈ S.erase p := hx.symm ▸ mem_singleton_self _
    obtain ⟨hx',hs'⟩ := mem_erase.mp hmem
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨hx',mem_powerset.mp (hf hs) hs'⟩,by
      change insert p {x} = S
      rw [← hx,insert_erase hh]⟩
  exact (card_le_card he).trans_eq (spokes_card hp)

lemma other_leaf {S : Row} (hm : Meets F) (ha : ({x,y} : Row) ∈ F) (hs : S ∈ pairRows F)
    (hn : x ∉ S) : ∃ z, x ≠ z ∧ y ≠ z ∧ S = {y,z} := by
  obtain ⟨hS,h2⟩ := mem_filter.mp hs
  obtain ⟨a,ha⟩ := hm S hS _ ha
  obtain ⟨ha',ha''⟩ := mem_inter.mp ha
  have hy : y ∈ S := by
    rcases mem_insert.mp ha'' with e|e
    · exact (hn (e ▸ ha')).elim
    exact mem_singleton.mp e ▸ ha'
  have h1 : #(S.erase y) = 1 := by rw [card_erase_of_mem hy,h2]
  obtain ⟨z,hz⟩ := card_eq_one.mp h1
  obtain ⟨hne,hz'⟩ := mem_erase.mp (show z ∈ S.erase y from hz.symm ▸ mem_singleton_self _)
  exact ⟨z,fun e ↦ hn (e.symm ▸ hz'),hne.symm,by rw [← hz,insert_erase hy]⟩

lemma pair_fork (hm : Meets F) (ha : ({x,y} : Row) ∈ F)
    (hx : ¬ Centered (pairRows F) x) (hy : ¬ Centered (pairRows F) y) :
    #(pairRows F) ≤ 3 := by
  unfold Centered at hx hy
  push Not at hx hy
  obtain ⟨B,hB,hx⟩ := hx
  obtain ⟨C,hC,hy⟩ := hy
  obtain ⟨z,hxz,hyz,rfl⟩ := other_leaf hm ha hB hx
  obtain ⟨u,hyu,_,rfl⟩ := other_leaf hm (show ({y,x} : Row) ∈ F by rwa [pair_comm]) hC hy
  have hu : u=z := by
    obtain ⟨t,ht⟩ := hm _ (mem_filter.mp hB).1 _ (mem_filter.mp hC).1
    simp only [mem_insert,mem_singleton,mem_inter] at ht hx hy
    omega
  subst u
  have hsub : pairRows F ⊆ ({{x,y},{x,z},{y,z}} : Family) := by
    intro S hS
    have hs := (mem_filter.mp hS).1
    by_cases h : x ∈ S
    · obtain ⟨t,ht⟩ := hm S hs _ (mem_filter.mp hB).1
      obtain ⟨ht',ht''⟩ := mem_inter.mp ht
      have hne : x ≠ t := fun e ↦ hx (e.symm ▸ ht'')
      have he := eq_of_subset_of_card_le (insert_subset h (singleton_subset_iff.mpr ht'))
        (by rw [(mem_filter.mp hS).2]; simp [hne])
      rw [← he]
      simp only [mem_insert,mem_singleton] at ht'' ⊢
      rcases ht'' with rfl|rfl <;> simp
    · obtain ⟨u,hu,_,rfl⟩ := other_leaf hm ha hS h
      obtain ⟨t,ht⟩ := hm _ hs _ (mem_filter.mp hC).1
      simp only [mem_inter,mem_insert,mem_singleton] at ht h
      have : u=z := by omega
      simp [this]
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))

theorem pairs_count (hn : 4 ≤ n) (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F) :
    #(pairRows F) ≤ n-1 := by
  rcases (pairRows F).eq_empty_or_nonempty with h|⟨A,hA⟩
  · simp [h]
  obtain ⟨ha,h2⟩ := mem_filter.mp hA
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h2
  have hu := mem_powerset.mp (hf ha)
  by_cases hx : Centered (pairRows F) x
  · exact incident hf (hu (mem_insert_self _ _)) hx
  by_cases hy : Centered (pairRows F) y
  · exact incident hf (hu (mem_insert_of_mem (mem_singleton_self _))) hy
  exact (pair_fork hm ha hx hy).trans (by omega)

end Stock

theorem strict_minimum (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : ∀ S ∈ F, 2 ≤ #S := by
  intro S hs
  have hm := strict_meets hn hf hst
  have hc := card_pos.mpr (meets_pos hm hs)
  by_contra! h
  obtain ⟨p,hp⟩ := card_eq_one.mp (show #S = 1 by omega)
  apply strict_no_center hn hf hst p
  intro T ht
  obtain ⟨x,hx⟩ := hm S hs T ht
  rw [hp,mem_inter,mem_singleton] at hx
  exact hx.1 ▸ hx.2

theorem strict_stock (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    erdos_272.answer n < #(crooked F) + Stock.stock (n-1) + (n-1) := by
  have h4 : 4 ≤ n := by
    by_contra! h
    exact hst.not_ge (upper_seven hn (by omega) hf)
  have he : F ⊆ crooked F ∪ Stock.longAP F ∪ pairRows F := by
    intro S hs
    have := strict_minimum hn hf hst S hs
    simp only [crooked,Stock.longAP,pairRows,mem_union,mem_filter,hs,true_and]
    by_cases h : Good S
    · simp [h]
      omega
    · simp [h]
  have hm := strict_meets hn hf hst
  exact hst.trans_le ((card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add_left (Stock.longAP_count hf.1 hm) _)) (Stock.pairs_count h4 hf.1 hm))))

theorem genuine_upper (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hg : ∀ S ∈ F, Good S) : #F ≤ erdos_272.answer n := by
  by_contra! hst
  have hc : crooked F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    exact (mem_filter.mp hs).2 (hg S (mem_filter.mp hs).1)
  have hs := strict_stock hn hf hst
  rw [hc,card_empty,zero_add,positive_rounding n hn] at hs
  have ht := Stock.stock_bound (n-1)
  rw [Nat.sub_add_cancel hn] at ht
  exact hs.not_ge ht

theorem strict_crooked (hn : 9 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    29*(n-1)^2 + 5184 < 576*#(crooked F) + 1488*(n-1) := by
  have hs := strict_stock (by omega) hf hst
  rw [positive_rounding n (by omega)] at hs
  have hu := Stock.stock_uniform (n-1) (by omega)
  have ht : 2*n.choose 2 = (n-1)^2 + (n-1) := by
    linarith only [twice_pairs n,show n-1+1 = n by omega,
      congrArg (· ^ 2) (show n-1+1 = n by omega)]
  linarith only [hs,hu,ht,Nat.zero_le ((n-1)/4)]

end Erdos272
