import Solution.Omitted

namespace Erdos272
open Finset

def Covers (F : Family) (U : Row) : Prop := ∀ S ∈ F, (S ∩ U).Nonempty
def Short (F : Family) : Prop := ∀ S ∈ F, #S ≤ 3
def shortRows (F : Family) := F.filter fun S ↦ #S ≤ 3
def bigRows (F : Family) := F.filter fun S ↦ 4 ≤ #S

variable {F : Family} {n h i k : ℕ} {S T : Row}

lemma through_cover (hc : Covers F S) (hk : ∀ i ∈ S, #(Through F i) ≤ k) :
    #F ≤ #S * k := by
  have hn : F ⊆ S.biUnion (Through F) := by
    intro A ha
    obtain ⟨x,hx⟩ := hc A ha
    obtain ⟨hx',hx''⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,hx'',mem_filter.mpr ⟨ha,hx'⟩⟩
  refine (card_le_card hn).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum hk

lemma covers_avoiders (hm : Meets F) (hs : S ∈ Omits F h) :
    Covers (Through F h) S :=
  fun T ht ↦ hm T (mem_filter.mp ht).1 S (omit_sub F h hs)

lemma two_short_at_avoider (hm : Meets F) (hf' : Short F) (hi : i ≠ h)
    (hc : ¬ Covers F {h,i}) : #(Through (Through F h) i) ≤ 3 := by
  unfold Covers at hc
  push Not at hc
  obtain ⟨A,ha,hA⟩ := hc
  have hhA : h ∉ A := fun he ↦ not_nonempty_iff_eq_empty.mpr hA ⟨h,mem_inter.mpr ⟨he,mem_insert_self _ _⟩⟩
  have hiA : i ∉ A := fun he ↦ not_nonempty_iff_eq_empty.mpr hA ⟨i,mem_inter.mpr ⟨he,mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have hsub : Through (Through F h) i ⊆ A.image (fun z ↦ ({h,i,z} : Row)) := by
    intro R hr
    obtain ⟨hs,hiR⟩ := mem_filter.mp hr
    obtain ⟨hr',hhR⟩ := mem_filter.mp hs
    obtain ⟨z,hz⟩ := hm A ha R hr'
    obtain ⟨hzA,hzR⟩ := mem_inter.mp hz
    refine mem_image.mpr ⟨z,hzA,eq_of_subset_of_card_le
      (insert_subset hhR (insert_subset hiR (singleton_subset_iff.mpr hzR))) ?_⟩
    have hh : h ≠ z := fun e ↦ hhA (e.symm ▸ hzA)
    have hii : i ≠ z := fun e ↦ hiA (e.symm ▸ hzA)
    simpa [hi.symm,hh,hii] using hf' R hr'
  exact (card_le_card hsub).trans (card_image_le.trans (hf' A ha))

lemma short_avoider_count (hn : 3 ≤ n) (hf : IsArithInterSet n F)
    (hf' : Short F) (hs : S ∈ Omits F h) :
    #(Through F h) ≤ 3*(n-2) := by
  have hs' := omit_sub F h hs
  have hsub := mem_powerset.mp (hf.1 hs')
  have hc := holes_of_avoider (n:=n) hs
    (show Icc 1 n \ S ⊆ Icc 1 n from sdiff_subset) sdiff_disjoint
  have hh := card_le_card hc
  rw [card_powersetCard,card_sdiff_of_subset hsub,Nat.card_Icc] at hh
  have hL : (n-3).choose 2 ≤ #(holes n h F) := by
    have := hf' S hs'
    exact (Nat.choose_le_choose 2 (show n-3 ≤ n+1-1-#S by omega)).trans hh
  have he : Through F h = shortThrough F h := by
    ext x
    simp only [Through,shortThrough,mem_filter]
    exact ⟨fun h ↦ ⟨h.1,h.2,hf' _ h.1⟩,fun h ↦ ⟨h.1,h.2.1⟩⟩
  rw [he]
  have hb := short_cost hf (h:=h) ⟨S,hs⟩
  have hz : n.choose 2 = (n-3).choose 2 + 3*(n-2) := by
    have hm := congrArg (· ^ 2) (show n-3+3 = n by omega)
    have ht : n-2+2 = n := by omega
    linarith only [hm,ht,show n-3+3 = n by omega,twice_pairs n,twice_pairs (n-3)]
  omega

lemma limited_short (hn : 3 ≤ n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hf' : Short F) (hnc : ¬ ∃ h ∈ Icc 1 n, Centered F h) :
    #F ≤ max 27 (6*(n-2)) := by
  have ha : ∀ h, (Omits F h).Nonempty := by
    intro h
    by_contra ht
    have hc : Centered F h := by
      intro A hh
      by_contra hx
      exact ht ⟨A,mem_filter.mpr ⟨hh,hx⟩⟩
    rcases F.eq_empty_or_nonempty with h0|hne
    · exact hnc ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by simp [Centered,h0]⟩
    obtain ⟨S,hs⟩ := hne
    exact hnc ⟨h,mem_powerset.mp (hf.1 hs) (hc S hs),hc⟩
  by_cases he : ∃ U : Row, #U ≤ 2 ∧ Covers F U
  · obtain ⟨U,hu,hc⟩ := he
    have hq : ∀ i ∈ U, #(Through F i) ≤ 3*(n-2) := by
      intro i _
      obtain ⟨S,hs⟩ := ha i
      exact short_avoider_count hn hf hf' hs
    apply (through_cover hc hq).trans
    apply le_max_of_le_right
    calc
      _ ≤ 2*(3*(n-2)) := Nat.mul_le_mul_right _ hu
      _ = _ := by ring
  obtain ⟨S,hs⟩ := ha 1
  have hs' := omit_sub F 1 hs
  have hq : ∀ i ∈ S, #(Through F i) ≤ 9 := by
    intro i _
    obtain ⟨A,hA⟩ := ha i
    have hk : ∀ j ∈ A, #(Through (Through F i) j) ≤ 3 := by
      intro j hj
      have hji : j ≠ i := fun e ↦ (mem_filter.mp hA).2 (e ▸ hj)
      exact two_short_at_avoider hm hf' hji (fun hc ↦ he ⟨{i,j},by simp [hji.symm],hc⟩)
    exact (through_cover (covers_avoiders hm hA) hk).trans
      (Nat.mul_le_mul_right 3 (hf' A (omit_sub F _ hA)))
  apply le_max_of_le_left
  exact (through_cover (show Covers F S from fun _ ht ↦ hm _ ht _ hs') hq).trans
    (Nat.mul_le_mul_right 9 (hf' S hs'))

theorem short_dichotomy (hn : 3 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    (n/2)^2 / 4 + (n+3)/4 < #(bigRows F) ∨
    (#(shortRows F) ≤ max 27 (6*(n-2)) ∧ #(bigRows F) +
      max 27 (6*(n-2)) > erdos_272.answer n) := by
  have h2 : 2 ≤ #F := by rw [positive_rounding n (by omega)] at hst; omega
  by_cases hh : ∃ h ∈ Icc 1 n, Centered (shortRows F) h
  · obtain ⟨h,hh,hc⟩ := hh
    left
    apply (counter_budget hh hf hst).trans_le
    have hd : Disjoint (Omits F h) (bulkThrough F h) :=
      disjoint_left.mpr fun _ hs ht ↦ (mem_filter.mp hs).2 (mem_filter.mp ht).2.1
    rw [← card_union_of_disjoint hd]
    apply card_le_card
    intro S hs
    rcases mem_union.mp hs with hs|hs
    · obtain ⟨ht,hn⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨ht,by
        by_contra! hsmall
        exact hn (hc _ (mem_filter.mpr ⟨ht,by omega⟩))⟩
    · obtain ⟨ht,_,hsize⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨ht,hsize⟩
  · right
    have hsub : shortRows F ⊆ F := filter_subset _ _
    have hs := limited_short hn (legal_sub hf hsub) (meets_sub (legal_meets hf h2) hsub)
      (fun _ hx ↦ (mem_filter.mp hx).2) hh
    have hb : #F ≤ #(bigRows F)+#(shortRows F) := by
      refine (card_le_card (show F ⊆ bigRows F ∪ shortRows F from ?_)).trans (card_union_le _ _)
      intro S h
      simp only [bigRows,shortRows,mem_union,mem_filter,h,true_and]
      omega
    exact ⟨hs,by omega⟩

lemma short_arithmetic (hn : 13 ≤ n) :
    max 27 (6*(n-2)) + (n/2)^2/4 ≤ n.choose 2 := by
  have h : max 27 (6*(n-2)) = 6*(n-2) := by omega
  have hz : (n/2)^2/4 * 16 ≤ n^2 := by
    have h1 := Nat.pow_le_pow_left (show 2*(n/2) ≤ n by omega) 2
    have h2 : (n/2)^2/4 * 4 ≤ (n/2)^2 := by omega
    linarith only [h1,h2]
  rw [h]
  nlinarith only [hz,twice_pairs n,show n-2+2 = n by omega,hn,Nat.mul_le_mul hn hn,
    congrArg (· ^ 2) (show n-13+13 = n by omega),show n-13+13 = n by omega,
    Nat.zero_le ((n-13)^2)]

theorem many_large (hn : 13 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : (n/2)^2 / 4 + (n+3)/4 < #(bigRows F) := by
  rcases short_dichotomy (by omega : 3 ≤ n) hf hst with h|⟨_,h⟩
  · exact h
  · have := short_arithmetic hn
    unfold erdos_272.answer at h
    omega

end Erdos272
