import Solution.Intervals

namespace Erdos272
open Finset
variable {n h : ℕ} {S T : Row} {F : Family}

lemma ordinary_of_adjacent (hg : Good S) {x : ℕ} (hx : x ∈ S) (hx' : x+1 ∈ S) :
    Ordinary S := by
  obtain ⟨d,hp⟩ := Star.good_paths hg (Subset.refl _) hx
  have hd : d = 1 := by
    have hu := Star.nearest (show x+1 ≠ x by omega) (S := S)
      (by intro z _ hz; unfold Nat.dist; omega) (hp _ hx')
    unfold Nat.dist at hu
    omega
  subst d
  have hne : S.Nonempty := ⟨x,hx⟩
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := min'_mem S hne
  have hb : b ∈ S := max'_mem S hne
  have hav : a ≤ x := min'_le S x hx
  have hbv : x ≤ b := le_max' S x hx
  refine ⟨a,b,hav.trans hbv,?_⟩
  ext i
  rw [mem_Icc]
  refine ⟨fun hi ↦ ⟨min'_le _ _ hi,le_max' _ _ hi⟩,?_⟩
  intro hi
  rcases le_total i x with h|h
  · rcases hp _ ha with ⟨k,hk,hj⟩|⟨k,hk,_⟩
    · simpa only [one_mul,show x-(x-i) = i by omega] using hj (x-i) (by omega)
    · rwa [show i = x by omega]
  · rcases hp _ hb with ⟨k,hk,_⟩|⟨k,hk,hj⟩
    · rwa [show i = x by omega]
    · simpa only [one_mul,show x+(i-x) = i by omega] using hj (i-x) (by omega)

lemma sparse_progression (hs : S ⊆ Icc 1 n) (hg : Good S) (ho : ¬ Ordinary S) :
    2 * #S ≤ n + 1 := by
  let J := S.image (· + 1)
  have hd : Disjoint S J := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact ho (ordinary_of_adjacent hg hy hx)
  have hu : S ∪ J ⊆ Icc 1 (n+1) := by
    intro x hx
    rcases mem_union.mp hx with hy|hy
    · have := mem_Icc.mp (hs hy)
      exact mem_Icc.mpr (by omega)
    · obtain ⟨y,hyS,rfl⟩ := mem_image.mp hy
      have := mem_Icc.mp (hs hyS)
      exact mem_Icc.mpr (by omega)
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd,Nat.card_Icc,show #J = #S from
    card_image_of_injective _ (fun x y he ↦ Nat.add_right_cancel he)] at hc
  omega

/-- Two-subsets unavailable for a pair or triple formed by inserting h. -/
def holes (n h : ℕ) (F : Family) : Family :=
  ((Icc 1 n).powersetCard 2).filter fun P ↦ ∃ S ∈ Omits F h, Disjoint P S

lemma holes_block (hf : IsArithInterSet n F) (hp : S ∈ holes n h F) :
    insert h S ∉ F := by
  obtain ⟨_,T,ht,hd⟩ := mem_filter.mp hp
  obtain ⟨ht',hn⟩ := mem_filter.mp ht
  intro hs
  have he : insert h S ≠ T := fun he ↦ hn (he ▸ mem_insert_self _ _)
  obtain ⟨x,hx⟩ := good_nonempty (hf.2 hs ht' he)
  obtain ⟨hx',hx''⟩ := mem_inter.mp hx
  rcases mem_insert.mp hx' with rfl|hs'
  · exact hn hx''
  · exact disjoint_left.mp hd hs' hx''

lemma holes_of_avoider (hs : S ∈ Omits F h) {U : Row} (hu : U ⊆ Icc 1 n)
    (hd : Disjoint U S) : U.powersetCard 2 ⊆ holes n h F := by
  intro P hp
  obtain ⟨hq,hc⟩ := mem_powersetCard.mp hp
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hq.trans hu,hc⟩,S,hs,hd.mono_left hq⟩

lemma two_avoiders (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hs : S ∈ Omits F h) (ht : T ∈ Omits F h) :
    ∃ a b, a + b + #(S ∩ T) = n + 1 ∧ a.choose 2 + b.choose 2 ≤ #(holes n h F) := by
  have hs' := mem_powerset.mp (hf.1 (omit_sub _ _ hs))
  have hn := (mem_filter.mp hs).2
  have hn' := (mem_filter.mp ht).2
  let A := Icc 1 n \ S
  let B := insert h (S \ T)
  have ha : A.powersetCard 2 ⊆ holes n h F :=
    holes_of_avoider hs sdiff_subset sdiff_disjoint
  have hb : B.powersetCard 2 ⊆ holes n h F :=
    holes_of_avoider ht (insert_subset hh (Subset.trans sdiff_subset hs'))
      (disjoint_insert_left.mpr ⟨hn',sdiff_disjoint⟩)
  have hd : Disjoint (A.powersetCard 2) (B.powersetCard 2) := by
    apply disjoint_left.mpr
    intro P hp hq
    have hsub : P ⊆ ({h} : Row) := by
      intro x hx
      have hnx := (mem_sdiff.mp ((mem_powersetCard.mp hp).1 hx)).2
      have hy := (mem_insert.mp ((mem_powersetCard.mp hq).1 hx))
      exact mem_singleton.mpr (hy.resolve_right (fun he ↦ hnx (mem_sdiff.mp he).1))
    have hc := card_le_card hsub
    rw [card_singleton,(mem_powersetCard.mp hp).2] at hc
    omega
  refine ⟨#A,#B,?_,?_⟩
  · have hnx : h ∉ S \ T := fun hmem ↦ hn (mem_sdiff.mp hmem).1
    have htot := card_le_card hs'
    rw [Nat.card_Icc] at htot
    rw [show #A = #(Icc 1 n) - #S from card_sdiff_of_subset hs',Nat.card_Icc,
      show #B = #(S \ T)+1 from card_insert_of_notMem hnx]
    have := card_sdiff_add_card_inter S T
    omega
  · have hc := card_le_card (union_subset ha hb)
    rwa [card_union_of_disjoint hd,card_powersetCard,card_powersetCard] at hc

lemma twice_pairs (a : ℕ) : 2*a.choose 2 + a = a^2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

lemma holes_bound (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : (n/2)^2 / 4 ≤ #(holes n h F) := by
  obtain ⟨S,hs,T,ht,hn,hn',hne,ho⟩ := paired_omitters hf hst h hh
  have ht' := sparse_progression (Subset.trans inter_subset_left
    (mem_powerset.mp (hf.1 hs))) (hf.2 hs ht hne) ho
  obtain ⟨a,b,hab,hc⟩ := two_avoiders hh hf (S:=S) (T:=T)
    (mem_filter.mpr ⟨hs,hn⟩) (mem_filter.mpr ⟨ht,hn'⟩)
  have he : n/2 + 1 ≤ a+b := by omega
  have hh' : (n/2)^2 ≤ 4 * (a.choose 2 + b.choose 2) + 1 := by
    have hv := Nat.pow_le_pow_left (show n/2 ≤ a+b-1 by omega) 2
    generalize hsub : a+b-1 = r at hv
    have hr : r + 1 = a+b := by omega
    have hsq : 2*a*b ≤ a^2+b^2 := by
      have hZ : 2*(a:ℤ)*b ≤ (a:ℤ)^2+(b:ℤ)^2 := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
      exact_mod_cast hZ
    linarith only [hv,hr,congrArg (· ^ 2) hr,hsq,twice_pairs a,twice_pairs b]
  omega

def shortThrough (F : Family) (h : ℕ) := F.filter fun S ↦ h ∈ S ∧ #S ≤ 3
def bulkThrough (F : Family) (h : ℕ) := F.filter fun S ↦ h ∈ S ∧ 4 ≤ #S

lemma short_cost (hf : IsArithInterSet n F) (ho : (Omits F h).Nonempty) :
    #(shortThrough F h) + #(holes n h F) ≤ n.choose 2 := by
  let V := (Icc 1 n).powersetCard 2
  have hc : #(shortThrough F h) ≤ #(V \ holes n h F) := by
    refine le_trans (b := #((V \ holes n h F).image (insert h : Row → Row))) (card_le_card ?_) card_image_le
    intro A ha
    obtain ⟨ha',hm,hs⟩ := mem_filter.mp ha
    have haU := mem_powerset.mp (hf.1 ha')
    have hmin : 2 ≤ #A := by
      obtain ⟨T,ht⟩ := ho
      obtain ⟨ht',hn⟩ := mem_filter.mp ht
      obtain ⟨x,hx⟩ := good_nonempty (hf.2 ha' ht' (fun he ↦ hn (he ▸ hm)))
      obtain ⟨hx',hx''⟩ := mem_inter.mp hx
      have hne : h ≠ x := fun he ↦ hn (he.symm ▸ hx'')
      have hsub : ({h,x} : Row) ⊆ A := insert_subset hm (singleton_subset_iff.mpr hx')
      simpa [hne] using card_le_card hsub
    have hp : ∃ P ∈ V, insert h P = A := by
      by_cases h2 : #A = 2
      · exact ⟨A,mem_powersetCard.mpr ⟨haU,h2⟩,insert_eq_of_mem hm⟩
      · exact ⟨A.erase h,mem_powersetCard.mpr ⟨(erase_subset _ _).trans haU,
          by rw [card_erase_of_mem hm]; omega⟩,insert_erase hm⟩
    obtain ⟨P,hP,eq⟩ := hp
    exact mem_image.mpr ⟨P,mem_sdiff.mpr ⟨hP,fun hx ↦ holes_block hf hx (eq.symm ▸ ha')⟩,eq⟩
  have hsub : holes n h F ⊆ V := filter_subset _ _
  have hn : #V = n.choose 2 := by simp [V,Nat.card_Icc]
  rw [← hn,← card_sdiff_add_card_eq_card hsub]
  exact Nat.add_le_add_right hc _

theorem counter_budget (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    (n/2)^2 / 4 + (n+3)/4 < #(Omits F h) + #(bulkThrough F h) := by
  obtain ⟨S,hs,_,_,hn,_⟩ := paired_omitters hf hst h hh
  have hc := short_cost hf (h:=h) ⟨S,mem_filter.mpr ⟨hs,hn⟩⟩
  have hb := holes_bound hh hf hst
  have ht : #F ≤ #(Omits F h) + #(bulkThrough F h) + #(shortThrough F h) := by
    refine le_trans (card_le_card (show F ⊆ Omits F h ∪ bulkThrough F h ∪ shortThrough F h from ?_))
      (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
    intro A ha
    simp only [Omits,bulkThrough,shortThrough,mem_union,mem_filter,ha,true_and]
    by_cases hA : h ∈ A
    · simp [hA]
      omega
    · simp [hA]
  unfold erdos_272.answer at hst
  omega

end Erdos272
