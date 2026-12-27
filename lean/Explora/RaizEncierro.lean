import Explora.PlanoEnunciados

/- lem:enclosure (D. O'Keefe, `roots.tex`, §6.1). A crooked row through the root with a deficient
   pair that encloses an actual interval either has two deficient pairs that enclose
   none, or is assigned an absent interval. The assigned intervals and the actual ones are counted together. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F C A I : Family} {D : Finset (ℕ × ℕ)} {n h u v a b d j k z l r x y : ℕ} {S T R U : Row}

/-- A trace in progression with an interior site: it is `v, v-d, …, v-dK = u`, with `K ≥ 2`. -/
lemma trace_steps (hg : Good (S ∩ Icc u v)) (hu : u ∈ S) (hv : v ∈ S)
    (hz : z ∈ S) (h1 : u < z) (h2 : z < v) :
    ∃ d K, 0 < d ∧ 2 ≤ K ∧ u+d*K = v ∧ (∀ j ≤ K, v-d*j ∈ S) ∧
      ∀ t ∈ S, u ≤ t → t ≤ v → ∃ j, t+d*j = v := by
  have hin : ∀ {t}, t ∈ S → u ≤ t → t ≤ v → t ∈ S ∩ Icc u v :=
    fun ht hl hr ↦ mem_inter.mpr ⟨ht,mem_Icc.mpr ⟨hl,hr⟩⟩
  obtain ⟨d,hd⟩ := descending hg (hin hv (h1.trans h2).le le_rfl)
  obtain ⟨K,hK,hp⟩ := hd u (hin hu le_rfl (h1.trans h2).le) (h1.trans h2).le
  obtain ⟨k,hk,_⟩ := hd z (hin hz h1.le h2.le) h2.le
  have hpos : 0 < d := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.zero_mul] at hk
    omega
  have hk0 : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.mul_zero] at hk
    omega
  have hkK : k < K := Nat.lt_of_mul_lt_mul_left (show d*k < d*K by omega)
  refine ⟨d,K,hpos,by omega,hK,fun j hj ↦ (mem_inter.mp (hp j hj)).1,fun t ht hl hr ↦ ?_⟩
  obtain ⟨j,hj,_⟩ := hd t (hin ht hl hr) hr
  exact ⟨j,hj⟩

/-- Two consecutive sites of the trace form a deficient pair if the pair of endpoints is deficient. -/
lemma step_fault (hu : h < u) (hd : 0 < d) (hK : u+d*k = v)
    (hs : ∀ j ≤ k, v-d*j ∈ S) (ht : ∀ t ∈ S, u ≤ t → t ≤ v → ∃ j, t+d*j = v)
    (hn : ¬ witnessed h S u v) (hj : j < k) : (v-d*(j+1),v-d*j) ∈ faults S h ∅ := by
  have h1 : d*(j+1) ≤ d*k := Nat.mul_le_mul_left d hj
  have h2 : d*(j+1) = d*j+d := by ring
  refine mem_filter.mpr ⟨mem_edges.mpr ⟨hs _ hj,hs _ hj.le,by omega⟩,
    ⟨by change v-d*(j+1) ≠ h; omega,by change v-d*j ≠ h; omega,notMem_empty _⟩,?_⟩
  rintro ⟨B,hB,hg,hhB,haB,hbB⟩
  change v-d*(j+1) ∈ B at haB
  change v-d*j ∈ B at hbB
  obtain ⟨e,he⟩ := descending hg hbB
  obtain ⟨m,hm,hp⟩ := he _ haB (by omega)
  have he0 : 0 < e := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.zero_mul] at hm
    omega
  have hm1 : 1 ≤ m := by
    by_contra! h0
    rw [show m = 0 by omega,Nat.mul_zero] at hm
    omega
  -- the progression cannot have a pitch smaller than `d`
  have hed : e = d := by
    have h3 := hB (hp 1 hm1)
    rw [Nat.mul_one] at h3
    have h4 : e ≤ e*m := by simpa using Nat.mul_le_mul_left e hm1
    obtain ⟨i,hi⟩ := ht _ h3 (by omega) (by omega)
    have h5 : d*i = d*j+e := by omega
    have h6 : j < i := Nat.lt_of_mul_lt_mul_left (show d*j < d*i by omega)
    have h7 : d*(j+1) ≤ d*i := Nat.mul_le_mul_left d h6
    omega
  subst hed
  obtain ⟨M,hM,hq⟩ := he h hhB (by omega)
  -- the whole grid of pitch `d` from the root to `v` is present
  refine hn ⟨Check.runs h e (M+j+1),?_,Diagram.run_good h hd (Nat.succ_pos _),?_,?_,?_⟩
  · intro t htt
    obtain ⟨i,hi,rfl⟩ := mem_image.mp htt
    have hi := mem_range.mp hi
    by_cases hc : i ≤ M
    · have h3 := hB (hq (M-i) (Nat.sub_le _ _))
      have h4 : e*(M-i)+e*i = e*M := by rw [← Nat.mul_add,Nat.sub_add_cancel hc]
      rwa [show v-e*j-e*(M-i) = h+e*i by omega] at h3
    · have h4 : e*(M+j-i)+e*i = e*M+e*j := by
        rw [← Nat.mul_add,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
      have h3 := hs (M+j-i) (by omega)
      rwa [show v-e*(M+j-i) = h+e*i by omega] at h3
  · exact mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩
  · have h3 : k ≤ M+j := by
      by_contra! hc
      have h4 : e*(M+j) ≤ e*k := Nat.mul_le_mul_left e hc.le
      rw [Nat.mul_add] at h4
      omega
    have h4 : e*(M+j-k)+e*k = e*M+e*j := by
      rw [← Nat.mul_add,← Nat.mul_add,Nat.sub_add_cancel h3]
    exact mem_image.mpr ⟨M+j-k,mem_range.mpr (by omega),by omega⟩
  · have h4 : e*(M+j) = e*M+e*j := Nat.mul_add _ _ _
    exact mem_image.mpr ⟨M+j,mem_range.mpr (Nat.lt_succ_self _),by omega⟩

/-- If the trace is a progression with an interior site, there are two deficient pairs that do not
    enclose any row meeting `S`. -/
lemma trace_two (hp : (u,v) ∈ faults S h ∅) (hu : h < u)
    (hg : Good (S ∩ Icc u v)) (hz : ∃ z ∈ S, u < z ∧ z < v)
    (hD : ∀ p ∈ D, ∃ z ∈ S, p.1 < z ∧ z < p.2) : 2 ≤ #(faults S h ∅ \ D) := by
  obtain ⟨he,_,hn⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,_⟩ := mem_edges.mp he
  obtain ⟨z,hz,h3,h4⟩ := hz
  obtain ⟨d,K,hd,hK,hv,hs,ht⟩ := trace_steps hg h1 h2 hz h3 h4
  have hq : ∀ j < K, (v-d*(j+1),v-d*j) ∈ faults S h ∅ \ D := by
    intro j hj
    refine mem_sdiff.mpr ⟨step_fault hu hd hv hs ht hn hj,fun hc ↦ ?_⟩
    obtain ⟨t,ht1,ht2,ht3⟩ := hD _ hc
    change v-d*(j+1) < t at ht2
    change t < v-d*j at ht3
    have h5 : d*(j+1) ≤ d*K := Nat.mul_le_mul_left d hj
    obtain ⟨i,hi⟩ := ht t ht1 (by omega) (by omega)
    have h6 : j < i := Nat.lt_of_mul_lt_mul_left (show d*j < d*i by omega)
    have h7 : d*(j+1) ≤ d*i := Nat.mul_le_mul_left d h6
    omega
  refine one_lt_card.mpr ⟨_,hq 0 (by omega),_,hq 1 (by omega),fun he ↦ ?_⟩
  have h5 : d*(1+1) ≤ d*K := Nat.mul_le_mul_left d hK
  have := (Prod.ext_iff.mp he).2
  change v-d*0 = v-d*1 at this
  omega

/-- **lem:enclosure**, first part. -/
theorem encierro : Encierro := by
  intro n h F C A D hf hm hC hA hc _ hD
  have hl : ∀ S ∈ C, S ∈ longRows F h := by
    intro S hS
    obtain ⟨h1,h2⟩ := hc S hS
    refine mem_filter.mpr ⟨hC hS,h1,?_⟩
    by_contra! h3
    exact h2 (good_small ⟨h,h1⟩ (by omega))
  have hgap : ∀ S ∈ C, ∀ p ∈ D, ∃ z ∈ S, p.1 < z ∧ z < p.2 := by
    intro S hS p hp
    obtain ⟨_,_,T,hT,hsub⟩ := hD p hp
    obtain ⟨z,hz⟩ := hm S (hC hS) T (hA hT)
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    exact ⟨z,h1,mem_Ioo.mp (hsub h2)⟩
  let E := C.filter fun S ↦ ∃ p ∈ faults S h ∅ ∩ D, ¬ Good (S ∩ Icc p.1 p.2)
  have hE : ∀ S ∈ E, ∃ p ∈ faults S h ∅ ∩ D, ¬ Good (S ∩ Icc p.1 p.2) :=
    fun S hS ↦ (mem_filter.mp hS).2
  choose! f hf1 hf2 using hE
  refine ⟨E,filter_subset _ _,f,?_,?_,?_⟩
  · intro S hS T hT he
    have h1 := (mem_filter.mp (mem_coe.mp hS)).1
    have h2 := (mem_filter.mp (mem_coe.mp hT)).1
    exact exclusive hf (hl S h1) (hl T h2) (mem_inter.mp (hf1 S hS)).1
      (he ▸ (mem_filter.mp (mem_inter.mp (hf1 T hT)).1).1)
  · intro S hS
    refine ⟨hf1 S hS,fun hi ↦ hf2 S hS ?_⟩
    have h1 := (mem_filter.mp hS).1
    refine hf.2 (hC h1) hi fun he ↦ ?_
    have h2 := (mem_Icc.mp ((congrArg (h ∈ ·) he).mp (hc S h1).1)).1
    exact h2.not_gt (hD _ (mem_inter.mp (hf1 S hS)).2).1
  · intro S hS hne
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hS
    obtain ⟨⟨u,v⟩,hp⟩ := hne
    obtain ⟨h3,h4⟩ := mem_inter.mp hp
    refine trace_two h3 (hD _ h4).1 ?_ (hgap S h1 _ h4) (hgap S h1)
    by_contra h5
    exact h2 (mem_filter.mpr ⟨h1,_,hp,h5⟩)

/-! ### Joint count of actual and assigned intervals -/

/-- Pairs of `U` whose open gap contains a row of `A`. -/
noncomputable def enclosing (U : Row) (A : Family) : Finset (ℕ × ℕ) :=
  (edges U).filter fun p ↦ ∃ S ∈ A, S ⊆ Ioo p.1 p.2

/-- Sites of `U` common to all rows of `A`. -/
noncomputable def coreRow (U : Row) (A : Family) : Row := U.filter fun x ↦ ∀ S ∈ A, x ∈ S

/-- Exterior neighbors in `[l,r]`: the pair, if both exist; the only one, repeated; or the mark `(1,0)`. -/
noncomputable def halo (l r : ℕ) (S : Row) : ℕ × ℕ :=
  if l < first S then if last S < r then (first S-1,last S+1) else (first S-1,first S-1)
  else if last S < r then (last S+1,last S+1) else (1,0)

/-- Pairwise intersecting rows that are intervals have a common site. -/
lemma common_site (hA : ∀ S ∈ A, Ordinary S) (hm : Meets A) (hne : A.Nonempty) :
    ∃ c, ∀ S ∈ A, c ∈ S := by
  obtain ⟨T,hT,hmax⟩ := exists_max_image A first hne
  refine ⟨first T,fun S hS ↦ ?_⟩
  obtain ⟨z,hz⟩ := hm S hS T hT
  obtain ⟨h1,h2⟩ := mem_inter.mp hz
  rw [regular (hA S hS)]
  exact mem_Icc.mpr ⟨hmax S hS,(site_bounds h2).1.trans (site_bounds h1).2⟩

/-- Intervals in `[l,r]` that contain some row of `A` and touch neither endpoint: at most
    one per pair of `D` (the form used in pairs.tex, eq:enclose). -/
theorem inner_count (hI : ∀ S ∈ I, Ordinary S ∧ S ⊆ Icc l r ∧ l < first S ∧ last S < r ∧
    ∃ T ∈ A, T ⊆ S) : #I ≤ #(enclosing (Icc l r) A) := by
  refine card_le_card_of_injOn (fun S ↦ (first S-1,last S+1)) ?_ ?_
  · intro S hS
    obtain ⟨h1,h2,h3,h4,T,hT,hs⟩ := hI S hS
    have h5 := (site_bounds (first_mem (ordinary_pos h1))).2
    refine mem_filter.mpr ⟨mem_edges.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_,by omega⟩,T,hT,?_⟩
    · omega
    · omega
    · intro t ht
      have := site_bounds (hs ht)
      exact mem_Ioo.mpr ⟨by change first S-1 < t; omega,by change t < last S+1; omega⟩
  · intro S hS T hT he
    obtain ⟨h1,_,h3,_⟩ := hI S hS
    obtain ⟨h4,_,h6,_⟩ := hI T hT
    have h7 := Prod.ext_iff.mp he
    simp only at h7
    exact equal_of_ends h1 h4 (Prod.ext (by change first S = first T; omega)
      (by change last S = last T; omega))

/-- Every interval in `U = [l,r]` that contains some row of `A` is recovered from its neighbors:
    there are at most `#D + 1 + #U - #K`, with `K` the intersection of `A`. -/
theorem enclosed_count (hA : ∀ S ∈ A, Ordinary S ∧ S ⊆ Icc l r) (hm : Meets A)
    (hne : A.Nonempty) (hI : ∀ S ∈ I, Ordinary S ∧ S ⊆ Icc l r ∧ ∃ T ∈ A, T ⊆ S) :
    #I + #(coreRow (Icc l r) A) ≤ #(enclosing (Icc l r) A) + 1 + #(Icc l r) := by
  let U := Icc l r
  let K := coreRow U A
  obtain ⟨c,hc⟩ := common_site (fun S hS ↦ (hA S hS).1) hm hne
  have hK : K ⊆ U := filter_subset _ _
  have hcore : ∀ S ∈ I, ∀ x ∈ K, x ∈ S := by
    intro S hS x hx
    obtain ⟨_,_,T,hT,hs⟩ := hI S hS
    exact hs ((mem_filter.mp hx).2 T hT)
  have hcS : ∀ S ∈ I, first S ≤ c ∧ c ≤ last S := by
    intro S hS
    obtain ⟨_,_,T,hT,hs⟩ := hI S hS
    exact site_bounds (hs (hc T hT))
  have hends : ∀ S ∈ I, l ≤ first S ∧ last S ≤ r ∧ first S ≤ last S := by
    intro S hS
    obtain ⟨h1,h2,_⟩ := hI S hS
    have h3 := ordinary_pos h1
    exact ⟨(mem_Icc.mp (h2 (first_mem h3))).1,(mem_Icc.mp (h2 (last_mem h3))).2,
      (site_bounds (first_mem h3)).2⟩
  let V := (enclosing U A) ∪ ((U \ K).image (fun x ↦ (x,x)) ∪ {((1,0) : ℕ × ℕ)})
  have hmap : ∀ S ∈ I, halo l r S ∈ V := by
    intro S hS
    obtain ⟨h1,h2,h3⟩ := hends S hS
    obtain ⟨_,_,T,hT,hs⟩ := hI S hS
    have hout : ∀ x, l ≤ x → x ≤ r → (x < first S ∨ last S < x) → x ∈ U \ K := by
      intro x hx hx' ho
      refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hx,hx'⟩,fun hk ↦ ?_⟩
      have := site_bounds (hcore S hS x hk)
      omega
    unfold halo
    split_ifs with h4 h5 h5
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_edges.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_,
        by omega⟩,T,hT,fun t ht ↦ ?_⟩)
      · omega
      · omega
      · have := site_bounds (hs ht)
        exact mem_Ioo.mpr ⟨by change first S-1 < t; omega,by change t < last S+1; omega⟩
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨_,hout (first S-1) (by omega) (by omega) (by omega),rfl⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨_,hout (last S+1) (by omega) (by omega) (by omega),rfl⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_singleton_self _))
  have hinj : Set.InjOn (halo l r) I := by
    intro S hS T hT he
    obtain ⟨h1,h2,h3⟩ := hends S hS
    obtain ⟨h4,h5,h6⟩ := hends T hT
    have h7 := hcS S hS
    have h8 := hcS T hT
    refine equal_of_ends (hI S hS).1 (hI T hT).1 ?_
    unfold halo at he
    have h9 : first S = first T ∧ last S = last T := by
      split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
    exact Prod.ext h9.1 h9.2
  have h1 : #I ≤ #V := card_le_card_of_injOn _ hmap hinj
  have h2 : #V ≤ #(enclosing U A) + (#(U \ K) + 1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (card_singleton _).le)) _)
  have h3 : #(U \ K) + #K = #U := card_sdiff_add_card_eq_card hK
  change #I + #K ≤ #(enclosing U A) + 1 + #U
  omega

/-- **lem:enclosure**, complete. With `D` all the pairs of `U = [l,r]` that enclose some row
    of `A`, the actual intervals of `A` and the assigned ones number at most `#D + 1 + #U - #K`. -/
theorem encierro_total (hf : IsArithInterSet n F) (hm : Meets F) (hC : C ⊆ F) (hA : A ⊆ F)
    (hc : ∀ S ∈ C, h ∈ S ∧ ¬ Good S) (ho : ∀ S ∈ A, Ordinary S ∧ S ⊆ Icc l r) (hl : h < l)
    (hne : A.Nonempty) :
    ∃ E ⊆ C, ∃ f : Row → ℕ × ℕ, Set.InjOn f E ∧
      (∀ S ∈ E, f S ∈ faults S h ∅ ∩ enclosing (Icc l r) A ∧ Icc (f S).1 (f S).2 ∉ F) ∧
      (∀ S ∈ C \ E, (faults S h ∅ ∩ enclosing (Icc l r) A).Nonempty →
        2 ≤ #(faults S h ∅ \ enclosing (Icc l r) A)) ∧
      #A + #E + #(coreRow (Icc l r) A) ≤ #(enclosing (Icc l r) A) + 1 + #(Icc l r) := by
  have hD : ∀ p ∈ enclosing (Icc l r) A, h < p.1 ∧ p.1 < p.2 ∧ ∃ S ∈ A, S ⊆ Ioo p.1 p.2 := by
    rintro ⟨u,v⟩ hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,_,h5⟩ := mem_edges.mp h1
    exact ⟨hl.trans_le (mem_Icc.mp h3).1,h5,h2⟩
  obtain ⟨E,hE,f,hinj,h1,h2⟩ := encierro n h F C A _ hf hm hC hA hc (fun S hS ↦ (ho S hS).1) hD
  refine ⟨E,hE,f,hinj,h1,h2,?_⟩
  let g : Row → Row := fun S ↦ Icc (f S).1 (f S).2
  have hlt : ∀ S ∈ E, (f S).1 < (f S).2 := fun S hS ↦ (hD _ (mem_inter.mp (h1 S hS).1).2).2.1
  have hg : Set.InjOn g E := by
    intro S hS T hT he
    refine hinj hS hT ?_
    have h3 := hlt S hS
    have h4 := hlt T hT
    have h5 : ∀ x, (f S).1 ≤ x ∧ x ≤ (f S).2 ↔ (f T).1 ≤ x ∧ x ≤ (f T).2 := by
      intro x
      rw [← mem_Icc,← mem_Icc]
      exact Iff.of_eq (congrArg (x ∈ ·) he)
    have h6 := h5 (f S).1
    have h7 := h5 (f S).2
    have h8 := h5 (f T).1
    have h9 := h5 (f T).2
    exact Prod.ext (by omega) (by omega)
  have hd : Disjoint A (E.image g) := by
    refine disjoint_left.mpr fun S hS hS' ↦ ?_
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS'
    exact (h1 T hT).2 (hA hS)
  have hcount := enclosed_count (I:=A ∪ E.image g) ho (meets_sub hm hA) hne (by
    intro S hS
    rcases mem_union.mp hS with hS|hS
    · exact ⟨(ho S hS).1,(ho S hS).2,S,hS,Subset.refl _⟩
    · obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
      obtain ⟨h3,h4⟩ := mem_filter.mp (mem_inter.mp (h1 T hT).1).2
      obtain ⟨h5,h6,h7⟩ := mem_edges.mp h3
      obtain ⟨R,hR,hsub⟩ := h4
      exact ⟨⟨_,_,h7.le,rfl⟩,Icc_subset_Icc (mem_Icc.mp h5).1 (mem_Icc.mp h6).2,R,hR,
        hsub.trans Ioo_subset_Icc_self⟩)
  rwa [card_union_of_disjoint hd,card_image_of_injOn hg] at hcount

end Erdos272.Plano

#print axioms Erdos272.Plano.encierro
#print axioms Erdos272.Plano.encierro_total
#print axioms Erdos272.Plano.inner_count
