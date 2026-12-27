import Explora.PlanoTestigos
import Explora.PlanoApoyo

/- Saving by intervals on top of lem:witness: eq:cheap-save (prices.tex) and the count (T2)
   (three/empty.tex) of D. O'Keefe, with lem:support at weight one. In each slot of the count of crooked
   rows one site is discounted for each site by which the intervals overhang the pair, and `f` intervals
   through a pair overhang it by at least `2√f - 2`. Summing over slots, `f` intervals in `k` slots save `v`
   with `4f + 4 ≤ (v+2)² + 4k`: the worst case is that almost all lie in the same slot. The article applies
   the discount without positions only to T; here it serves equally for U (`PlanoVacio`). -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F G C P A B : Family} {n x y k l U W : ℕ} {S T K E X : Row}

/-! ### The measure -/

/-- The crooked rows and the intervals of `A` fit together in `k` slots of total capacity `U`: if the
    overhang is `v`, there are at most `U - v` crooked rows and the number of intervals is bounded in terms
    of `v`. -/
def Ahorro (n : ℕ) (A : Family) (k U : ℕ) : Prop :=
  ∀ C ⊆ A, ∀ P ⊆ A, IsArithInterSet n (C ∪ P) → (∀ S ∈ C, ¬ Good S) → (∀ S ∈ P, Ordinary S) →
    ∃ v, #C + v ≤ U ∧ 4*#P + 4 ≤ (v+2)^2 + 4*k

lemma ahorro_medida (n : ℕ) : Medida (Ahorro n) where
  mono A B k l U W hs hk hU h C hC P hP hf hc hp := by
    obtain ⟨v,h1,h2⟩ := h C (hC.trans hs) P (hP.trans hs) hf hc hp
    exact ⟨v,by omega,by omega⟩
  union A B k l U W h1 h2 C hC P hP hf hc hp := by
    have hsplit : ∀ D ⊆ A ∪ B, D.filter (· ∉ A) ⊆ B := fun D hD S hS ↦ by
      obtain ⟨hS,hn⟩ := mem_filter.mp hS
      exact (mem_union.mp (hD hS)).resolve_left hn
    have hin : ∀ D : Family, D.filter (· ∈ A) ⊆ A := fun D S hS ↦ (mem_filter.mp hS).2
    obtain ⟨v,h3,h4⟩ := h1 (C.filter (· ∈ A)) (hin C) (P.filter (· ∈ A)) (hin P)
      (legal_sub hf (union_subset_union (filter_subset _ _) (filter_subset _ _)))
      (fun S hS ↦ hc S (mem_filter.mp hS).1) (fun S hS ↦ hp S (mem_filter.mp hS).1)
    obtain ⟨w,h5,h6⟩ := h2 (C.filter (· ∉ A)) (hsplit C hC) (P.filter (· ∉ A)) (hsplit P hP)
      (legal_sub hf (union_subset_union (filter_subset _ _) (filter_subset _ _)))
      (fun S hS ↦ hc S (mem_filter.mp hS).1) (fun S hS ↦ hp S (mem_filter.mp hS).1)
    have h7 := card_filter_add_card_filter_not (s:=C) (fun S ↦ S ∈ A)
    have h8 := card_filter_add_card_filter_not (s:=P) (fun S ↦ S ∈ A)
    have h9 : (v+w+2)^2 + 4 = (v+2)^2 + (w+2)^2 + 2*(v*w) := by ring
    exact ⟨v+w,by omega,by omega⟩

lemma ahorro_empty (n : ℕ) : Ahorro n ∅ 0 0 := by
  intro C hC P hP _ _ _
  rw [subset_empty.mp hC,subset_empty.mp hP]
  exact ⟨0,by simp,by simp⟩

/-! ### One slot -/

/-- `f` intervals through `x < y` overhang the segment `[x,y]` by at least `2√f - 2`. -/
lemma interval_box (hxy : x < y) (hP : ∀ S ∈ P, Ordinary S) (hr : ∀ S ∈ P, x ∈ S ∧ y ∈ S)
    (hne : P.Nonempty) : 4*#P ≤ (overhang P x y + 2)^2 := by
  obtain ⟨S,hS,hmin⟩ := exists_min_image P first hne
  obtain ⟨T,hT,hmax⟩ := exists_max_image P last hne
  have h1 : #P ≤ (x+1-first S)*(last T+1-y) := by
    have h : #P ≤ #(Icc (first S) x ×ˢ Icc y (last T)) := by
      refine card_le_card_of_injOn ends ?_ ?_
      · intro R hR
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hmin R hR,(site_bounds (hr R hR).1).1⟩,
          mem_Icc.mpr ⟨(site_bounds (hr R hR).2).2,hmax R hR⟩⟩
      · intro R hR R' hR' he
        exact equal_of_ends (hP R hR) (hP R' hR') he
    rwa [card_product,Nat.card_Icc,Nat.card_Icc] at h
  have hSy := (site_bounds (hr S hS).2).2
  have hSx := (site_bounds (hr S hS).1).1
  have hTx := (site_bounds (hr T hT).1).1
  have hTy := (site_bounds (hr T hT).2).2
  have h2 : Icc (first S) (last T) ⊆ P.biUnion id := by
    intro z hz
    have h := mem_Icc.mp hz
    by_cases hzy : z ≤ y
    · refine mem_biUnion.mpr ⟨S,hS,?_⟩
      change z ∈ S
      rw [regular (hP S hS)]
      exact mem_Icc.mpr ⟨h.1,hzy.trans hSy⟩
    · refine mem_biUnion.mpr ⟨T,hT,?_⟩
      change z ∈ T
      rw [regular (hP T hT)]
      exact mem_Icc.mpr ⟨by omega,h.2⟩
  have h3 := card_le_card h2
  rw [Nat.card_Icc] at h3
  have h4 := hull_union hxy hP hr hne
  have h5 := four_mul_le_sq_add (x+1-first S) (last T+1-y)
  have h6 : (x+1-first S)+(last T+1-y) ≤ overhang P x y + 2 := by omega
  have h7 := Nat.pow_le_pow_left h6 2
  have h8 : 4*#P ≤ 4*(x+1-first S)*(last T+1-y) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 h1
  exact h8.trans (h5.trans h7)

/-- One slot: rows through two fixed sites that avoid `E`. -/
lemma slot (hxy : x ≠ y) (hE : E ⊆ Icc 1 n) (hx : x ∈ Icc 1 n \ E) (hy : y ∈ Icc 1 n \ E)
    (hA : ∀ S ∈ A, x ∈ S ∧ y ∈ S ∧ Disjoint S E) : Ahorro n A 1 (n-#E-2) := by
  wlog h : x < y generalizing x y
  · exact this hxy.symm hy hx (fun S hS ↦ ⟨(hA S hS).2.1,(hA S hS).1,(hA S hS).2.2⟩) (by omega)
  intro C hC P hP hf hc hp
  have hcard : #(Icc 1 n \ E) = n-#E := by
    rw [card_sdiff_of_subset hE,Nat.card_Icc,Nat.add_sub_cancel]
  have hbd : ∀ S ∈ C ∪ P, S ⊆ Icc 1 n \ E := fun S hS ↦
    subset_sdiff.mpr ⟨board_sub hf S hS,(hA S (union_subset hC hP hS)).2.2⟩
  have hr : ∀ S ∈ C ∪ P, x ∈ S ∧ y ∈ S := fun S hS ↦
    ⟨(hA S (union_subset hC hP hS)).1,(hA S (union_subset hC hP hS)).2.1⟩
  rcases P.eq_empty_or_nonempty with rfl|hne
  · refine ⟨0,?_,by simp⟩
    have h1 := wu_board (A:={x,y}) (legal_sub hf subset_union_left) hc
      (fun S hS ↦ hbd S (mem_union_left _ hS))
      (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hxy).ge
      (fun S hS ↦ insert_subset (hr S (mem_union_left _ hS)).1
        (singleton_subset_iff.mpr (hr S (mem_union_left _ hS)).2))
      (fun S hS e ↦ hc S hS (e ▸ good_pair x y))
    rw [hcard,card_pair hxy] at h1
    exact h1
  · have h1 := soporte_uno n x y C P h hf hr hc hp hne
    have h2 : #((C ∪ P).biUnion id) ≤ n-#E := hcard ▸ card_le_card (biUnion_subset.mpr hbd)
    have h3 := interval_box h hp (fun S hS ↦ hr S (mem_union_right _ hS)) hne
    exact ⟨overhang P x y,by omega,by omega⟩

/-! ### First contact with saving -/

/-- The same recursion as for `contact`, now including the intervals: `V_i(t) = contact (n-i) t`. -/
theorem interval_contact (C : Family) :
    Contacto n C (Ahorro n) (fun i t ↦ contact (n-i) t) := by
  intro x hx X hX A hA hxX hxA hd t ht
  refine (ahorro_medida n).mono (Subset.refl _) ht (contact_mono _ ht) ?_
  clear ht t
  induction A using Finset.induction_on generalizing X with
  | empty =>
    refine (ahorro_medida n).mono ?_ (Nat.zero_le _) (Nat.zero_le _) (ahorro_empty n)
    intro S hS
    have := (mem_filter.mp hS).2.2.2
    rw [inter_empty] at this
    exact absurd this not_nonempty_empty
  | @insert a A ha ih =>
    obtain ⟨haX,hdA⟩ := disjoint_insert_left.mp hd
    have ha' := hA (mem_insert_self _ _)
    have hxa : x ≠ a := fun e ↦ hxA (e ▸ mem_insert_self _ _)
    have h1 := slot (n:=n) (A:=C.filter fun S ↦ x ∈ S ∧ a ∈ S ∧ Disjoint S X) hxa hX
      (mem_sdiff.mpr ⟨hx,hxX⟩) (mem_sdiff.mpr ⟨ha',haX⟩) (fun S hS ↦ (mem_filter.mp hS).2)
    have h2 := ih (insert a X) (insert_subset ha' hX) ((subset_insert a A).trans hA)
      (by simp only [mem_insert,not_or]; exact ⟨hxa,hxX⟩) (fun h ↦ hxA (mem_insert_of_mem h))
      (disjoint_insert_right.mpr ⟨ha,hdA⟩)
    have h3 : 2 ≤ n-#X := by
      have h4 : ({x,a} : Row) ⊆ Icc 1 n \ X := insert_subset (mem_sdiff.mpr ⟨hx,hxX⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ha',haX⟩))
      have h5 := card_le_card h4
      rwa [card_pair hxa,card_sdiff_of_subset hX,Nat.card_Icc,Nat.add_sub_cancel] at h5
    rw [card_insert_of_notMem haX] at h2
    rw [card_insert_of_notMem ha,contact_step h3,Nat.add_comm (#A) 1,
      show n-#X-1 = n-(#X+1) by omega]
    refine (ahorro_medida n).mono ?_ (le_refl _) (le_refl _) ((ahorro_medida n).union h1 h2)
    intro S hS
    obtain ⟨hS,hxS,hSX,z,hz⟩ := mem_filter.mp hS
    obtain ⟨hzS,hzA⟩ := mem_inter.mp hz
    by_cases haS : a ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hS,hxS,haS,hSX⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hS,hxS,disjoint_insert_right.mpr ⟨haS,hSX⟩,z,?_⟩)
      exact mem_inter.mpr ⟨hzS,(mem_insert.mp hzA).resolve_left fun e ↦ haS (e ▸ hzS)⟩

/-! ### Count of a family with `H₃ = ∅` -/

/-- If there is room for `s` intervals and `f` of them save `v`, the total drops by at least `w`. -/
lemma spread {f s v w : ℕ} (hf : f ≤ s) (h : 4*f+4 ≤ (v+2)^2+4*k)
    (hw : (w+1)^2+4*k < 4*s+4) : f+w ≤ s+v := by
  by_cases hv : w ≤ v
  · omega
  · obtain ⟨e,rfl⟩ : ∃ e, w = v+1+e := ⟨w-(v+1),by omega⟩
    have h1 : (v+1+e+1)^2 = (v+2)^2 + 4*e + (2*(v*e) + e^2) := by ring
    omega

/-- Rows of pitch one are intervals. -/
lemma line_unit (h : Stock.Line S 1) : Ordinary S := by
  obtain ⟨h3,a,ha⟩ := h
  refine ⟨a,a+#S-1,by omega,?_⟩
  ext z
  rw [ha,mem_Icc]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro hz
    exact ⟨z-a,by omega,by omega⟩

/-- `H₃(G) = ∅` and `K` meets every row of `G`: count of `F ⊆ G` with the saving `w`. The
    family of witnesses `G` may contain the row `K` of two sites; the family being counted may not. -/
theorem empty_count (hf : IsArithInterSet n F) (hm : Meets F) (h3 : ∀ S ∈ F, 3 ≤ #S)
    (hsub : F ⊆ G) (hG : IsArithInterSet n G) (hmG : Meets G) (h0 : Common n G 3 = ∅)
    (hK : K ⊆ Icc 1 n) (hne : K.Nonempty) (hc : ∀ S ∈ G, (S ∩ K).Nonempty) (hn : 3 ≤ n) {w : ℕ}
    (hw : (w+1)^2 + 4*(3+(#K-1)*2) < 4*lineCount n 4 + 4) :
    #F + w ≤ (contact n 3 + ∑ i ∈ Ico 1 #K, contact (n-i) 2) + (9 + ∑ _ ∈ Ico 1 #K, 6)
      + stockLen n 4 := by
  have hb : #(Common n G 3) ≤ 1 := by rw [h0,card_empty]; exact Nat.zero_le _
  have hboard := board_sub hG
  have hcov : ∀ S ∈ F, (S ∩ K).Nonempty := fun S hS ↦ hc S (hsub hS)
  -- Crooked rows and intervals together.
  have h1 := witness_rel (C:=F) (ahorro_medida n) hboard
    (fun T hT S hS ↦ hmG S (hsub hS) T hT) (interval_contact F) hb h0 hK hne
    (fun S hS _ ↦ hc S hS)
  have htouch : Touch F K = F := filter_true_of_mem hcov
  rw [htouch,show 3-1 = 2 from rfl,Nat.sub_zero] at h1
  let L := F.filter fun S ↦ 4 ≤ #S ∧ Good S
  have hLF : L ⊆ F := filter_subset _ _
  have hP : Stock.lines L 1 ⊆ F := (filter_subset _ _).trans hLF
  obtain ⟨v,h4,h5⟩ := h1 (crooked F) (crooked_sub F) (Stock.lines L 1) hP
    (legal_sub hf (union_subset (crooked_sub F) hP)) (crooked_rows F)
    (fun S hS ↦ line_unit (mem_filter.mp hS).2)
  -- Triples.
  have h6 := witness (F:=G) (C:=F.filter fun S ↦ #S = 3 ∧ Good S) hboard
    (fun T hT S hS ↦ hmG S (hsub (mem_filter.mp hS).1) T hT)
    (triple_contact (fun S hS ↦ (mem_filter.mp hS).2.1) (fun S hS ↦ (mem_filter.mp hS).2.2))
    hb h0 hK hne (fun S hS _ ↦ hc S hS)
  have htouch' : Touch (F.filter fun S ↦ #S = 3 ∧ Good S) K = F.filter fun S ↦ #S = 3 ∧ Good S :=
    filter_true_of_mem fun S hS ↦ hcov S (mem_filter.mp hS).1
  rw [htouch',← card_eq_sum_ones] at h6
  change _ ≤ 9 + ∑ _ ∈ Ico 1 #K, 6 at h6
  -- Long genuine rows.
  have h7 := long_split hf.1 hm hn (k:=4) (by decide)
  have h8 : #(Stock.lines L 1) ≤ lineCount n 4 := by
    have := pitch_len (F:=L) (d:=1) (k:=4) (hLF.trans hf.1)
      (fun S hS T hT ↦ hm S (hLF hS) T (hLF hT)) Nat.one_pos
      (fun S hS ↦ (mem_filter.mp (mem_filter.mp hS).1).2.1)
    rwa [Nat.div_one,Nat.sub_add_cancel (by omega)] at this
  have h9 := spread h8 h5 hw
  have h10 := split_rows h3
  change #L + _ ≤ #(Stock.lines L 1) + _ at h7
  change #F ≤ _ + _ + #L at h10
  omega

end Erdos272.Plano
