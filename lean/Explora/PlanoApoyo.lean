import Explora.PlanoFunciones
import Solution.WuMass

/- lem:support of D. O'Keefe (grids.tex) at weight one: crooked rows through two sites `x < y` that
   coexist with intervals through both. Wu's injection is reused as it stands in
   `Solution.Wu*`. In the presence of intervals, the trace of each crooked row on the union `J` of the
   intervals is a run through `x`, `y`; hence the site assigned to it lies outside `J` or inside the gap. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {n x g r z : ℕ} {F C P : Family} {S T I : Row}

/-- An interval with both endpoints of the gap contains all the layers. -/
lemma unit_layer (hI : Ordinary I) (hx : x ∈ I) (hy : x+g ∈ I) {b : ℕ}
    (h : Wu.Layer x g S b) : Wu.Layer x g (S ∩ I) b := by
  obtain ⟨a,c,hac,rfl⟩ := hI
  have h1 := mem_Icc.mp hx
  have h2 := mem_Icc.mp hy
  refine ⟨h.1,fun i hi ↦ mem_inter.mpr ⟨h.2 i hi,mem_Icc.mpr ?_⟩⟩
  have h3 := Nat.mul_le_mul_left (g/b) hi
  rw [Nat.div_mul_cancel h.1] at h3
  omega

/-- The trace on an interval through `x`, `x+g` is a run of the principal pitch. -/
lemma unit_trace (hI : Ordinary I) (hx : x ∈ I) (hy : x+g ∈ I) (hg : 0 < g)
    (hxS : x ∈ S) (hyS : x+g ∈ S) (hgood : Good (S ∩ I)) :
    ∃ r, Wu.Principal x g S r ∧ ∀ z ∈ S ∩ I, path x (g/r) S z := by
  obtain ⟨r,hr,hp⟩ := Wu.ap_order hg hgood (mem_inter.mpr ⟨hxS,hx⟩) (mem_inter.mpr ⟨hyS,hy⟩)
  exact ⟨r,⟨hr.1.mono inter_subset_left,fun b hb ↦ hr.2 b (unit_layer hI hx hy hb)⟩,
    fun z hz ↦ Wu.path_mono (hp z hz) inter_subset_left⟩

/-- A crooked row has some site outside its principal run. -/
lemma loose_site (hg : 0 < g) (hS : S ⊆ Icc 1 n) (hn : ¬ Good S) (hr : Wu.Principal x g S r) :
    ∃ z ∈ S, ¬ path x (g/r) S z := by
  by_contra! hp
  obtain ⟨hx,hy⟩ := Wu.layer_anchors hr.1
  have hd := Wu.pitch_pos hg hr.1.1
  obtain ⟨l,a,hl,_,_,he⟩ := paths_grid hS hx hy (by omega) hd hp
  exact hn (he.symm ▸ Wu.grid_good hd hl)

/-- If there is a principal order, no layer is missing: the first kind of bill does not occur. -/
lemma no_gap (hg : 0 < g) (hr : Wu.Principal x g S r) {p c j : ℕ} (h : Wu.Gap x g S p c j) :
    False := by
  have hcop := h.hp.coprime_iff_not_dvd.mpr (fun hh ↦
    h.hsmall.not_ge (Nat.minFac_le_of_dvd h.hp.two_le hh))
  exact h.missing (hr.1.down hg ((hcop.pow_left j).mul_dvd_of_dvd_of_dvd
    (hr.2 _ h.power) (hr.2 _ h.grid)))

/-- Upper limit for the billed rows: two for each divisor `b > 1` of the gap and each odd prime of `b`.
    It is `L_π(D)` of eq:prime-price with `π = 2`, `D` all the divisors and `w_u = 2`. -/
def bills (g : ℕ) : ℕ := ∑ b ∈ g.divisors.filter (1 < ·), 2*#(Wu.oddDivisors b)

lemma bills_lt (hg : 0 < g) : bills g + 1 ≤ g := by
  have h1 : bills g ≤ ∑ b ∈ g.divisors.filter (1 < ·), b.totient :=
    sum_le_sum fun b hb ↦ (Nat.le_add_right _ _).trans (Wu.capacity (mem_filter.mp hb).2)
  have h2 := Nat.sum_totient g
  have h3 : g.divisors.filter (¬ 1 < ·) = {1} := by
    ext b
    simp only [mem_filter,Nat.mem_divisors,mem_singleton]
    constructor
    · rintro ⟨⟨hd,_⟩,h⟩
      have := Nat.pos_of_dvd_of_pos hd hg
      omega
    · rintro rfl
      exact ⟨⟨one_dvd _,hg.ne'⟩,by omega⟩
  rw [← sum_filter_add_sum_filter_not _ (fun b ↦ 1 < b),h3,sum_singleton,Nat.totient_one] at h2
  omega

lemma billed_card (hf : IsArithInterSet n C) (hg : 0 < g)
    (hr : ∀ S ∈ C, ∃ r, Wu.Principal x g S r) : #(C.filter (Wu.Bill C x g)) ≤ bills g := by
  have h1 : ∀ S ∈ C.filter (Wu.Bill C x g), ∃ m : (_ : ℕ) × ℕ × ℕ,
      Wu.Cost C x g S m.1 m.2.1 m.2.2 ∧
      m ∈ (g.divisors.filter (1 < ·)).sigma fun b ↦ Wu.oddDivisors b ×ˢ ({0,1} : Finset ℕ) := by
    intro S hS
    obtain ⟨hS,b,p,i,hc⟩ := mem_filter.mp hS
    obtain ⟨r,hr⟩ := hr S hS
    refine ⟨⟨b,p,i⟩,hc,mem_sigma.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(hc.pay hg).2.1.1,hg.ne'⟩,(hc.pay hg).1⟩,?_⟩⟩
    rcases hc with ⟨_,c,j,_,h⟩|⟨u,z,rfl,rfl,h⟩
    · exact (no_gap hg hr h).elim
    · exact mem_product.mpr ⟨h.hp,by unfold Wu.side; split_ifs <;> simp⟩
  choose! f h2 h3 using h1
  refine (card_le_card_of_injOn f h3 ?_).trans ?_
  · intro S hS T hT he
    have h4 := (mem_filter.mp hS).1
    have h5 := (mem_filter.mp hT).1
    by_contra hn
    exact Wu.cost_unique hg h4 h5 hn (hf.2 h4 h5 hn) (h2 S hS) (he.symm ▸ h2 T hT)
  · rw [card_sigma]
    refine sum_le_sum fun b _ ↦ ?_
    rw [card_product,show #({0,1} : Finset ℕ) = 2 from rfl,Nat.mul_comm]

/-- **lem:support** for every weight, with the constant `q · bills g`. `w` is the payment of each row. -/
theorem support_paid (hf : IsArithInterSet n (C ∪ P)) (hg : 0 < g)
    (hr : ∀ S ∈ C ∪ P, x ∈ S ∧ x+g ∈ S) (hC : ∀ S ∈ C, ¬ Good S) (hP : ∀ S ∈ P, Ordinary S)
    (hne : P.Nonempty) {w : Row → ℕ} {q : ℕ} (hw : ∀ S ∈ C, w S ≤ q)
    (hl : ∀ S ∈ C, ∀ r, Wu.Principal x g S r → w S ≤ #(loose S x (g/r))) :
    ∑ S ∈ C, w S ≤ #(C.biUnion id \ P.biUnion id) + q*bills g := by
  have hfC := legal_sub hf (subset_union_left (s₁:=C) (s₂:=P))
  have htr : ∀ S ∈ C, ∀ I ∈ P, ∃ r, Wu.Principal x g S r ∧ ∀ z ∈ S ∩ I, path x (g/r) S z := by
    intro S hS I hI
    have h1 := hr S (mem_union_left _ hS)
    have h2 := hr I (mem_union_right _ hI)
    refine unit_trace (hP I hI) h2.1 h2.2 hg h1.1 h1.2
      (hf.2 (mem_union_left _ hS) (mem_union_right _ hI) ?_)
    rintro rfl
    exact hC S hS (unit_good (hP S hI))
  obtain ⟨I0,hI0⟩ := hne
  have hpr : ∀ S ∈ C, ∃ r, Wu.Principal x g S r := fun S hS ↦ by
    obtain ⟨r,h,_⟩ := htr S hS I0 hI0
    exact ⟨r,h⟩
  have hout : ∀ S ∈ C, Wu.direct C x g S ⊆ C.biUnion id \ P.biUnion id := by
    intro S hS z hz
    obtain ⟨hzS,_,r,h1,h2⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hS,hzS⟩,fun h ↦ ?_⟩
    obtain ⟨I,hI,hzI⟩ := mem_biUnion.mp h
    obtain ⟨s,h3,h4⟩ := htr S hS I hI
    exact h2 (h1.unique h3 ▸ h4 z (mem_inter.mpr ⟨hzS,hzI⟩))
  have h1 : ∑ S ∈ C.filter (Wu.Bill C x g), w S ≤ q*bills g := by
    refine (sum_le_card_nsmul _ _ q fun S hS ↦ hw S (mem_filter.mp hS).1).trans ?_
    rw [smul_eq_mul,Nat.mul_comm]
    exact Nat.mul_le_mul_left q (billed_card hfC hg hpr)
  have h2 : ∑ S ∈ C.filter (¬ Wu.Bill C x g ·), w S ≤ #(C.biUnion id \ P.biUnion id) := by
    have h3 : ∀ S ∈ C.filter (¬ Wu.Bill C x g ·), w S ≤ #(Wu.direct C x g S) := by
      intro S hS
      obtain ⟨hS,hb⟩ := mem_filter.mp hS
      obtain ⟨r,h⟩ := hpr S hS
      exact (hl S hS r h).trans (card_le_card (Wu.principal_direct h hb))
    refine (sum_le_sum h3).trans ?_
    rw [← card_biUnion fun S hS T hT hn ↦ Wu.direct_disjoint hfC hg (mem_filter.mp hS).1
      (mem_filter.mp hT).1 hn]
    refine card_le_card fun z hz ↦ ?_
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    exact hout S (mem_filter.mp hS).1 hz
  rw [← sum_filter_add_sum_filter_not C (Wu.Bill C x g),Nat.add_comm (#_)]
  exact Nat.add_le_add h1 h2

/-! ### The two statements of the article that follow -/

/-- The union of the intervals covers the gap, and hence `|J| = g+1+v`. -/
lemma hull_union {y : ℕ} (hxy : x < y) (hP : ∀ S ∈ P, Ordinary S) (hr : ∀ S ∈ P, x ∈ S ∧ y ∈ S)
    (hne : P.Nonempty) : y-x+1+overhang P x y = #(P.biUnion id) := by
  obtain ⟨I,hI⟩ := hne
  have h1 : Icc x y ⊆ P.biUnion id := by
    intro z hz
    obtain ⟨a,b,_,rfl⟩ := hP I hI
    obtain ⟨h1,h2⟩ := hr _ hI
    have h3 := mem_Icc.mp hz
    have h4 := mem_Icc.mp h1
    have h5 := mem_Icc.mp h2
    exact mem_biUnion.mpr ⟨_,hI,mem_Icc.mpr ⟨h4.1.trans h3.1,h3.2.trans h5.2⟩⟩
  have h2 := card_le_card h1
  rw [Nat.card_Icc] at h2
  unfold overhang
  omega

/-- The cost of keeping the pair is at most the number of sites outside the run. -/
lemma keep_loose (hS : S ⊆ Icc 1 n) (hg : 0 < g) (hr : Wu.Principal x g S r) :
    farKeep S {x,x+g} ≤ #(loose S x (g/r)) := by
  have hd := Wu.pitch_pos hg hr.1.1
  have h1 := Nat.pos_of_dvd_of_pos hr.1.1 hg
  obtain ⟨hx,hy⟩ := Wu.layer_anchors hr.1
  have hx' : x ∈ axis S x (g/r) := mem_filter.mpr ⟨hx,Or.inr
    ⟨0,by simp,fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj]; simpa using hx⟩⟩
  have hy' : x+g ∈ axis S x (g/r) := mem_filter.mpr ⟨hy,Or.inr
    ⟨r,by rw [Nat.div_mul_cancel hr.1.1],hr.1.2⟩⟩
  have h2 : x+g/r ∈ S := by simpa using hr.1.2 1 h1
  exact Nat.sInf_le ⟨axis S x (g/r),axis_sub _ _ _,
    insert_subset hx' (singleton_subset_iff.mpr hy'),axis_good hd hS hx h2,le_refl _⟩

lemma loose_pos (hS : S ⊆ Icc 1 n) (hg : 0 < g) (hn : ¬ Good S) (hr : Wu.Principal x g S r) :
    1 ≤ #(loose S x (g/r)) := by
  obtain ⟨z,hz,hp⟩ := loose_site hg hS hn hr
  exact card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,fun h ↦ hp (mem_filter.mp h).2⟩⟩

variable {y : ℕ}

lemma union_parts : #(C.biUnion id \ P.biUnion id) + #(P.biUnion id) = #((C ∪ P).biUnion id) := by
  rw [union_biUnion,card_sdiff_add_card]

/-- **lem:support** keeping the pair: `Σ min(q,δ_xy) ≤ V - ℓ + q·bills g`, for every `q`. -/
theorem support (hxy : x < y) (hf : IsArithInterSet n (C ∪ P)) (hr : ∀ S ∈ C ∪ P, x ∈ S ∧ y ∈ S)
    (hC : ∀ S ∈ C, ¬ Good S) (hP : ∀ S ∈ P, Ordinary S) (hne : P.Nonempty) (q : ℕ) :
    ∑ S ∈ C, min q (farKeep S {x,y}) + (y-x+1+overhang P x y) ≤
      #((C ∪ P).biUnion id) + q*bills (y-x) := by
  obtain ⟨g,rfl⟩ : ∃ g, y = x+g := ⟨y-x,by omega⟩
  have hg : 0 < g := by omega
  rw [Nat.add_sub_cancel_left]
  have h1 := support_paid hf hg hr hC hP hne (w:=fun S ↦ min q (farKeep S {x,x+g})) (q:=q)
    (fun S _ ↦ Nat.min_le_left _ _) (fun S hS r h ↦ (Nat.min_le_right _ _).trans
      (keep_loose (board_sub hf S (mem_union_left _ hS)) hg h))
  have h2 := hull_union hxy hP (fun S hS ↦ hr S (mem_union_right _ hS)) hne
  have h3 := union_parts (C:=C) (P:=P)
  rw [Nat.add_sub_cancel_left] at h2
  omega

/-- **lem:support at weight one**, in the form `SoporteUno`. -/
theorem soporte_uno : SoporteUno := by
  intro n x y C P hxy hf hr hC hP hne
  obtain ⟨g,rfl⟩ : ∃ g, y = x+g := ⟨y-x,by omega⟩
  have hg : 0 < g := by omega
  have h1 := support_paid hf hg hr hC hP hne (w:=fun _ ↦ 1) (q:=1) (fun _ _ ↦ le_refl 1)
    (fun S hS r h ↦ loose_pos (board_sub hf S (mem_union_left _ hS)) hg (hC S hS) h)
  have h2 := hull_union hxy hP (fun S hS ↦ hr S (mem_union_right _ hS)) hne
  have h3 := union_parts (C:=C) (P:=P)
  have h4 := bills_lt hg
  rw [Nat.add_sub_cancel_left] at h2
  rw [← card_eq_sum_ones] at h1
  omega

end Erdos272.Plano
