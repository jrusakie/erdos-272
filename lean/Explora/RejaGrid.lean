import Explora.RejaCargos

/- lem:grid of D. O'Keefe (grids.tex) with weights: `ω z` is what each site pays (`0` at the marks).
   The result gives the family `D` of layers and, for it, the bound without reservation in its two forms and
   the bound with a reserved row for each maximal layer. `Rejilla` is derived from this in `RejaRejilla`. -/
namespace Erdos272.Reja
open Finset Erdos272.Star
open scoped Classical

variable {n x g k q b y z L : ℕ} {T V C : Family} {S U A R₀ : Row} {ω : ℕ → ℕ} {c : Row → ℕ}

lemma load_mono {E E' : Row} (h : E ⊆ E') (u : ℕ) : load x g k q E ω u ≤ load x g k q E' ω u :=
  min_le_min_left _ (sum_le_sum_of_subset (filter_subset_filter _ h))

/-- Shared sites of the family. -/
noncomputable def rest (T : Family) (A : Row) : Row := T.biUnion (core T A)

/-- Those outside the span. -/
noncomputable def far (x g k : ℕ) (E : Row) : Row := E.filter fun z ↦ z < x ∨ x+k*g < z

/-- Counts for a terminal family when the rows of `V` are charged and `R₀` is not used. -/
lemma Terminal.total (h : Terminal n x g k T) (hV : V ⊆ T) (hc : ∀ S ∈ V, c S ≤ q)
    (hk : ∀ S ∈ V, ∀ P ⊆ core T (Check.runs x g (k+1)) S, Check.runs x g (k+1) ⊆ P → Good P →
      c S ≤ ∑ z ∈ core T (Check.runs x g (k+1)) S \ P, ω z)
    (hω : ∀ z, x < z → z < x+k*g → z ∉ Check.runs x g (k+1) → ∀ S ∈ T, ∀ U ∈ T, S ≠ U →
      z ∈ S → z ∈ U → 1 ≤ ω z)
    {R : ℕ → Prop} [DecidablePred R] (hR : ∀ S ∈ V, ∀ b, b ∣ ord T x g S → b ∉ lays T x g → R b)
    {B : Finset ℕ} (hB : B ⊆ lays T x g) (h1 : 1 ∉ B) (hBR : ∀ b ∈ B, ∀ z ∈ inner x g k b, z ∉ R₀)
    (hL : ∀ σ, Choice x g k q (lays T x g) (V.filter (· ∈ prin T x g))
      (core T (Check.runs x g (k+1))) (ord T x g) σ ω →
      ∑ S ∈ V.filter (· ∈ prin T x g), ∑ z ∈ core T (Check.runs x g (k+1)) S, σ S z ≤
        ∑ z ∈ far x g k (rest T (Check.runs x g (k+1))) \ R₀, ω z + L) :
    ∑ S ∈ V, c S + k*∑ b ∈ B, b.totient ≤
      ∑ z ∈ (rest T (Check.runs x g (k+1)) \ R₀) \ Check.runs x g (k+1), ω z +
        q*#((rim (lays T x g)).filter R) + L := by
  obtain ⟨σ,h2,h3⟩ := h.choice hV hc hk
  have h4 : ∑ S ∈ V.filter (· ∈ prin T x g), c S ≤ _ :=
    (sum_congr rfl fun S hS ↦ (h3 S hS).symm).le.trans (hL σ h2)
  have h5 := h.rim_charge hV hc R hR
  have h6 := inner_total (x:=x) (k:=k) (ω:=ω) (B:=B)
    (W:=far x g k (rest T (Check.runs x g (k+1))) \ R₀)
    (E:=(rest T (Check.runs x g (k+1)) \ R₀) \ Check.runs x g (k+1)) h.gap
    (fun b hb ↦ (Terminal.closed_sub b (hB hb))) ?_ ?_
  · rw [← sum_filter_add_sum_filter_not V (· ∈ prin T x g)]
    omega
  · intro b hb z hz
    obtain ⟨h7,h8,h9⟩ := inner_out h.gap (Terminal.closed_sub b (hB hb)) (fun he ↦ h1 (he ▸ hb)) hz
    obtain ⟨S,hS,U,hU,hn,hz',_⟩ := h.inner_core (hB hb) hz
    have h10 := hz'
    rw [core_meet (A:=Check.runs x g (k+1)) hS hU hn] at h10
    refine ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hS,(mem_inter.mp h10).1⟩,hBR b hb z hz⟩,h9⟩,
      fun hh ↦ ?_,hω z h7 h8 h9 S hS U hU hn (mem_inter.mp hz').1 (mem_inter.mp hz').2⟩
    have := (mem_filter.mp (mem_sdiff.mp hh).1).2
    omega
  · intro z hz
    obtain ⟨hz,h7⟩ := mem_sdiff.mp hz
    obtain ⟨hz,h8⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz,h7⟩,fun h9 ↦ ?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_runs.mp h9
    have h10 := Nat.mul_le_mul_left g (Nat.lt_succ_iff.mp hj)
    rw [Nat.mul_comm g k] at h10
    omega

/-- The removed, private and shared parts occupy distinct sites. -/
lemma stack (hT : T ⊆ C) (hV : V ⊆ T) (h1 : R₀ ⊆ T.biUnion id)
    (h2 : ∀ S ∈ V, ∀ z ∈ priv T A S, z ∉ R₀) :
    ∑ z ∈ (C.biUnion id \ T.biUnion id) \ A, ω z + ∑ S ∈ V, ∑ z ∈ priv T A S, ω z +
      ∑ z ∈ (rest T A \ R₀) \ A, ω z ≤ ∑ z ∈ (C.biUnion id \ R₀) \ A, ω z := by
  have h3 : ∀ z ∈ V.biUnion (priv T A), z ∈ T.biUnion id ∧ z ∉ rest T A ∧ z ∉ R₀ ∧ z ∉ A := by
    intro z hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    obtain ⟨h4,h5,h6⟩ := mem_priv.mp hz
    refine ⟨mem_biUnion.mpr ⟨S,hV hS,h4⟩,fun hh ↦ ?_,h2 S hS z hz,h5⟩
    obtain ⟨U,hU,hh⟩ := mem_biUnion.mp hh
    obtain ⟨h7,h8⟩ := mem_core.mp hh
    by_cases hn : U = S
    · subst hn
      rcases h8 with h8|⟨W,hW,hne,h8⟩
      · exact h5 h8
      · exact h6 W hW hne h8
    · exact h6 U hU hn h7
  have h4 : rest T A ⊆ T.biUnion id := biUnion_mono fun S _ ↦ core_sub
  have h5 : T.biUnion id ⊆ C.biUnion id := biUnion_subset_biUnion_of_subset_left _ hT
  rw [← sum_biUnion (fun S hS U hU hn ↦ priv_disjoint (hV hU) hn),← sum_union,← sum_union]
  · refine sum_le_sum_of_subset fun z hz ↦ ?_
    rcases mem_union.mp hz with hz|hz
    · rcases mem_union.mp hz with hz|hz
      · obtain ⟨hz,h6⟩ := mem_sdiff.mp hz
        obtain ⟨hz,h7⟩ := mem_sdiff.mp hz
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz,fun h ↦ h7 (h1 h)⟩,h6⟩
      · obtain ⟨h6,_,h7,h8⟩ := h3 z hz
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h5 h6,h7⟩,h8⟩
    · exact sdiff_subset_sdiff (sdiff_subset_sdiff (h4.trans h5) (Subset.refl _)) (Subset.refl _) hz
  · refine disjoint_left.mpr fun z hz hh ↦ ?_
    have h6 := (mem_sdiff.mp (mem_sdiff.mp hh).1).1
    rcases mem_union.mp hz with hz|hz
    · exact (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (h4 h6)
    · exact (h3 z hz).2.1 h6
  · exact disjoint_left.mpr fun z hz hh ↦ (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (h3 z hh).1

/-- What remains after pruning: a terminal family `T` with charges `c'`, and the accounts of what was paid,
    without reservation and with any row of `T` reserved. -/
structure Stripped (n x g k q : ℕ) (C : Family) (ω : ℕ → ℕ) (c : Row → ℕ) (T : Family)
    (c' : Row → ℕ) : Prop where
  sub : T ⊆ C
  ne : T.Nonempty
  term : Terminal n x g k T
  cap : ∀ S ∈ T, c' S ≤ q
  cost : ∀ S ∈ T, ∀ P ⊆ core T (Check.runs x g (k+1)) S, Check.runs x g (k+1) ⊆ P → Good P →
    c' S ≤ ∑ z ∈ core T (Check.runs x g (k+1)) S \ P, ω z
  inside : ∀ z, x < z → z < x+k*g → z ∉ Check.runs x g (k+1) → ∀ S ∈ T, ∀ U ∈ T, S ≠ U →
    z ∈ S → z ∈ U → 1 ≤ ω z
  paid : ∑ S ∈ C, c S + ∑ z ∈ rest T (Check.runs x g (k+1)) \ Check.runs x g (k+1), ω z ≤
    ∑ z ∈ C.biUnion id \ Check.runs x g (k+1), ω z + ∑ S ∈ T, c' S
  held : ∀ S ∈ T, ∑ U ∈ C.erase S, c U +
    ∑ z ∈ (rest T (Check.runs x g (k+1)) \ S) \ Check.runs x g (k+1), ω z ≤
      ∑ z ∈ (C.biUnion id \ S) \ Check.runs x g (k+1), ω z + ∑ U ∈ T.erase S, c' U

/-- The pruning of lem:grid. Either there are no rows, or all but one are paid by sites outside that one,
    or a terminal family remains. -/
theorem strip (hf : IsArithInterSet n C) (hg : 0 < g) (hk : 1 ≤ k)
    (hA : ∀ S ∈ C, Check.runs x g (k+1) ⊆ S) (hc : ∀ S ∈ C, c S ≤ q)
    (hd : ∀ S ∈ C, ∀ P ⊆ S, Check.runs x g (k+1) ⊆ P → Good P → c S ≤ ∑ z ∈ S \ P, ω z)
    (hω : ∀ z, x < z → z < x+k*g → z ∉ Check.runs x g (k+1) → ∀ S ∈ C, ∀ U ∈ C, S ≠ U →
      z ∈ S → z ∈ U → 1 ≤ ω z) :
    C = ∅ ∨ (∃ S₀ ∈ C, ∑ S ∈ C.erase S₀, c S ≤
      ∑ z ∈ (C.biUnion id \ S₀) \ Check.runs x g (k+1), ω z) ∨
      ∃ T c', Stripped n x g k q C ω c T c' := by
  rcases C.eq_empty_or_nonempty with h0|h0
  · exact Or.inl h0
  right
  set A := Check.runs x g (k+1) with hAdef
  obtain ⟨T,hT,h1,h2,h3⟩ := peel A ω c C
  rcases T.eq_empty_or_nonempty with hT0|hT0
  · exact Or.inl (h3 hT0 h0)
  right
  have hsplit : ∀ S, ∀ P ⊆ core T A S, ∑ z ∈ S \ P, ω z =
      ∑ z ∈ priv T A S, ω z + ∑ z ∈ core T A S \ P, ω z := by
    intro S P hP
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ ↦ rfl
      rw [← sdiff_priv] at hP ⊢
      ext z
      simp only [mem_sdiff,mem_union]
      refine ⟨fun ⟨h4,h5⟩ ↦ ?_,?_⟩
      · by_cases h6 : z ∈ priv T A S
        · exact Or.inl h6
        · exact Or.inr ⟨⟨h4,h6⟩,h5⟩
      · rintro (h4|h4)
        · exact ⟨priv_sub h4,fun h5 ↦ (mem_sdiff.mp (hP h5)).2 h4⟩
        · exact ⟨h4.1.1,h4.2⟩
    · rw [← sdiff_priv]
      exact disjoint_left.mpr fun z h4 h5 ↦ (mem_sdiff.mp (mem_sdiff.mp h5).1).2 h4
  have h : Terminal n x g k T := ⟨legal_sub hf hT,hg,hk,fun S hS ↦ hA S (hT hS),fun S hS hh ↦ by
    have h4 := hd S (hT hS) _ core_sub (fun z hz ↦ mem_core.mpr ⟨hA S (hT hS) hz,Or.inl hz⟩) hh
    rw [hsplit S _ (Subset.refl _),sdiff_self,bot_eq_empty,sum_empty,Nat.add_zero] at h4
    exact (h1 S hS).not_ge h4⟩
  have hpaid : ∀ V ⊆ T, ∑ S ∈ V, c S ≤
      ∑ S ∈ V, ∑ z ∈ priv T A S, ω z + ∑ S ∈ V, (c S-∑ z ∈ priv T A S, ω z) := by
    intro V _
    rw [← sum_add_distrib]
    exact sum_le_sum fun S _ ↦ by omega
  refine ⟨T,fun S ↦ c S-∑ z ∈ priv T A S, ω z,hT,hT0,h,fun S hS ↦ (Nat.sub_le _ _).trans (hc S (hT hS)),
    ?_,fun z h4 h5 h6 S hS U hU ↦ hω z h4 h5 h6 S (hT hS) U (hT hU),?_,?_⟩
  · intro S hS P hP hAP hG
    have h4 := hd S (hT hS) P (hP.trans core_sub) hAP hG
    rw [hsplit S P hP] at h4
    exact Nat.sub_le_iff_le_add'.mpr h4
  · have h4 := stack (ω:=ω) (A:=A) (R₀:=∅) hT (Subset.refl T) (empty_subset _)
      (fun _ _ _ _ ↦ notMem_empty _)
    have h5 := hpaid T (Subset.refl T)
    have h6 : ∑ S ∈ C, c S = ∑ S ∈ C \ T, c S + ∑ S ∈ T, c S := (sum_sdiff hT).symm
    rw [sdiff_empty (s:=C.biUnion id),sdiff_empty] at h4
    rw [← hAdef]
    omega
  · intro S hS
    have h4 := stack (ω:=ω) (A:=A) (R₀:=S) hT (erase_subset S T)
      (fun z hz ↦ mem_biUnion.mpr ⟨S,hS,hz⟩)
      (fun U hU z hz ↦ (mem_priv.mp hz).2.2 S hS (mem_erase.mp hU).1.symm)
    have h5 := hpaid (T.erase S) (erase_subset S T)
    have h6 : ∑ U ∈ C.erase S, c U = ∑ U ∈ C \ T, c U + ∑ U ∈ T.erase S, c U := by
      have h8 := add_sum_erase C c (hT hS)
      have h9 := add_sum_erase T c hS
      have h10 : ∑ S ∈ C, c S = ∑ S ∈ C \ T, c S + ∑ S ∈ T, c S := (sum_sdiff hT).symm
      omega
    rw [← hAdef]
    omega

/-- Bound with the row `S`, of order `y`, reserved: the others do not pay with its sites. -/
def Saved (x g k q : ℕ) (C : Family) (ω : ℕ → ℕ) (c : Row → ℕ) (D : Finset ℕ) (S : Row) (y : ℕ) :
    Prop :=
  ∑ U ∈ C.erase S, c U + k*∑ b ∈ D.filter (¬ · ∣ y), b.totient ≤
    ∑ z ∈ (C.biUnion id \ S) \ Check.runs x g (k+1), ω z + q*#((rim D).filter (¬ · ∣ y)) +
      ∑ u ∈ D, load x g k q (C.biUnion id) ω u*cover D u y

/-- The bounds of lem:grid for a set of layers `D`. -/
structure Bound (x g k q : ℕ) (C : Family) (ω : ℕ → ℕ) (c : Row → ℕ) (D : Finset ℕ) : Prop where
  closed : Closed g D
  full : ∀ b ∈ D, ∃ S ∈ C, ∃ U ∈ C, S ≠ U ∧ ∀ i ≤ k*b, x+g/b*i ∈ S ∩ U
  prime : ∀ π, ∑ S ∈ C, c S + k*∑ b ∈ D.erase 1, b.totient ≤
    ∑ z ∈ C.biUnion id \ Check.runs x g (k+1), ω z + q*#(rim D) +
      ∑ u ∈ D, load x g k q (C.biUnion id) ω u*#(D.filter fun p ↦ p.Prime ∧ p ≠ π ∧ u*p ∈ D)
  plain : ∑ S ∈ C, c S + k*∑ b ∈ D.erase 1, b.totient ≤
    ∑ z ∈ C.biUnion id \ Check.runs x g (k+1), ω z + q*#(rim D) +
      ∑ u ∈ D, load x g k q (C.biUnion id) ω u*cover D u 0
  kept : ∀ v ∈ D, (∀ w ∈ D, v ∣ w → w = v) → ∃ S ∈ C, ∃ U ∈ C, ∃ y ∈ orders D v, ∃ t ∈ orders D v,
    Nat.gcd y t = v ∧ Saved x g k q C ω c D S y ∧ Saved x g k q C ω c D U t

variable {c' : Row → ℕ}

/-- The bounds for a pruned family, with `D` its layers. -/
theorem Stripped.bound (hs : Stripped n x g k q C ω c T c') :
    Bound x g k q C ω c (lays T x g) := by
  obtain ⟨hT,hT0,h,hq,hcost,hω',hpaid,hheld⟩ := hs
  have hg := h.gap
  set A := Check.runs x g (k+1) with hAdef
  have hfar : far x g k (rest T A) ⊆ C.biUnion id := (filter_subset _ _).trans
    ((biUnion_mono fun S _ ↦ core_sub).trans (biUnion_subset_biUnion_of_subset_left _ hT))
  have hE : ∀ V ⊆ T, ∀ σ, Choice x g k q (lays T x g) (V.filter (· ∈ prin T x g)) (core T A)
      (ord T x g) σ ω → ∀ S ∈ V.filter (· ∈ prin T x g), ∀ z ∈ core T A S, σ S z ≠ 0 →
      z ∈ far x g k (rest T A) := fun V hV σ hσ S hS z hz h4 ↦
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hV (mem_filter.mp hS).1,hz⟩,(hσ.out S hS z hz h4).1⟩
  have hrim : (rim (lays T x g)).filter (fun _ ↦ True) = rim (lays T x g) := filter_true_of_mem fun _ _ ↦ trivial
  have hwhole : ∀ L, (∀ σ, Choice x g k q (lays T x g) (T.filter (· ∈ prin T x g)) (core T A)
      (ord T x g) σ ω → ∑ S ∈ T.filter (· ∈ prin T x g), ∑ z ∈ core T A S, σ S z ≤
        ∑ z ∈ far x g k (rest T A) \ ∅, ω z + L) →
      ∑ S ∈ C, c S + k*∑ b ∈ (lays T x g).erase 1, b.totient ≤
        ∑ z ∈ C.biUnion id \ A, ω z + q*#(rim (lays T x g)) + L := by
    intro L hL
    have h4 := h.total (Subset.refl T) hq hcost hω' (R:=fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
      (erase_subset 1 _) (fun h ↦ (mem_erase.mp h).1 rfl) (R₀:=∅) (fun _ _ _ _ ↦ notMem_empty _) hL
    rw [hrim,← hAdef,sdiff_empty] at h4
    omega
  refine ⟨h.closed hT0,fun b hb ↦ ?_,fun π ↦ ?_,?_,fun v hv hmax ↦ ?_⟩
  · obtain ⟨S,hS,U,hU,hn,_,h4⟩ := h.full hb
    exact ⟨S,hT hS,U,hT hU,hn,h4⟩
  · refine hwhole _ fun σ hσ ↦ ?_
    rw [sdiff_empty]
    exact (choice_prime hσ π (hE T (Subset.refl T) σ hσ)).trans (Nat.add_le_add_left
      (sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (load_mono hfar u)) _)
  · refine hwhole _ fun σ hσ ↦ ?_
    exact (choice_cover hσ (R₀:=∅) (y:=0) (fun S _ z hz ↦ (notMem_empty z (mem_inter.mp hz).2).elim)
      (hE T (Subset.refl T) σ hσ)).trans (Nat.add_le_add_left
      (sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (load_mono hfar u)) _)
  · have hsave : ∀ S ∈ T, Saved x g k q C ω c (lays T x g) S (ord T x g S) := by
      intro S hS
      have h4 := h.total (erase_subset S T) (fun U hU ↦ hq U (mem_erase.mp hU).2)
        (fun U hU ↦ hcost U (mem_erase.mp hU).2) hω' (R:=(¬ · ∣ ord T x g S))
        (fun U hU b h4 h5 h6 ↦ h5 (h.common (mem_erase.mp hU).2 hS (mem_erase.mp hU).1 h4 h6))
        (filter_subset (¬ · ∣ ord T x g S) _) (fun h ↦ (mem_filter.mp h).2 (one_dvd _)) (R₀:=S)
        (fun b hb z hz h4 ↦ by
          obtain ⟨hb,h5⟩ := mem_filter.mp hb
          obtain ⟨_,_,_,_,_,_,h6⟩ := h.inner_core hb hz
          exact h5 (h6 S hS h4))
        (L:=∑ u ∈ lays T x g, load x g k q (C.biUnion id) ω u*cover (lays T x g) u (ord T x g S))
        (fun σ hσ ↦ (choice_cover hσ (R₀:=S) (y:=ord T x g S) (fun U hU z hz ↦ by
            obtain ⟨hU,_⟩ := mem_filter.mp hU
            obtain ⟨hn,hU⟩ := mem_erase.mp hU
            have h5 : core T A U ∩ S = U ∩ S := by
              refine Subset.antisymm (inter_subset_inter core_sub (Subset.refl _)) fun w hw ↦ ?_
              obtain ⟨h6,h7⟩ := mem_inter.mp hw
              exact mem_inter.mpr ⟨mem_core.mpr ⟨h6,Or.inr ⟨S,hS,hn.symm,h7⟩⟩,h7⟩
            rw [h5] at hz ⊢
            exact (h.principal hU hS hn).2 z hz) (hE _ (erase_subset S T) σ hσ)).trans
          (Nat.add_le_add_left (sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (load_mono hfar u)) _))
      have h5 := hheld S hS
      unfold Saved
      rw [← hAdef] at h4 ⊢
      omega
    obtain ⟨S,hS,U,hU,hn,hl,_⟩ := h.full hv
    have h4 := (h.principal hS hU hn).1
    have h5 : Nat.gcd (ord T x g S) (ord T x g U) = v := hmax _
      (mem_biUnion.mpr ⟨S,hS,h.gcd_lay hS hU hn⟩) (h4.2 v hl)
    have h6 : ∀ W ∈ T, v ∣ ord T x g W → ord T x g W ∈ orders (lays T x g) v := by
      intro W hW hd
      have h7 : (lays T x g).filter (· ∣ ord T x g W) = lay T x g W := by
        ext b; rw [mem_filter,h.lay_iff hW]
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ord_lcm hW,fun h8 ↦ ?_⟩,hd,by rw [h7]; rfl⟩
      have h9 := lcm_lays_dvd (T:=T) (x:=x) (g:=g)
      rw [h8,zero_dvd_iff] at h9
      exact hg.ne' h9
    exact ⟨S,hT hS,U,hT hU,_,h6 S hS (h5 ▸ Nat.gcd_dvd_left _ _),_,h6 U hU (h5 ▸ Nat.gcd_dvd_right _ _),
      h5,hsave S hS,hsave U hU⟩

/-- **lem:grid** with weights. Either the family is empty, or all rows but one are paid by sites outside
    that one, or the bounds hold for some set of layers `D`. -/
theorem grid (hf : IsArithInterSet n C) (hg : 0 < g) (hk : 1 ≤ k)
    (hA : ∀ S ∈ C, Check.runs x g (k+1) ⊆ S) (hc : ∀ S ∈ C, c S ≤ q)
    (hd : ∀ S ∈ C, ∀ P ⊆ S, Check.runs x g (k+1) ⊆ P → Good P → c S ≤ ∑ z ∈ S \ P, ω z)
    (hω : ∀ z, x < z → z < x+k*g → z ∉ Check.runs x g (k+1) → ∀ S ∈ C, ∀ U ∈ C, S ≠ U →
      z ∈ S → z ∈ U → 1 ≤ ω z) :
    C = ∅ ∨ (∃ S₀ ∈ C, ∑ S ∈ C.erase S₀, c S ≤
      ∑ z ∈ (C.biUnion id \ S₀) \ Check.runs x g (k+1), ω z) ∨ ∃ D, Bound x g k q C ω c D := by
  rcases strip hf hg hk hA hc hd hω with h|h|⟨T,c',h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_,h.bound⟩)

end Erdos272.Reja
