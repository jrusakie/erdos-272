import Explora.PlanoBase

/- lem:witness of the article of D. O'Keefe (prices.tex), with the first-contact bound as a
   parameter. In this way it serves for any weight `q`, for the two alternatives of the minimum in eq:first
   and for counting genuine rows. `PlanoAhorro` and `PlanoVacio` derive from it the upper range of the two
   leaves with `H₃ = ∅`, without enumerating positions. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F G C : Family} {n b u h x y t : ℕ} {S T K A D X : Row} {c : Row → ℕ} {V : ℕ → ℕ → ℕ}

/-- Chosen rows that meet `K`. -/
noncomputable def Touch (C : Family) (K : Row) : Family := C.filter fun S ↦ (S ∩ K).Nonempty

/-- Interface for eq:first: `V i t` bounds the charge of the chosen rows through a site `x` that
    avoid `i` given sites and meet a list of at most `t` sites. -/
def FirstContact (n : ℕ) (C : Family) (c : Row → ℕ) (V : ℕ → ℕ → ℕ) : Prop :=
  ∀ x ∈ Icc 1 n, ∀ X ⊆ Icc 1 n, ∀ A ⊆ Icc 1 n, x ∉ X → x ∉ A → Disjoint A X → ∀ t, #A ≤ t →
    ∑ S ∈ C with x ∈ S ∧ Disjoint S X ∧ (S ∩ A).Nonempty, c S ≤ V #X t

lemma mem_touch : S ∈ Touch C K ↔ S ∈ C ∧ (S ∩ K).Nonempty := mem_filter

/-! ### Subadditive measures

The proof of lem:witness only uses that the charge is monotone and subadditive, so it is written
once for any measure with two budgets: number of slots and total capacity. Sums of weights
are one case (`Medida.suma`); the saving by intervals of `PlanoAhorro` is another. -/

/-- `μ A k U` says that `A` fits in `k` slots with total capacity `U`. -/
structure Medida (μ : Family → ℕ → ℕ → Prop) : Prop where
  mono : ∀ ⦃A B : Family⦄ ⦃k l U W : ℕ⦄, A ⊆ B → k ≤ l → U ≤ W → μ B k U → μ A l W
  union : ∀ ⦃A B : Family⦄ ⦃k l U W : ℕ⦄, μ A k U → μ B l W → μ (A ∪ B) (k+l) (U+W)

lemma Medida.suma (c : Row → ℕ) : Medida fun A _ U ↦ ∑ S ∈ A, c S ≤ U where
  mono _ _ _ _ _ _ h _ h1 h2 := (sum_le_sum_of_subset h).trans (h2.trans h1)
  union _ _ _ _ _ _ h1 h2 :=
    (Nat.le_add_right _ _).trans (sum_union_inter.le.trans (Nat.add_le_add h1 h2))

/-- `FirstContact` for an arbitrary measure: a list of `t` sites occupies `t` slots. -/
def Contacto (n : ℕ) (C : Family) (μ : Family → ℕ → ℕ → Prop) (V : ℕ → ℕ → ℕ) : Prop :=
  ∀ x ∈ Icc 1 n, ∀ X ⊆ Icc 1 n, ∀ A ⊆ Icc 1 n, x ∉ X → x ∉ A → Disjoint A X → ∀ t, #A ≤ t →
    μ (C.filter fun S ↦ x ∈ S ∧ Disjoint S X ∧ (S ∩ A).Nonempty) t (V #X t)

variable {μ : Family → ℕ → ℕ → Prop} {k U : ℕ}

/-- One more site: the new rows avoid the previous ones and meet what is left of its omitter. -/
lemma touch_step (hμ : Medida μ) (hV : Contacto n C μ V) (hm : ∀ S ∈ C, (S ∩ T).Nonempty)
    (hA : A ⊆ Icc 1 n) (hy : y ∈ Icc 1 n) (hyA : y ∉ A) (hT : T ⊆ Icc 1 n) (hyT : y ∉ T)
    (hc : #T ≤ b) (hi : (T ∩ A).Nonempty) (h0 : μ (Touch C A) k U) :
    μ (Touch C (insert y A)) (k+(b-1)) (U + V #A (b-1)) := by
  have hc' : #(T \ A) ≤ b-1 := by
    have h1 := card_sdiff_add_card_inter T A
    have h2 := card_pos.mpr hi
    omega
  have h := hV y hy A hA (T \ A) (sdiff_subset.trans hT) hyA
    (fun h ↦ hyT (mem_sdiff.mp h).1) sdiff_disjoint _ hc'
  refine hμ.mono ?_ (le_refl _) (le_refl _) (hμ.union h0 h)
  intro S hS
  obtain ⟨hS,z,hz⟩ := mem_touch.mp hS
  obtain ⟨hzS,hzA⟩ := mem_inter.mp hz
  by_cases hd : Disjoint S A
  · refine mem_union_right _ (mem_filter.mpr ⟨hS,?_,hd,?_⟩)
    · rcases mem_insert.mp hzA with he|he
      · exact he ▸ hzS
      · exact absurd he (disjoint_left.mp hd hzS)
    · obtain ⟨w,hw⟩ := hm S hS
      obtain ⟨hw,hw'⟩ := mem_inter.mp hw
      exact ⟨w,mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨hw',disjoint_left.mp hd hw⟩⟩⟩
  · refine mem_union_left _ (mem_touch.mpr ⟨hS,?_⟩)
    exact nonempty_iff_ne_empty.mpr (fun he ↦ hd (disjoint_iff_inter_eq_empty.mpr he))

lemma touch_many (hμ : Medida μ) (hV : Contacto n C μ V) (hf : ∀ T ∈ F, T ⊆ Icc 1 n)
    (hm : ∀ T ∈ F, ∀ S ∈ C, (S ∩ T).Nonempty) (hA : A ⊆ Icc 1 n) (hD : D ⊆ Icc 1 n)
    (hd : Disjoint A D)
    (ho : ∀ y ∈ D, ∃ T ∈ F, #T ≤ b ∧ y ∉ T ∧ (T ∩ A).Nonempty) (h0 : μ (Touch C A) k U) :
    μ (Touch C (A ∪ D)) (k + #D*(b-1)) (U + ∑ i ∈ Ico #A (#A+#D), V i (b-1)) := by
  induction D using Finset.induction_on with
  | empty => simpa using h0
  | @insert y D hy ih =>
    obtain ⟨h1,h2⟩ := disjoint_insert_right.mp hd
    have hD' := (subset_insert y D).trans hD
    have h3 := ih hD' h2 (fun z hz ↦ ho z (mem_insert_of_mem hz))
    obtain ⟨T,hT,hTc,hyT,hTA⟩ := ho y (mem_insert_self _ _)
    have h4 := touch_step hμ hV (hm T hT) (union_subset hA hD') (hD (mem_insert_self _ _))
      (by simp only [mem_union,not_or]; exact ⟨h1,hy⟩) (hf T hT) hyT hTc
      (hTA.mono (inter_subset_inter_left subset_union_left)) h3
    rw [union_insert,card_insert_of_notMem hy,← Nat.add_assoc,
      sum_Ico_succ_top (Nat.le_add_right _ _),Nat.add_mul,Nat.one_mul]
    rw [card_union_of_disjoint h2] at h4
    exact hμ.mono (Subset.refl _) (by omega) (by omega) h4

/-- **lem:witness** for an arbitrary measure. `r ≤ b`, `s ≤ u`, and `K` meets every row of size
    at most `b`: the chosen rows that meet `K` fit in `u + (|K|-1)(b-1)` slots with
    capacity `V₀(u) + Σ_{0<i<|K|} V_i(b-1)`. The chosen rows and the witnesses may belong to
    different families: it is enough that they meet. -/
theorem witness_rel (hμ : Medida μ) (hf : ∀ T ∈ F, T ⊆ Icc 1 n)
    (hm : ∀ T ∈ F, ∀ S ∈ C, (S ∩ T).Nonempty)
    (hV : Contacto n C μ V) (hb : #(Common n F b) ≤ 1) (hu : Common n F u = ∅)
    (hK : K ⊆ Icc 1 n) (hne : K.Nonempty) (hc : ∀ S ∈ F, #S ≤ b → (S ∩ K).Nonempty) :
    μ (Touch C K) (u + (#K-1)*(b-1)) (V 0 u + ∑ i ∈ Ico 1 #K, V i (b-1)) := by
  let L : ℕ → Family := fun z ↦ F.filter fun S ↦ #S ≤ b ∧ z ∈ S
  have hL : ∀ z S, S ∈ L z ↔ S ∈ F ∧ #S ≤ b ∧ z ∈ S := fun _ _ ↦ mem_filter
  obtain ⟨x,hx,hmax⟩ := exists_max_image K (fun z ↦ #(L z)) hne
  -- Every site with another list of short rows has a short omitter through `x`.
  have hside : ∀ y ∈ K, L y ≠ L x → ∃ T ∈ F, #T ≤ b ∧ y ∉ T ∧ x ∈ T := by
    intro y hy hn
    have hs : ¬ L x ⊆ L y := fun hs ↦ hn (eq_of_subset_of_card_le hs (hmax y hy)).symm
    obtain ⟨T,h1,h2⟩ := not_subset.mp hs
    obtain ⟨h3,h4,h5⟩ := (hL _ _).mp h1
    exact ⟨T,h3,h4,fun h ↦ h2 ((hL _ _).mpr ⟨h3,h4,h⟩),h5⟩
  -- The first site.
  have h0 : μ (Touch C {x}) u (V 0 u) := by
    have : ∃ T ∈ F, #T ≤ u ∧ x ∉ T := by
      by_contra! he
      exact notMem_empty x (hu ▸ mem_common.mpr ⟨hK hx,fun S hS h ↦ he S hS h⟩)
    obtain ⟨T,hT,hTc,hxT⟩ := this
    have := hV x (hK hx) ∅ (empty_subset _) T (hf T hT) (notMem_empty _) hxT
      (disjoint_empty_right _) u hTc
    rw [card_empty] at this
    refine hμ.mono ?_ (le_refl _) (le_refl _) this
    intro S hS
    obtain ⟨hS,z,hz⟩ := mem_touch.mp hS
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    rw [mem_singleton.mp hz'] at hz
    exact mem_filter.mpr ⟨hS,hz,disjoint_empty_right _,hm T hT S hS⟩
  by_cases hall : ∀ y ∈ K.erase x, L y ≠ L x
  · have h1 := touch_many hμ hV hf hm (singleton_subset_iff.mpr (hK hx))
      ((erase_subset x K).trans hK) (disjoint_singleton_left.mpr (notMem_erase x K))
      (fun y hy ↦ by
        obtain ⟨T,h1,h2,h3,h4⟩ := hside y (mem_of_mem_erase hy) (hall y hy)
        exact ⟨T,h1,h2,h3,x,mem_inter.mpr ⟨h4,mem_singleton_self x⟩⟩) h0
    rw [← insert_eq,insert_erase hx,card_singleton,card_erase_of_mem hx] at h1
    have := card_pos.mpr hne
    rw [show 1+(#K-1) = #K by omega] at h1
    exact h1
  · push Not at hall
    obtain ⟨w,hw,hwx⟩ := hall
    obtain ⟨hwne,hwK⟩ := mem_erase.mp hw
    -- `x` is not common to the short rows, since `w` would then be common as well.
    have : ∃ R ∈ F, #R ≤ b ∧ x ∉ R := by
      by_contra! he
      have h1 : x ∈ Common n F b := mem_common.mpr ⟨hK hx,fun S hS h ↦ he S hS h⟩
      have h2 : w ∈ Common n F b := mem_common.mpr ⟨hK hwK,fun S hS h ↦
        ((hL w S).mp (hwx ▸ (hL x S).mpr ⟨hS,h,he S hS h⟩)).2.2⟩
      exact hwne (card_le_one.mp hb _ h2 _ h1)
    obtain ⟨R,hR,hRc,hxR⟩ := this
    obtain ⟨z,hz⟩ := hc R hR hRc
    obtain ⟨hzR,hzK⟩ := mem_inter.mp hz
    have hzx : z ≠ x := fun e ↦ hxR (e ▸ hzR)
    have hLz : L z ≠ L x := fun e ↦ hxR ((hL x R).mp (e ▸ (hL z R).mpr ⟨hR,hRc,hzR⟩)).2.2
    obtain ⟨T,h1,h2,h3,h4⟩ := hside z hzK hLz
    have h5 := touch_step hμ hV (hm T h1) (singleton_subset_iff.mpr (hK hx)) (hK hzK)
      (by simpa using hzx) (hf T h1) h3 h2 ⟨x,mem_inter.mpr ⟨h4,mem_singleton_self x⟩⟩ h0
    have hsub : ({z,x} : Row) ⊆ K := insert_subset hzK (singleton_subset_iff.mpr hx)
    have h6 := touch_many hμ hV hf hm (hsub.trans hK) ((sdiff_subset (t:={z,x})).trans hK)
      disjoint_sdiff (fun y hy ↦ by
        obtain ⟨hyK,_⟩ := mem_sdiff.mp hy
        by_cases he : L y = L x
        · refine ⟨R,hR,hRc,fun h ↦ hxR ?_,z,mem_inter.mpr ⟨hzR,by simp⟩⟩
          exact ((hL x R).mp (he ▸ (hL y R).mpr ⟨hR,hRc,h⟩)).2.2
        · obtain ⟨T,h1,h2,h3,h4⟩ := hside y hyK he
          exact ⟨T,h1,h2,h3,x,mem_inter.mpr ⟨h4,by simp⟩⟩) h5
    have h7 : #({z,x} : Row) = 2 := card_pair hzx
    have h8 : 2 ≤ #K := h7 ▸ card_le_card hsub
    rw [union_sdiff_of_subset hsub,card_sdiff_of_subset hsub,h7,
      show 2+(#K-2) = #K by omega,card_singleton] at h6
    have h9 := sum_eq_sum_Ico_succ_bot (show 1 < #K by omega) (fun i ↦ V i (b-1))
    rw [show 1+1 = 2 from rfl] at h9
    refine hμ.mono (Subset.refl _) ?_ (by omega) h6
    obtain ⟨r,hr⟩ : ∃ r, #K = r+2 := ⟨#K-2,by omega⟩
    rw [hr,Nat.add_sub_cancel,show r+2-1 = r+1 by omega,Nat.add_mul,Nat.one_mul]
    omega

/-- **lem:witness** with sums of weights, as it is cited in the article. -/
theorem witness (hf : ∀ T ∈ F, T ⊆ Icc 1 n) (hm : ∀ T ∈ F, ∀ S ∈ C, (S ∩ T).Nonempty)
    (hV : FirstContact n C c V) (hb : #(Common n F b) ≤ 1) (hu : Common n F u = ∅)
    (hK : K ⊆ Icc 1 n) (hne : K.Nonempty) (hc : ∀ S ∈ F, #S ≤ b → (S ∩ K).Nonempty) :
    ∑ S ∈ Touch C K, c S ≤ V 0 u + ∑ i ∈ Ico 1 #K, V i (b-1) :=
  witness_rel (Medida.suma c) hf hm
    (fun x hx X hX A hA h1 h2 h3 t ht ↦ hV x hx X hX A hA h1 h2 h3 t ht) hb hu hK hne hc

/-! ### The two first-contact bounds used here -/

/-- Crooked rows, counted one by one: `V_i(t) = contact (n-i) t`. -/
theorem crooked_contact (hf : IsArithInterSet n C) (hn : ∀ S ∈ C, ¬ Good S) :
    FirstContact n C (fun _ ↦ 1) (fun i t ↦ contact (n-i) t) := by
  intro x hx X hX A hA hxX hxA hd t ht
  rw [← card_eq_sum_ones]
  have hs : C.filter (fun S ↦ x ∈ S ∧ Disjoint S X ∧ (S ∩ A).Nonempty) ⊆ C := filter_subset _ _
  have h := first_contact (E:=Icc 1 n \ X) (A:=A) (h:=x) (legal_sub hf hs) (fun S h ↦ hn S (hs h))
    (fun S h ↦ subset_sdiff.mpr ⟨board_sub hf S (hs h),(mem_filter.mp h).2.2.1⟩)
    (mem_sdiff.mpr ⟨hx,hxX⟩) (subset_sdiff.mpr ⟨hA,hd⟩) hxA
    (fun S h ↦ (mem_filter.mp h).2.1) (fun S h ↦ (mem_filter.mp h).2.2.2)
  rw [card_sdiff_of_subset hX,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact h.trans (contact_mono _ ht)

/-- The positions of a pair determine the progression: at most `C(j,2)`
    progressions of `j` terms pass through two sites. -/
lemma ap_through {j : ℕ} (hj : 3 ≤ j) (hxy : x ≠ y) (hc : ∀ S ∈ C, #S = j) (hg : ∀ S ∈ C, Good S)
    (hx : ∀ S ∈ C, x ∈ S) (hy : ∀ S ∈ C, y ∈ S) : #C ≤ j.choose 2 := by
  wlog h : x < y generalizing x y
  · exact this hxy.symm hy hx (by omega)
  have key : ∀ S ∈ C, ∃ a d i m, 0 < d ∧ (∀ z, z ∈ S ↔ ∃ r < j, a+d*r=z) ∧
      a+d*i=x ∧ a+d*m=y ∧ i < m ∧ m < j := by
    intro S hS
    obtain ⟨d,hd,_,a,ha⟩ := Stock.line_exists (hj.trans (hc S hS).ge) (hg S hS)
    rw [hc S hS] at ha
    obtain ⟨i,_,h1⟩ := (ha _).mp (hx S hS)
    obtain ⟨m,hm,h2⟩ := (ha _).mp (hy S hS)
    refine ⟨a,d,i,m,hd,ha,h1,h2,?_,hm⟩
    by_contra hu
    have := Nat.mul_le_mul_left d (not_lt.mp hu)
    omega
  choose! a d i m hd ha h1 h2 h3 h4 using key
  rw [← card_range j,← card_powersetCard]
  refine card_le_card_of_injOn (fun S ↦ {i S,m S}) (fun S hS ↦ mem_powersetCard.mpr ⟨?_,?_⟩) ?_
  · exact insert_subset (mem_range.mpr ((h3 S hS).trans (h4 S hS)))
      (singleton_subset_iff.mpr (mem_range.mpr (h4 S hS)))
  · exact card_pair (h3 S hS).ne
  · intro S hS T hT he
    change ({i S,m S} : Row) = {i T,m T} at he
    have e1 : i S ∈ ({i T,m T} : Row) := he ▸ mem_insert_self _ _
    have e2 : m S ∈ ({i T,m T} : Row) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    have e3 := h3 S hS
    have e4 := h3 T hT
    simp only [mem_insert,mem_singleton] at e1 e2
    have e5 : i S = i T := by omega
    have e6 : m S = m T := by omega
    have e7 : d S = d T := by
      have hw : ∀ R ∈ C, d R*(m R-i R) = y-x := fun R hR ↦ by
        have := h1 R hR
        have := h2 R hR
        rw [Nat.mul_sub]
        omega
      have h5 := hw S hS
      rw [e5,e6,← hw T hT] at h5
      exact Nat.eq_of_mul_eq_mul_right (by omega) h5
    have e8 : a S = a T := by
      have h5 := h1 S hS
      have h6 := h1 T hT
      rw [e5,e7] at h5
      omega
    ext z
    rw [ha S hS,ha T hT,e7,e8]

/-- Genuine triples: at most three for each site of the list. -/
theorem triple_contact (h3 : ∀ S ∈ C, #S = 3) (hg : ∀ S ∈ C, Good S) :
    FirstContact n C (fun _ ↦ 1) (fun _ t ↦ 3*t) := by
  intro x _ X _ A _ _ hxA _ t ht
  rw [← card_eq_sum_ones]
  have hsub : C.filter (fun S ↦ x ∈ S ∧ Disjoint S X ∧ (S ∩ A).Nonempty) ⊆
      A.biUnion fun y ↦ C.filter fun S ↦ x ∈ S ∧ y ∈ S := by
    intro S hS
    obtain ⟨hS,h1,_,y,hy⟩ := mem_filter.mp hS
    obtain ⟨h2,h3⟩ := mem_inter.mp hy
    exact mem_biUnion.mpr ⟨y,h3,mem_filter.mpr ⟨hS,h1,h2⟩⟩
  have hb : ∀ y ∈ A, #(C.filter fun S ↦ x ∈ S ∧ y ∈ S) ≤ 3 := by
    intro y hy
    exact ap_through (le_refl 3) (fun e : x = y ↦ hxA (e ▸ hy)) (fun S h ↦ h3 S (mem_filter.mp h).1)
      (fun S h ↦ hg S (mem_filter.mp h).1) (fun S h ↦ (mem_filter.mp h).2.1)
      (fun S h ↦ (mem_filter.mp h).2.2)
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 3 hb).trans ?_)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left 3 ht

/-! ### Counting the genuine rows of four or more sites -/

/-- `Σ_d S(⌈n/d⌉,k)` over the possible pitches. -/
def stockLen (n k : ℕ) : ℕ := ∑ i ∈ range ((n-1)/2), lineCount ((n-1)/(i+1)+1) k

/-- Count by pitches that keeps the intervals (pitch one) apart, so that they can be discounted later. -/
lemma long_split (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F) (hn : 3 ≤ n) {k : ℕ} (hk : 3 ≤ k) :
    #(F.filter fun S ↦ k ≤ #S ∧ Good S) + lineCount n k ≤
      #(Stock.lines (F.filter fun S ↦ k ≤ #S ∧ Good S) 1) + stockLen n k := by
  let G := F.filter fun S ↦ k ≤ #S ∧ Good S
  have hG : G ⊆ F := filter_subset _ _
  have hsub : G ⊆ (range ((n-1)/2)).biUnion fun i ↦ Stock.lines G (i+1) := by
    intro S hs
    obtain ⟨ht,h3,hg⟩ := mem_filter.mp hs
    obtain ⟨d,hd,he⟩ := Stock.line_exists (hk.trans h3) hg
    obtain ⟨a,ha⟩ := he.2
    have hu := mem_powerset.mp (hf ht)
    have h1 := (mem_Icc.mp (hu ((ha _).mpr ⟨0,by omega,rfl⟩))).1
    have h2 := (mem_Icc.mp (hu ((ha _).mpr ⟨2,by omega,rfl⟩))).2
    refine mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hd]
    exact mem_filter.mpr ⟨hs,he⟩
  have hm' : Meets G := fun S hS T hT ↦ hm S (hG hS) T (hG hT)
  obtain ⟨j,hj⟩ : ∃ j, (n-1)/2 = j+1 := ⟨(n-1)/2-1,by omega⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [hj,sum_range_succ'] at h1
  have h2 : ∑ i ∈ range j, #(Stock.lines G (i+1+1)) ≤
      ∑ i ∈ range j, lineCount ((n-1)/(i+1+1)+1) k := sum_le_sum fun i _ ↦
    pitch_len (hG.trans hf) hm' (Nat.succ_pos _) (fun S hS ↦ (mem_filter.mp
      (mem_filter.mp hS).1).2.1)
  unfold stockLen
  rw [hj,sum_range_succ',Nat.zero_add,Nat.div_one,Nat.sub_add_cancel (by omega)]
  rw [Nat.zero_add] at h1
  change #G + lineCount n k ≤ #(Stock.lines G 1) + _
  omega

/-- Splitting of a family whose rows have three or more sites. -/
lemma split_rows (h3 : ∀ S ∈ F, 3 ≤ #S) :
    #F ≤ #(crooked F) + #(F.filter fun S ↦ #S = 3 ∧ Good S)
      + #(F.filter fun S ↦ 4 ≤ #S ∧ Good S) := by
  have hsub : F ⊆ (crooked F ∪ F.filter fun S ↦ #S = 3 ∧ Good S) ∪
      F.filter fun S ↦ 4 ≤ #S ∧ Good S := by
    intro S hS
    have := h3 S hS
    by_cases hg : Good S
    · rcases Nat.eq_or_lt_of_le this with he|he
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hS,he.symm,hg⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hS,he,hg⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hS,hg⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end Erdos272.Plano
