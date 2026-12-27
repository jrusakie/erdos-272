import Explora.CertFormas

/-! Completeness of a list of shapes, and the rows obtained from it by translation. -/
namespace Cert
open Finset

variable {N p K : ℕ} {L : List Forma} {δ : ℕ → ℕ}

/-- Complete list of shapes in `[N]` with six or more elements and fewer than `p` private triples. -/
structure Completa (N p : ℕ) (L : List Forma) : Prop where
  impar : ∀ x ∈ L, x.D % 2 = 1
  largo : ∀ x ∈ L, 0 < x.l ∧ 2^(x.l-1) ≤ x.D ∧ x.D < 2^x.l ∧ x.l ≤ N
  cuenta : ∀ x ∈ L, x.c ≤ priv N x.D
  orden : L.Pairwise fun x y => x.D < y.D
  todas : ∀ D < 2^N, D % 2 = 1 → 6 ≤ tam N D → priv N D < p → ∃ x ∈ L, x.D = D

lemma formasOk_mem (h : formasOk δ N L = true) :
    (∀ x ∈ L, x.D % 2 = 1 ∧ 2^(x.l-1) ≤ x.D ∧ x.D < 2^x.l ∧ x.l ≤ N ∧ 0 < x.l ∧ x.c ≤ privN δ x.l x.D) ∧
      L.Pairwise fun x y => x.D < y.D := by
  have aux : ∀ L : List Forma, formasOk δ N L = true →
      (∀ x ∈ L, x.D % 2 = 1 ∧ 2^(x.l-1) ≤ x.D ∧ x.D < 2^x.l ∧ x.l ≤ N ∧ 0 < x.l ∧ x.c ≤ privN δ x.l x.D) ∧
        L.IsChain fun x y => x.D < y.D := by
    intro L
    induction L with
    | nil => intro _; exact ⟨fun x hx => absurd hx List.not_mem_nil, List.IsChain.nil⟩
    | cons x L ih =>
      intro h
      obtain ⟨D,c,m⟩ := x
      cases L with
      | nil =>
        change ((Nat.beq (D % 2) 1 && (Nat.ble (1 <<< (m-1)) D && (Nat.blt D (1 <<< m) && (Nat.ble m N &&
          (Nat.blt 0 m && (Nat.ble c (privN δ m D) && true)))))) && true) = true at h
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, and_true, Nat.one_shiftLeft] at h
        refine ⟨fun x hx => ?_, List.IsChain.singleton _⟩
        rw [List.mem_singleton.mp hx]; exact h
      | cons y L =>
        obtain ⟨D',c',m'⟩ := y
        change ((Nat.beq (D % 2) 1 && (Nat.ble (1 <<< (m-1)) D && (Nat.blt D (1 <<< m) && (Nat.ble m N &&
          (Nat.blt 0 m && (Nat.ble c (privN δ m D) && Nat.blt D D')))))) &&
          formasOk δ N (Forma.mk D' c' m' :: L)) = true at h
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, Nat.one_shiftLeft] at h
        obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7⟩,h2⟩ := h
        obtain ⟨h1,h3⟩ := ih h2
        refine ⟨fun x hx => ?_, List.IsChain.cons_cons a7 h3⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨a1,a2,a3,a4,a5,a6⟩
        · exact h1 x hx
  obtain ⟨h1,h2⟩ := aux L h
  have : IsTrans Forma fun x y => x.D < y.D := ⟨fun _ _ _ => Nat.lt_trans⟩
  exact ⟨h1, List.isChain_iff_pairwise.mp h2⟩

lemma cierre_mem {U T : ℕ} (h : cierre δ N p K U T L = true) : ∀ x ∈ L, ∀ t < N - x.l,
    p ≤ x.c + δ (x.D * 2^(t+1) + 1) ∨ esta K U T (x.D * 2^(t+1) + 1) = true := by
  induction L with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons y L ih =>
    obtain ⟨D,c,l⟩ := y
    change (todoN (N - l) (fun t => (Nat.ble p (c + δ (D <<< (t+1) + 1)) || esta K U T (D <<< (t+1) + 1))) &&
      cierre δ N p K U T L) = true at h
    rw [Bool.and_eq_true, todoN_iff] at h
    intro x hx t ht
    rcases List.mem_cons.mp hx with rfl | hx
    · have := h.1 t ht
      rw [Bool.or_eq_true, Nat.ble_eq, Nat.shiftLeft_eq] at this
      exact this
    · exact ih h.2 x hx t ht

lemma hexa_bit (a d x y i : ℕ) (hd : 0 < d) :
    (hexa a d x y).testBit i = true ↔ (∃ j < 4, i = a + d*j) ∨ i = x ∨ i = y := by
  change (mascara a d 4 ||| (1 <<< x ||| 1 <<< y)).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, mascara_bit hd,
    Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, eq_comm (a := x), eq_comm (a := y)]

/-- A six-element row starting at 0 with fewer than fifteen private triples goes through `base`. -/
lemma base_completa {U T D : ℕ} (hp : p ≤ 15)
    (hδ : ∀ D < 2^N, D.testBit 0 = true → δ D ≤ delta N D) (hb : base δ N p K U T = true)
    (hD : D < 2^N) (h0 : D.testBit 0 = true) (ht : tam N D = 6) (hf : priv N D < p) :
    esta K U T D = true := by
  obtain ⟨a,d,hd,h4⟩ := cuatro hD ht (by omega)
  let A : Finset ℕ := (range 4).image fun j => a + d*j
  have hA : #A = 4 := by
    rw [card_image_of_injective, card_range]
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  have hAs : A ⊆ puntos N D := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_puntos hD).mpr (h4 j (mem_range.mp hj))
  have hr : #(puntos N D \ A) = 2 := by rw [card_sdiff_of_subset hAs, puntos_card, ht, hA]
  obtain ⟨x,y,hxy,he⟩ : ∃ x y, x < y ∧ puntos N D \ A = {x,y} := by
    obtain ⟨x,y,hne,he⟩ := card_eq_two.mp hr
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x,y,h,he⟩
    · exact ⟨y,x,h,he.trans (pair_comm x y)⟩
  have hx : x ∈ puntos N D ∧ x ∉ A := mem_sdiff.mp (he ▸ mem_insert_self _ _)
  have hy : y ∈ puntos N D ∧ y ∉ A := mem_sdiff.mp (he ▸ mem_insert_of_mem (mem_singleton_self _))
  have mA : ∀ {i}, i ∈ A ↔ ∃ j < 4, i = a + d*j := by
    intro i
    constructor
    · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h; exact ⟨j,mem_range.mp hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact mem_image_of_mem _ (mem_range.mpr hj)
  have hDe : hexa a d x y = D := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [hexa_bit _ _ _ _ _ hd, ← mem_puntos hD, ← mA]
    constructor
    · rintro (h | rfl | rfl)
      · exact hAs h
      · exact hx.1
      · exact hy.1
    · intro h
      by_cases hi : i ∈ A
      · exact Or.inl hi
      · have := he ▸ mem_sdiff.mpr ⟨h,hi⟩
        simpa using Or.inr (a := i ∈ A) (by simpa using this)
  have hN : ∀ {i}, i ∈ puntos N D → i < N := fun h => mem_range.mp (mem_filter.mp h).1
  have ha3 : a + d*3 < N := hN (hAs (mA.mpr ⟨3,by omega,rfl⟩))
  -- the check of `base` at this point
  obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
  have h1 := todoN_iff.mp hb e (by omega)
  have h2 := todoN_iff.mp h1 a (by change a < N - 3*(e+1); omega)
  have h3 := todoN_iff.mp h2 y (hN hy.1)
  have h5 := todoN_iff.mp h3 x (by
    cases a with
    | zero => exact hxy
    | succ a =>
      change x < y - (y-1)
      have : (0:ℕ) ∈ puntos N D \ A := mem_sdiff.mpr ⟨(mem_puntos hD).mpr h0, fun h => by
        obtain ⟨j,_,hj⟩ := mA.mp h; omega⟩
      rw [he, mem_insert, mem_singleton] at this
      omega)
  change ((bit (mascara a (e+1) 4) x || bit (mascara a (e+1) 4) y) || (esta K U T (hexa a (e+1) x y) ||
    Nat.ble p (suma6 δ (hexa a (e+1) x y) a (e+1) x y))) = true at h5
  rw [hDe] at h5
  simp only [Bool.or_eq_true, bit_eq, mascara_bit hd, Nat.ble_eq] at h5
  rcases h5 with (h5 | h5) | h5 | h5
  · exact absurd (mA.mpr h5) hx.2
  · exact absurd (mA.mpr h5) hy.2
  · exact h5
  · exfalso
    have hs : suma6 δ D a (e+1) x y ≤ priv N D := by
      rw [priv_sobre, sobre_eq]
      have key : ∀ i ∈ puntos N D, δ (D >>> i) ≤ delta N (D >>> i) := fun i hi =>
        hδ _ ((Nat.shiftRight_le _ _).trans_lt hD) (by
          rw [Nat.testBit_shiftRight, add_zero]; exact (mem_puntos hD).mp hi)
      have hu : puntos N D = A ∪ {x,y} := by rw [← he, union_sdiff_of_subset hAs]
      have hdis : Disjoint A {x,y} := by rw [← he]; exact disjoint_sdiff
      refine le_trans (le_of_eq ?_) (sum_le_sum key)
      rw [hu, sum_union hdis, sum_pair hxy.ne, sum_image fun i _ j _ hij =>
        Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij), sum_range_succ, sum_range_succ,
        sum_range_succ, sum_range_one]
      change (δ (D >>> a) + δ (D >>> (a+(e+1))) + (δ (D >>> (a+(e+1)*2)) + δ (D >>> (a+(e+1)*3)))) +
        (δ (D >>> x) + δ (D >>> y)) = _
      rw [mul_zero, mul_one, add_zero]
      omega
    omega

/-- **Completeness.** The three kernel checks suffice. -/
theorem completa_de (hN : N < K) (hp : p ≤ 15)
    (hδ : ∀ D < 2^N, D.testBit 0 = true → δ D ≤ delta N D)
    (h1 : formasOk δ N L = true) (h2 : base δ N p K (unos K L.length) (formasV K L) = true)
    (h3 : cierre δ N p K (unos K L.length) (formasV K L) L = true) : Completa N p L := by
  obtain ⟨o1,o2⟩ := formasOk_mem h1
  have hNK : 2^N ≤ 2^(K-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hL : ∀ x ∈ L, x.D < 2^N := fun x hx =>
    (o1 x hx).2.2.1.trans_le (Nat.pow_le_pow_right (by decide) (o1 x hx).2.2.2.1)
  have hc : ∀ x ∈ L, x.c ≤ priv N x.D := fun x hx => (o1 x hx).2.2.2.2.2.trans (privN_le hδ _ _ (hL x hx))
  refine ⟨fun x hx => (o1 x hx).1, fun x hx => ⟨(o1 x hx).2.2.2.2.1,(o1 x hx).2.1,(o1 x hx).2.2.1,
    (o1 x hx).2.2.2.1⟩, hc, o2, ?_⟩
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD ho ht hf
    have h0 : D.testBit 0 = true := by rw [Nat.testBit_zero, decide_eq_true_eq]; exact ho
    have fin : esta K (unos K L.length) (formasV K L) D = true → ∃ x ∈ L, x.D = D :=
      esta_fiel (by omega) (hD.trans_le hNK) fun x hx => (hL x hx).trans_le hNK
    rcases Nat.eq_or_lt_of_le ht with ht | ht
    · exact fin (base_completa hp hδ h2 hD h0 ht.symm hf)
    · have hne : D ≠ 1 := by
        rintro rfl
        have : tam N 1 ≤ 1 := by
          rw [tam_sobre]
          have := sobre_impar (N := N) (G := fun _ => 1) (D := 0) hD
          rw [sobre_cero] at this
          exact this.le
        omega
      obtain ⟨t,E,hE,he,hlt⟩ := impar_parte ho hne
      subst he
      rw [tam_sobre, sobre_parte hD, ← tam_sobre] at ht
      rw [priv_sobre, sobre_parte hD, ← priv_sobre] at hf
      have hE2 : E < 2^N := hlt.trans hD
      obtain ⟨x,hx,rfl⟩ := ih E hlt hE2 hE (by omega) (by omega)
      obtain ⟨_,a2,_,a4,a5,_⟩ := o1 x hx
      have h6 : t < N - x.l := by
        by_contra hge
        have h7 : 2^N ≤ 2^(x.l-1) * 2^(t+1) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h8 := Nat.mul_le_mul_right (2^(t+1)) a2
        omega
      rcases cierre_mem h3 x hx t h6 with h7 | h7
      · have h8 := hδ _ hD h0
        have h9 := hc x hx
        omega
      · exact fin h7

end Cert
