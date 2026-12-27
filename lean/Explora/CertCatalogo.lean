import Explora.CertTernas

/-!
Complete catalogue of the rows of positive gain, by pruned search.
The sites are decided from largest to smallest. A private triple of the upper part stays private,
so the number of private triples only grows and the search can be pruned.
-/
namespace Cert
open Finset

/-! ### How many fields do not fit in a word -/

section
variable {W : ℕ} {α : Type*}

lemma emp_mod (f : α → ℕ) (L : List α) : emp W f L % (2^W-1) = (L.map f).sum % (2^W-1) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h : 2^W ≡ 1 [MOD 2^W-1] := by
      have h1 := Nat.two_pow_pos W
      exact ((Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl).symm
    change 2^W * emp W f L + f x ≡ _ [MOD 2^W-1]
    rw [List.map_cons, List.sum_cons, add_comm (f x)]
    have := (h.mul (show emp W f L ≡ (L.map f).sum [MOD 2^W-1] from ih)).add_right (f x)
    simpa using this

lemma suma_indicador (p : α → Prop) [DecidablePred p] (L : List α) :
    (L.map fun x => if p x then 1 else 0).sum = L.countP fun x => decide (p x) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, add_comm]
    simp

/-- Number of fields of `T` not contained in `D`; `U` consists of ones and `B = 2^(W-1)`. -/
noncomputable def noCabe (W T U D : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (Nat.land (Nat.add (Nat.sub T (Nat.land (Nat.mul D U) T))
    (Nat.mul (Nat.pred (Nat.shiftLeft 1 (Nat.pred W))) U)) (Nat.mul (Nat.shiftLeft 1 (Nat.pred W)) U))
    (Nat.pred W)) (Nat.pred (Nat.shiftLeft 1 W))

lemma noCabe_eq (hW : 0 < W) {f : α → ℕ} {L : List α} {D : ℕ} (hf : ∀ x ∈ L, f x < 2^(W-1))
    (hD : D < 2^(W-1)) (hL : L.length < 2^W-1) :
    noCabe W (emp W f L) (emp W (fun _ => 1) L) D = L.countP fun x => decide (D &&& f x ≠ f x) := by
  have h2 : 2^W = 2 * 2^(W-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (W-1)
  change (((emp W f L - (D * emp W (fun _ => 1) L &&& emp W f L)) + (1 <<< (W-1) - 1) * emp W (fun _ => 1) L) &&&
    (1 <<< (W-1) * emp W (fun _ => 1) L)) >>> (W-1) % (1 <<< W - 1) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, emp_mul, emp_mul, emp_mul, emp_and
    (fun x _ => by omega) (fun x hx => by have := hf x hx; omega), emp_sub fun x _ => Nat.and_le_right,
    emp_add, emp_and]
  · have : emp W (fun x => (f x - (D * 1 &&& f x) + (2^(W-1) - 1) * 1) &&& (2^(W-1) * 1)) L
        = 2^(W-1) * emp W (fun x => if D &&& f x ≠ f x then 1 else 0) L := by
      rw [emp_mul]
      apply emp_congr
      intro x hx
      have h3 := hf x hx
      have h4 : D &&& f x ≤ f x := Nat.and_le_right
      simp only [mul_one]
      rw [alto hW (by omega)]
      split <;> split <;> omega
    rw [this, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hp, emp_mod,
      suma_indicador, Nat.mod_eq_of_lt (List.countP_le_length.trans_lt hL)]
  · intro x hx
    have h3 := hf x hx
    have h4 : D * 1 &&& f x ≤ f x := Nat.and_le_right
    omega
  · intro x _
    omega
end

/-! ### Private triples added by a new first element -/

/-- Pairs `(u,v)` with `0 < u < v < n`. -/
def paresL (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range (v-1)).map fun u => (u+1, v)

lemma mem_paresL {n u v : ℕ} : (u,v) ∈ paresL n ↔ 0 < u ∧ u < v ∧ v < n := by
  simp only [paresL, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨v',h1,u',h2,rfl,rfl⟩; omega
  · rintro ⟨h1,h2,h3⟩; exact ⟨v,h3,u-1,by omega,by omega,rfl⟩

lemma paresL_nodup (n : ℕ) : (paresL n).Nodup := by
  rw [paresL, List.nodup_flatMap]
  refine ⟨fun v _ => List.nodup_range.map fun a b h => by simpa using h, ?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_range (n := n))
  intro v w hvw
  rw [Function.onFun, List.disjoint_left]
  rintro ⟨a,b⟩ h1 h2
  obtain ⟨_,_,h1⟩ := List.mem_map.mp h1
  obtain ⟨_,_,h2⟩ := List.mem_map.mp h2
  simp only [Prod.mk.injEq] at h1 h2
  omega

/-- Hull of the pair and the origin, with the origin removed, and the pair itself, as masks. -/
noncomputable def cascoP : ℕ × ℕ → ℕ := fun x =>
  mascara (Nat.gcd x.1 x.2) (Nat.gcd x.1 x.2) (x.2 / Nat.gcd x.1 x.2)
def dosP : ℕ × ℕ → ℕ := fun x => 2^x.1 ||| 2^x.2

lemma contiene {D x : ℕ} : D &&& x = x ↔ ∀ i, x.testBit i = true → D.testBit i = true := by
  constructor
  · intro h i hi
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hi
    exact hi.1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hx : x.testBit i with
    | false => simp
    | true => rw [h i hx]; rfl

lemma dosP_contiene {D u v : ℕ} : D &&& dosP (u,v) = dosP (u,v) ↔
    D.testBit u = true ∧ D.testBit v = true := by
  rw [contiene]
  simp only [dosP, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩
  · rintro ⟨h1,h2⟩ i (rfl|rfl)
    · exact h1
    · exact h2

lemma cascoP_contiene {D u v : ℕ} (hu : 0 < u) (h0 : D.testBit 0 = true) :
    D &&& cascoP (u,v) = cascoP (u,v) ↔ Casca D 0 u v := by
  have hg : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left _ hu
  rw [contiene]
  constructor
  · intro h t ht
    rw [zero_add]
    rcases Nat.eq_zero_or_pos t with rfl | hp
    · simpa using h0
    · refine h _ ((mascara_bit hg _ _ _).mpr ⟨t-1, ?_, ?_⟩)
      · have := (Nat.le_div_iff_mul_le hg).mpr ((Nat.mul_comm _ _).trans_le ht)
        dsimp only; omega
      · dsimp only
        obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := (mascara_bit hg _ _ _).mp hi
    dsimp only at hj ⊢
    have h1 := h (j+1) (by
      have h2 := (Nat.le_div_iff_mul_le hg).mp hj
      rw [mul_comm]; exact h2)
    rw [zero_add] at h1
    rw [show Nat.gcd u v + Nat.gcd u v * j = Nat.gcd u v * (j+1) by ring]
    exact h1

open Classical in
/-- Pairs forming with the origin a private triple of `D`. -/
noncomputable def delta (n D : ℕ) : ℕ :=
  (paresL n).countP fun x => decide (D.testBit x.1 = true ∧ D.testBit x.2 = true ∧ ¬ Casca D 0 x.1 x.2)

/-- Value computed by the kernel for the number of new private triples. -/
noncomputable def deltaN (W H P U D : Nat) : Nat := Nat.sub (noCabe W H U D) (noCabe W P U D)

lemma deltaN_le {n W D : ℕ} (hn : n < W) (hD : D < 2^n) (h0 : D.testBit 0 = true)
    (hL : (paresL n).length < 2^W-1) :
    deltaN W (emp W cascoP (paresL n)) (emp W dosP (paresL n)) (emp W (fun _ => 1) (paresL n)) D
      ≤ delta n D := by
  classical
  have hW : 0 < W := by omega
  have hle : 2^n ≤ 2^(W-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : ∀ x ∈ paresL n, cascoP x < 2^(W-1) := by
    rintro ⟨u,v⟩ hx
    obtain ⟨hu,_,hv⟩ := mem_paresL.mp hx
    have hg : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left _ hu
    refine (Nat.lt_pow_two_of_testBit _ fun i hi => ?_).trans_le hle
    by_contra hc
    rw [Bool.not_eq_false] at hc
    obtain ⟨j,hj,rfl⟩ := (mascara_bit hg _ _ _).mp hc
    dsimp only at hj hi
    have h2 : (j+1) * Nat.gcd u v ≤ v := (Nat.le_div_iff_mul_le hg).mp hj
    have : Nat.gcd u v + Nat.gcd u v * j = (j+1) * Nat.gcd u v := by ring
    omega
  have h2 : ∀ x ∈ paresL n, dosP x < 2^(W-1) := by
    rintro ⟨u,v⟩ hx
    obtain ⟨hu,huv,hv⟩ := mem_paresL.mp hx
    refine (Nat.or_lt_two_pow ?_ ?_).trans_le hle
    · exact Nat.pow_lt_pow_right (by decide) (by dsimp only; omega)
    · exact Nat.pow_lt_pow_right (by decide) hv
  change noCabe _ _ _ _ - noCabe _ _ _ _ ≤ _
  rw [noCabe_eq hW h1 (hD.trans_le hle) hL, noCabe_eq hW h2 (hD.trans_le hle) hL, delta]
  have key : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, 0 < x.1) →
      (L.countP fun x => decide (D &&& cascoP x ≠ cascoP x)) ≤
      (L.countP fun x => decide (D &&& dosP x ≠ dosP x)) +
      L.countP fun x => decide (D.testBit x.1 = true ∧ D.testBit x.2 = true ∧ ¬ Casca D 0 x.1 x.2) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x L ih =>
      intro hx
      have h3 := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
      have h4 := cascoP_contiene (D := D) (u := x.1) (v := x.2) (hx x List.mem_cons_self) h0
      have h5 := dosP_contiene (D := D) (u := x.1) (v := x.2)
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      simp only [ne_eq] at h3
      simp only [decide_eq_true_eq, ne_eq]
      change D &&& cascoP x = cascoP x ↔ _ at h4
      change D &&& dosP x = dosP x ↔ _ at h5
      by_cases c1 : D &&& cascoP x = cascoP x
      · rw [ite_eq_right (not_not.mpr c1)]
        omega
      by_cases c2 : D &&& dosP x = dosP x
      · have c3 : D.testBit x.1 = true ∧ D.testBit x.2 = true ∧ ¬ Casca D 0 x.1 x.2 :=
          ⟨(h5.mp c2).1, (h5.mp c2).2, fun hc => c1 (h4.mpr hc)⟩
        rw [ite_eq_left c1, ite_eq_right (not_not.mpr c2), ite_eq_left c3]
        omega
      · rw [ite_eq_left c1, ite_eq_left c2]
        omega
  have := key (paresL n) fun x hx => (mem_paresL.mp (show (x.1,x.2) ∈ paresL n from hx)).1
  omega

/-- Private triples, counted by their smallest element. -/
noncomputable def priv (n R : ℕ) : ℕ :=
  ∑ i ∈ range n, if R.testBit i = true then delta n (R >>> i) else 0

lemma priv_le {n R : ℕ} (hR : R < 2^n) : priv n R ≤ #(privadas n R) := by
  classical
  let T : ℕ → Finset (ℕ × ℕ × ℕ) := fun i => if R.testBit i = true then
    ((paresL n).toFinset.filter fun x => (R >>> i).testBit x.1 = true ∧ (R >>> i).testBit x.2 = true ∧
      ¬ Casca (R >>> i) 0 x.1 x.2).image fun x => (i, x) else ∅
  have h1 : ∀ i, #(T i) = if R.testBit i = true then delta n (R >>> i) else 0 := by
    intro i
    simp only [T]
    split
    · rw [card_image_of_injective _ (fun a b h => by simpa using h), delta, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((paresL_nodup n).filter _)]
      congr 1
      ext x
      simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    · rfl
  have h2 : (range n : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro t hi hj
    simp only [T] at hi hj
    split at hi
    · split at hj
      · obtain ⟨_,_,rfl⟩ := mem_image.mp hi
        obtain ⟨_,_,h⟩ := mem_image.mp hj
        exact hij (congrArg (fun t : ℕ × ℕ × ℕ => t.1) h).symm
      · simp at hj
    · simp at hi
  rw [priv, ← sum_congr rfl fun i _ => h1 i, ← card_biUnion h2]
  refine card_le_card (biUnion_subset.mpr fun i _ t ht => ?_)
  simp only [T] at ht
  split at ht
  · rename_i hi
    obtain ⟨⟨u,v⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,h3,h4,h5⟩ := mem_filter.mp hx
    obtain ⟨hu,huv,hv⟩ := mem_paresL.mp (List.mem_toFinset.mp hm)
    rw [Nat.testBit_shiftRight] at h3 h4
    dsimp only at h3 h4 h5
    have hin : i + v < n := by
      by_contra! hc
      rw [Nat.testBit_lt_two_pow (hR.trans_le (Nat.pow_le_pow_right (by decide) hc))] at h4
      exact Bool.noConfusion h4
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hu,huv,hin,?_⟩,hi,h3,h4,?_⟩
    · simp only [mem_product, mem_range]; omega
    · dsimp only
      rintro rfl
      apply h5
      have hg : Nat.gcd u (2*u) = u := Nat.gcd_eq_left (Dvd.intro_left 2 rfl)
      intro t ht
      rw [hg] at ht ⊢
      have ht2 : t ≤ 2 := Nat.le_of_mul_le_mul_left (by rwa [mul_comm 2 u] at ht) hu
      rw [zero_add, Nat.testBit_shiftRight]
      interval_cases t
      · simpa using hi
      · simpa using h3
      · rw [mul_comm]; exact h4
    · dsimp only
      intro hc
      apply h5
      intro t ht
      rw [zero_add, Nat.testBit_shiftRight]
      exact hc t ht
  · simp at ht

end Cert
