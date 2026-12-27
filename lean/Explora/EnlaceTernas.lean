import Explora.CertCatalogo

/-! Load of a row computed at once from a table of triples, without going through its sites. The table may
be that of all triples of `[n]` or that of the triples through one site. -/
namespace Cert.Peso
open Finset

variable {n W R : ℕ} {L : List (ℕ × ℕ × ℕ)}

/-- All triples of `[n]` that are not progressions, as a list. -/
def ternasL (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    ((paresL (n-i)).filter fun x => !(Nat.beq (2*x.1) x.2)).map fun x => (i, x)

lemma mem_ternasL {t : ℕ × ℕ × ℕ} : t ∈ ternasL n ↔ t ∈ ternas n := by
  obtain ⟨i,u,v⟩ := t
  have hb : ∀ a b : ℕ, (!(Nat.beq a b)) = true ↔ a ≠ b := fun a b => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  simp only [ternasL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq,
    Prod.exists, hb, ternas, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨i',hi,u',v',⟨h1,h2⟩,rfl,rfl,rfl⟩
    have := mem_paresL.mp h1
    omega
  · rintro ⟨_,h1,h2,h3,h4⟩
    exact ⟨i,by omega,u,v,⟨mem_paresL.mpr ⟨h1,h2,by omega⟩,h4⟩,rfl,rfl,rfl⟩

lemma ternasL_nodup (n : ℕ) : (ternasL n).Nodup := by
  rw [ternasL, List.nodup_flatMap]
  refine ⟨fun i _ => ((paresL_nodup _).filter _).map fun a b h => by simpa using h, ?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_range (n := n))
  intro i j hij
  rw [Function.onFun, List.disjoint_left]
  rintro t h1 h2
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h1
  obtain ⟨_,_,h2⟩ := List.mem_map.mp h2
  exact hij (congrArg (fun t : ℕ × ℕ × ℕ => t.1) h2).symm

/-- Sum over the triples of `[n]` computed with the list. -/
lemma suma_ternas (w : ℕ × ℕ × ℕ → ℕ) : ∑ t ∈ ternas n, w t = ((ternasL n).map w).sum := by
  rw [← List.sum_toFinset _ (ternasL_nodup n)]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  rw [List.mem_toFinset, mem_ternasL]

/-- Hull of a triple and the triple itself, as words. -/
noncomputable def cascoT : ℕ × ℕ × ℕ → ℕ := fun t =>
  mascara t.1 (Nat.gcd t.2.1 t.2.2) (t.2.2 / Nat.gcd t.2.1 t.2.2 + 1)
def tresT : ℕ × ℕ × ℕ → ℕ := fun t => 2^t.1 ||| (2^(t.1+t.2.1) ||| 2^(t.1+t.2.2))

lemma tresT_contiene {i u v : ℕ} : R &&& tresT (i,u,v) = tresT (i,u,v) ↔
    R.testBit i = true ∧ R.testBit (i+u) = true ∧ R.testBit (i+v) = true := by
  rw [contiene]
  simp only [tresT, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
  · rintro ⟨h1,h2,h3⟩ j (rfl|rfl|rfl)
    · exact h1
    · exact h2
    · exact h3

lemma cascoT_contiene {i u v : ℕ} (hu : 0 < u) :
    R &&& cascoT (i,u,v) = cascoT (i,u,v) ↔ Casca R i u v := by
  have hg : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left _ hu
  rw [contiene]
  constructor
  · intro h t ht
    refine h _ ((mascara_bit hg _ _ _).mpr ⟨t, ?_, rfl⟩)
    have := (Nat.le_div_iff_mul_le hg).mpr ((Nat.mul_comm _ _).trans_le ht)
    dsimp only; omega
  · intro h j hj
    obtain ⟨t,ht,rfl⟩ := (mascara_bit hg _ _ _).mp hj
    dsimp only at ht ⊢
    refine h t ?_
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hg).mp (by omega)

lemma cascoT_lt {t : ℕ × ℕ × ℕ} (ht : t ∈ ternas n) : cascoT t < 2^n := by
  obtain ⟨i,u,v⟩ := t
  obtain ⟨_,hu,huv,hv,_⟩ := mem_filter.mp ht
  dsimp only at hu huv hv
  have hg : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left _ hu
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨s,hs,rfl⟩ := (mascara_bit hg _ _ _).mp hc
  dsimp only at hs hj
  have h2 : s * Nat.gcd u v ≤ v := (Nat.le_div_iff_mul_le hg).mp (by omega)
  rw [mul_comm] at h2
  omega

lemma tresT_lt {t : ℕ × ℕ × ℕ} (ht : t ∈ ternas n) : tresT t < 2^n := by
  obtain ⟨i,u,v⟩ := t
  obtain ⟨_,hu,huv,hv,_⟩ := mem_filter.mp ht
  dsimp only at hu huv hv
  refine Nat.or_lt_two_pow ?_ (Nat.or_lt_two_pow ?_ ?_) <;>
    exact Nat.pow_lt_pow_right (by decide) (by dsimp only; omega)

/-- Triples of the table contained in `R` whose hull is not. -/
noncomputable def cuantasN (W H P U R : Nat) : Nat := Nat.sub (noCabe W H U R) (noCabe W P U R)

/-- The count from the table is at most the number of private triples in that list. -/
lemma cuantasN_le (hW : n < W) (hR : R < 2^n) (hL : ∀ t ∈ L, t ∈ ternas n) (hd : L.Nodup)
    (hc : L.length < 2^W-1) :
    cuantasN W (emp W cascoT L) (emp W tresT L) (emp W (fun _ => 1) L) R ≤
      #((privadas n R).filter fun t => t ∈ L) := by
  classical
  have hle : 2^n ≤ 2^(W-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : ∀ t ∈ L, cascoT t < 2^(W-1) := fun t ht => (cascoT_lt (hL t ht)).trans_le hle
  have h2 : ∀ t ∈ L, tresT t < 2^(W-1) := fun t ht => (tresT_lt (hL t ht)).trans_le hle
  have key : ∀ L : List (ℕ × ℕ × ℕ), (∀ t ∈ L, t ∈ ternas n) →
      (L.countP fun t => decide (R &&& cascoT t ≠ cascoT t)) ≤
      (L.countP fun t => decide (R &&& tresT t ≠ tresT t)) +
      L.countP fun t => decide (t ∈ privadas n R) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons t L ih =>
      intro hL
      have h3 := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
      have ht := hL t List.mem_cons_self
      obtain ⟨i,u,v⟩ := t
      have hu := (mem_filter.mp ht).2.1
      have h4 := cascoT_contiene (R := R) (i := i) (v := v) hu
      have h5 := tresT_contiene (R := R) (i := i) (u := u) (v := v)
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      simp only [ne_eq] at h3
      simp only [decide_eq_true_eq, ne_eq]
      by_cases c1 : R &&& cascoT (i,u,v) = cascoT (i,u,v)
      · rw [ite_eq_right (not_not.mpr c1)]
        omega
      by_cases c2 : R &&& tresT (i,u,v) = tresT (i,u,v)
      · have c3 : (i,u,v) ∈ privadas n R := by
          obtain ⟨h6,h7,h8⟩ := h5.mp c2
          exact mem_filter.mpr ⟨ht,h6,h7,h8,fun hc => c1 (h4.mpr hc)⟩
        rw [ite_eq_left c1, ite_eq_right (not_not.mpr c2), ite_eq_left c3]
        omega
      · rw [ite_eq_left c1, ite_eq_left c2]
        omega
  change noCabe _ _ _ _ - noCabe _ _ _ _ ≤ _
  rw [noCabe_eq (by omega) h1 (hR.trans_le hle) hc, noCabe_eq (by omega) h2 (hR.trans_le hle) hc]
  have h3 := key L hL
  have h4 : L.countP (fun t => decide (t ∈ privadas n R)) ≤
      #((privadas n R).filter fun t => t ∈ L) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hd.filter _)]
    refine card_le_card fun t ht => ?_
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ht
    exact mem_filter.mpr ⟨ht.2,ht.1⟩
  omega

end Cert.Peso
