import Explora.CertCatalogo

/-! Pruned search that generates, inside the kernel, all rows of positive gain. -/
namespace Cert
open Finset

/-! ### Definitions evaluated by the kernel -/
section
variable (pr : Nat → Nat) (m0 R0 : Nat) (δ : Nat → Nat) (tope k : Nat)

/-- Decides the sites `z-1, …, 0`. `D` is the part already decided, `c` its number of private triples and `s` its size. -/
noncomputable def busca {β : Type} (une : β → β → β) (vac : β) (hoja : Nat → Nat → Nat → β) (z : Nat) :
    Nat → Nat → Nat → β :=
  Nat.rec (fun D c s => hoja D c s) (fun _ ih D c s =>
    une (ih (Nat.mul 2 D) c s)
      ((fun c' => (Bool.rec (ih (Nat.succ (Nat.mul 2 D)) c' (Nat.succ s)) vac (Nat.ble tope c') : β))
        (Nat.add c (δ (Nat.succ (Nat.mul 2 D)))))) z

/-- Output condition: size, positive gain and meeting the window `R0`. -/
noncomputable def sale (D c s : Nat) : Bool :=
  Bool.and (Nat.ble m0 s) (Bool.and (Nat.blt c (pr s)) (Nat.blt 0 (Nat.land D R0)))

noncomputable def cuenta (z D c s : Nat) : Nat :=
  busca δ tope Nat.add 0 (fun D c s => (Bool.rec 0 1 (sale pr m0 R0 D c s) : Nat)) z D c s

/-- Packs into fields of `k` bits the value `f` of each output. -/
noncomputable def valores (f : Nat → Nat → Nat → Nat) (z : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun D c s => (Bool.rec 0 (f D c s) (sale pr m0 R0 D c s) : Nat)) (fun z ih D c s =>
    Nat.add (ih (Nat.mul 2 D) c s)
      (Nat.shiftLeft
        ((fun c' => (Bool.rec (ih (Nat.succ (Nat.mul 2 D)) c' (Nat.succ s)) 0 (Nat.ble tope c') : Nat))
          (Nat.add c (δ (Nat.succ (Nat.mul 2 D)))))
        (Nat.mul k (cuenta pr m0 R0 δ tope z (Nat.mul 2 D) c s)))) z

/-- The same outputs as a list of pairs (word, gain). -/
noncomputable def salidas (z D c s : Nat) : List (ℕ × ℕ) :=
  busca δ tope (· ++ ·) [] (fun D c s =>
    (Bool.rec [] [(D, pr s - c)] (sale pr m0 R0 D c s) : List (ℕ × ℕ))) z D c s
end

section
variable {pr : ℕ → ℕ} {m0 R0 : ℕ} {δ : ℕ → ℕ} {tope k n : ℕ}

lemma busca_succ {β : Type} (une : β → β → β) (vac : β) (hoja : ℕ → ℕ → ℕ → β) (z D c s : ℕ) :
    busca δ tope une vac hoja (z+1) D c s = une (busca δ tope une vac hoja z (2*D) c s)
      (if tope ≤ c + δ (2*D+1) then vac else busca δ tope une vac hoja z (2*D+1) (c + δ (2*D+1)) (s+1)) := by
  change une _ (Bool.rec _ vac (Nat.ble tope (c + δ (2*D+1))) : β) = _
  congr 1
  by_cases h : tope ≤ c + δ (2*D+1)
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)]
    rfl

lemma salidas_succ (z D c s : ℕ) : salidas pr m0 R0 δ tope (z+1) D c s =
    salidas pr m0 R0 δ tope z (2*D) c s ++
      (if tope ≤ c + δ (2*D+1) then [] else salidas pr m0 R0 δ tope z (2*D+1) (c + δ (2*D+1)) (s+1)) :=
  busca_succ _ _ _ _ _ _ _

lemma salidas_cero (D c s : ℕ) : salidas pr m0 R0 δ tope 0 D c s =
    if m0 ≤ s ∧ c < pr s ∧ 0 < D &&& R0 then [(D, pr s - c)] else [] := by
  change (Bool.rec [] [(D, pr s - c)] (sale pr m0 R0 D c s) : List (ℕ × ℕ)) = _
  have : sale pr m0 R0 D c s = true ↔ m0 ≤ s ∧ c < pr s ∧ 0 < D &&& R0 := by
    change (Nat.ble m0 s && (Nat.blt c (pr s) && Nat.blt 0 (D &&& R0))) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.blt_eq]
  split
  · rename_i h; rw [this.mpr h]
  · rename_i h; rw [Bool.eq_false_iff.mpr fun hc => h (this.mp hc)]

lemma cuenta_eq (z D c s : ℕ) : cuenta pr m0 R0 δ tope z D c s = (salidas pr m0 R0 δ tope z D c s).length := by
  induction z generalizing D c s with
  | zero =>
    change (Bool.rec 0 1 (sale pr m0 R0 D c s) : ℕ) = List.length (Bool.rec [] [_] (sale pr m0 R0 D c s))
    cases sale pr m0 R0 D c s <;> rfl
  | succ z ih =>
    rw [salidas_succ, List.length_append, ← ih, cuenta, busca_succ]
    change cuenta pr m0 R0 δ tope z (2*D) c s + _ = cuenta pr m0 R0 δ tope z (2*D) c s + _
    congr 1
    split
    · rfl
    · exact ih _ _ _

lemma valores_eq (f : ℕ → ℕ → ℕ → ℕ) (g : ℕ × ℕ → ℕ) (hf : ∀ D c s, f D c s = g (D, pr s - c)) (z D c s : ℕ) :
    valores pr m0 R0 δ tope k f z D c s = emp k g (salidas pr m0 R0 δ tope z D c s) := by
  induction z generalizing D c s with
  | zero =>
    change (Bool.rec 0 (f D c s) (sale pr m0 R0 D c s) : ℕ) = emp k g (Bool.rec [] [_] (sale pr m0 R0 D c s))
    cases sale pr m0 R0 D c s
    · rfl
    · simp [hf]
  | succ z ih =>
    rw [salidas_succ, emp_append, ← ih, ← cuenta_eq]
    change _ + (Bool.rec _ 0 (Nat.ble tope (c + δ (2*D+1))) : ℕ) <<< _ = _
    rw [Nat.shiftLeft_eq, mul_comm]
    congr 2
    by_cases h : tope ≤ c + δ (2*D+1)
    · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]; rfl
    · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun hc => h (Nat.le_of_ble_eq_true hc)]
      exact ih _ _ _

/-! ### The outputs are distinct words -/

lemma salidas_parte {z D c s : ℕ} {x : ℕ × ℕ} (h : x ∈ salidas pr m0 R0 δ tope z D c s) :
    x.1 / 2^z = D ∧ ∃ s, x.2 ≤ pr s := by
  induction z generalizing D c s with
  | zero =>
    rw [salidas_cero] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by simp, s, Nat.sub_le _ _⟩
    · exact absurd h List.not_mem_nil
  | succ z ih =>
    rw [salidas_succ, List.mem_append] at h
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rcases h with h | h
    · obtain ⟨h1,h2⟩ := ih h
      exact ⟨by omega, h2⟩
    · split at h
      · exact absurd h List.not_mem_nil
      · obtain ⟨h1,h2⟩ := ih h
        exact ⟨by omega, h2⟩

lemma salidas_nodup (z D c s : ℕ) : ((salidas pr m0 R0 δ tope z D c s).map Prod.fst).Nodup := by
  induction z generalizing D c s with
  | zero =>
    rw [salidas_cero]
    split <;> simp
  | succ z ih =>
    rw [salidas_succ, List.map_append, List.nodup_append]
    refine ⟨ih _ _ _, ?_, ?_⟩
    · split
      · exact List.nodup_nil
      · exact ih _ _ _
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      have h1 := (salidas_parte hx).1
      split at hy
      · exact absurd hy List.not_mem_nil
      · have h2 := (salidas_parte hy).1
        intro he
        rw [he, h2] at h1
        omega

/-! ### No row is missing -/

/-- Number of elements of a word. -/
def tam (n R : ℕ) : ℕ := ∑ i ∈ range n, if R.testBit i = true then 1 else 0

theorem busca_completa {R : ℕ} (hR : R < 2^n)
    (hδ : ∀ D < 2^n, D.testBit 0 = true → δ D ≤ delta n D) (ht : pr (tam n R) ≤ tope)
    (hm : m0 ≤ tam n R) (hw : 0 < R &&& R0) (hg : priv n R < pr (tam n R)) :
    ∃ g, (R, g) ∈ salidas pr m0 R0 δ tope n 0 0 0 ∧ pr (tam n R) ≤ priv n R + g := by
  have key : ∀ z ≤ n, ∀ c s,
      c + (∑ i ∈ range z, if R.testBit i = true then delta n (R >>> i) else 0) ≤ priv n R →
      s + (∑ i ∈ range z, if R.testBit i = true then 1 else 0) = tam n R →
      ∃ g, (R, g) ∈ salidas pr m0 R0 δ tope z (R >>> z) c s ∧ pr (tam n R) ≤ priv n R + g := by
    intro z
    induction z with
    | zero =>
      intro _ c s hc hs
      rw [range_zero, sum_empty, add_zero] at hc hs
      subst hs
      refine ⟨pr (tam n R) - c, ?_, by omega⟩
      rw [salidas_cero, ite_eq_left ⟨hm, by omega, by simpa using hw⟩]
      simp
    | succ z ih =>
      intro hz c s hc hs
      rw [sum_range_succ] at hc hs
      have hd : R >>> z = 2 * (R >>> (z+1)) + if R.testBit z = true then 1 else 0 := by
        have h1 : R >>> (z+1) = (R >>> z) / 2 := Nat.shiftRight_succ _ _
        have h2 : R.testBit z = decide ((R >>> z) % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
        rw [h1, h2]
        by_cases h : (R >>> z) % 2 = 1
        · simp only [h, decide_true, ite_true]; omega
        · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega
      rw [salidas_succ]
      by_cases hb : R.testBit z = true
      · rw [ite_eq_left hb] at hc hs hd
        have h1 : R >>> z < 2^n := (Nat.shiftRight_le _ _).trans_lt hR
        have h2 : δ (R >>> z) ≤ delta n (R >>> z) := hδ _ h1 (by
          rw [Nat.testBit_shiftRight, add_zero]; exact hb)
        rw [← hd]
        obtain ⟨g,h3,h4⟩ := ih (by omega) (c + δ (R >>> z)) (s+1) (by omega) (by omega)
        refine ⟨g, List.mem_append_right _ ?_, h4⟩
        rw [ite_eq_right (by omega)]
        exact h3
      · rw [ite_eq_right hb] at hc hs hd
        rw [add_zero] at hd
        rw [← hd]
        obtain ⟨g,h3,h4⟩ := ih (by omega) c s (by omega) (by omega)
        exact ⟨g, List.mem_append_left _ h3, h4⟩
  have h0 : R >>> n = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hR]
  have := key n le_rfl 0 0 (by rw [zero_add]; exact le_rfl) (by rw [zero_add]; rfl)
  rwa [h0] at this
end

/-! ### Reading a packed table -/

section
variable {α : Type*} {k n : ℕ} {f : α → ℕ}

lemma emp_campo {L : List α} (hf : ∀ x ∈ L, f x < 2^k) (i : ℕ) :
    emp k f L / 2^(k*i) % 2^k = (L[i]?.map f).getD 0 := by
  induction L generalizing i with
  | nil => simp
  | cons x L ih =>
    have h1 := hf x List.mem_cons_self
    have hp := Nat.two_pow_pos k
    rw [emp_cons]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt h1]
    | succ i =>
      rw [Nat.mul_succ, Nat.pow_add, mul_comm (2^(k*i)), ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div hp, Nat.div_eq_of_lt h1, add_zero, ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
      simp

lemma pal_emp {L : List α} (hn : n ≤ k) (hf : ∀ x ∈ L, f x < 2^n) (i : ℕ) :
    pal k n (emp k f L) i = (L[i]?.map f).getD 0 := by
  have h1 : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) hn
  rw [pal_eq, Nat.shiftRight_eq_div_pow, ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn),
    emp_campo fun x hx => (hf x hx).trans_le h1]
  apply Nat.mod_eq_of_lt
  cases h : L[i]? with
  | none => simp
  | some x => simpa using hf x (List.mem_of_getElem? h)

/-- Value of `f` at position `i` of the list, zero if there is none. -/
def en (f : α → ℕ) (L : List α) (i : ℕ) : ℕ := (L[i]?.map f).getD 0

lemma suma_en (f : α → ℕ) (L : List α) : (L.map f).sum = ∑ i ∈ range L.length, en f L i := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]
    simp [en]

lemma vec_en (f : α → ℕ) (L : List α) : emp k f L = vec k L.length (en f L) := by
  induction L with
  | nil => simp [vec]
  | cons x L ih =>
    rw [emp_cons, ih, vec, vec, List.length_cons, sum_range_succ', mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have : en f (x::L) (i+1) = en f L i := by simp [en]
      rw [this, Nat.mul_succ, Nat.pow_add]; ring
    · simp [en]

lemma en_cota {L : List α} {B : ℕ} (h : ∀ x ∈ L, f x ≤ B) (i : ℕ) : en f L i ≤ B := by
  unfold en
  cases h' : L[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? h')
end

/-! ### Covering the prices by gains and private triples -/

theorem cobertura {n k : ℕ} {M : Finset ℕ} {pr : ℕ → ℕ} {L : List (ℕ × ℕ)} (hn : n ≤ k)
    (hL : ∀ x ∈ L, x.1 < 2^n)
    (h : ∀ R ∈ M, pr (tam n R) ≤ #(privadas n R) ∨ ∃ g, (R, g) ∈ L ∧ pr (tam n R) ≤ #(privadas n R) + g) :
    ∑ R ∈ M, pr (tam n R) ≤ ∑ R ∈ M, #(privadas n R) +
      ∑ i ∈ range L.length, en Prod.snd L i * xF k n (emp k Prod.fst L) M i := by
  have h1 : ∑ i ∈ range L.length, en Prod.snd L i * xF k n (emp k Prod.fst L) M i =
      (L.map fun x => x.2 * if x.1 ∈ M then 1 else 0).sum := by
    rw [suma_en]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [xF, pal_emp hn hL]
    simp [en, List.getElem?_eq_getElem hi']
  have h2 : ∀ L : List (ℕ × ℕ), (L.map fun x => x.2 * if x.1 ∈ M then 1 else 0).sum =
      ∑ R ∈ M, (L.map fun x => x.2 * if x.1 = R then 1 else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [sum_add_distrib, ← ih, ← mul_sum, Finset.sum_ite_eq]
  rw [h1, h2, ← sum_add_distrib]
  refine sum_le_sum fun R hR => ?_
  rcases h R hR with h3 | ⟨g,hg,h3⟩
  · omega
  · have h4 := List.single_le_sum (l := L.map fun x => x.2 * if x.1 = R then 1 else 0)
      (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨(R,g),hg,rfl⟩)
    simp only [ite_true, mul_one] at h4
    omega

/-- The words of the table that lie in the family are not repeated. -/
lemma tabla_inyectiva {n k : ℕ} {M : Finset ℕ} {L : List (ℕ × ℕ)} (hn : n ≤ k)
    (hL : ∀ x ∈ L, x.1 < 2^n) (h0 : 0 ∉ M) (hd : (L.map Prod.fst).Nodup) :
    ∀ i j, i < j → pal k n (emp k Prod.fst L) i ∈ M →
      pal k n (emp k Prod.fst L) i ≠ pal k n (emp k Prod.fst L) j := by
  intro i j hij hi he
  have hne : pal k n (emp k Prod.fst L) i ≠ 0 := fun hc => h0 (hc ▸ hi)
  have lt : ∀ i, pal k n (emp k Prod.fst L) i ≠ 0 → i < (L.map Prod.fst).length ∧
      ∀ hi : i < (L.map Prod.fst).length, pal k n (emp k Prod.fst L) i = (L.map Prod.fst)[i] := by
    intro i hi
    rw [pal_emp hn hL] at hi ⊢
    have h1 : i < L.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hi
      exact hi rfl
    exact ⟨by simpa using h1, fun _ => by simp [List.getElem?_eq_getElem h1]⟩
  obtain ⟨h1,h2⟩ := lt i hne
  obtain ⟨h3,h4⟩ := lt j (he ▸ hne)
  rw [h2 h1, h4 h3] at he
  exact hij.ne ((List.Nodup.getElem_inj_iff hd).mp he)

end Cert
