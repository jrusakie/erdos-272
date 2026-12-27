import Explora.EnlaceTernas
import Explora.EnlaceTabla
import Explora.EnlacePeso
import Explora.CertLargas

/-! No row is left out of the table: either its load already pays the price, or it is listed with its gain.
The rows of six or more sites come from the shapes of `Cert.completa38`; those of three to five sites
through the prescribed site are all enumerated. -/
namespace Cert.Peso
open Finset

variable {n k c x p b N F G R W : ℕ}

/-! ### Enumerations -/

/-- `f` holds for every word obtained by adding to `D` `s` new sites below `z`. -/
noncomputable def todoS (f : Nat → Bool) (s : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ D => f D) (fun _ ih z D => todoN z fun y =>
    Bool.or (bit D y) (ih y (Nat.lor D (Nat.shiftLeft 1 y)))) s

/-- Sites of `R` below `z` that are not in `D`. -/
def nuevos (z D R : ℕ) : Finset ℕ := (range z).filter fun i => R.testBit i = true ∧ D.testBit i = false

lemma todoS_fiel {f : ℕ → Bool} {s : ℕ} : ∀ {z D : ℕ}, todoS f s z D = true →
    (∀ i, D.testBit i = true → R.testBit i = true) →
    (∀ i, R.testBit i = true → D.testBit i = true ∨ i < z) → #(nuevos z D R) = s → f R = true := by
  induction s with
  | zero =>
    intro z D h hD hz hc
    have h0 := card_eq_zero.mp hc
    have : R = D := by
      apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      refine ⟨fun hi => ?_, hD i⟩
      by_contra hn
      have h1 : i ∈ nuevos z D R := mem_filter.mpr
        ⟨mem_range.mpr ((hz i hi).resolve_left hn), hi, by simpa using hn⟩
      rw [h0] at h1
      exact notMem_empty _ h1
    rw [this]; exact h
  | succ s ih =>
    intro z D h hD hz hc
    have hne : (nuevos z D R).Nonempty := card_pos.mp (by omega)
    let y := (nuevos z D R).max' hne
    have hy : y ∈ nuevos z D R := max'_mem _ _
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hy
    have h4 : (bit D y || todoS f s y (D ||| 1 <<< y)) = true := todoN_iff.mp h y (mem_range.mp h1)
    rw [bit_eq, h3, Bool.false_or, Nat.shiftLeft_eq, one_mul] at h4
    have hb : ∀ i, (D ||| 2^y).testBit i = true ↔ D.testBit i = true ∨ i = y := fun i => by
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := y)]
    refine ih h4 (fun i hi => ?_) (fun i hi => ?_) ?_
    · rcases (hb i).mp hi with h | rfl
      · exact hD i h
      · exact h2
    · rw [hb]
      by_cases hd : D.testBit i = true
      · exact Or.inl (Or.inl hd)
      · have h5 : i ∈ nuevos z D R := mem_filter.mpr
          ⟨mem_range.mpr ((hz i hi).resolve_left hd), hi, by simpa using hd⟩
        have h6 : i ≤ y := le_max' _ _ h5
        rcases h6.lt_or_eq with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    · have : nuevos y (D ||| 2^y) R = (nuevos z D R).erase y := by
        ext i
        rw [mem_erase]
        simp only [nuevos, mem_filter, mem_range]
        have h7 : (D ||| 2^y).testBit i = false ↔ D.testBit i = false ∧ i ≠ y := by
          rw [← Bool.not_eq_true, hb, not_or, Bool.not_eq_true]
        rw [h7]
        constructor
        · rintro ⟨h,h8,h9,h10⟩
          exact ⟨h10,by have := mem_range.mp h1; omega,h8,h9⟩
        · rintro ⟨h10,h,h8,h9⟩
          have h6 : i ≤ y := le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr h,h8,h9⟩)
          exact ⟨by omega,h8,h9,h10⟩
      rw [this, card_erase_of_mem hy, hc, Nat.add_sub_cancel]

/-- Usual application: all words of `s+1` sites through `c`. -/
lemma todoS_uno {f : ℕ → Bool} {s : ℕ} (h : todoS f s n (Nat.shiftLeft 1 c) = true) (hR : R < 2^n)
    (hc : R.testBit c = true) (ht : tam n R = s+1) : f R = true := by
  have hb : ∀ i, (Nat.shiftLeft 1 c).testBit i = true ↔ i = c := fun i => by
    change (1 <<< c).testBit i = true ↔ _
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  have hn : ∀ i, R.testBit i = true → i < n := fun i hi => by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hR.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hc)))] at hi
    exact Bool.noConfusion hi
  refine todoS_fiel h (fun i hi => by rw [(hb i).mp hi]; exact hc) (fun i hi => Or.inr (hn i hi)) ?_
  have : nuevos n (Nat.shiftLeft 1 c) R = (puntos n R).erase c := by
    ext i
    rw [mem_erase, mem_puntos hR]
    simp only [nuevos, mem_filter, mem_range]
    rw [← Bool.not_eq_true, hb]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩, fun h => ⟨hn i h.2,h.2,h.1⟩⟩
  rw [this, card_erase_of_mem ((mem_puntos hR).mpr hc), puntos_card, ht, Nat.add_sub_cancel]

/-- `f` holds for all translates of the shapes that fit in `[n]`. -/
noncomputable def todoF (n : Nat) (f : Nat → Bool) (Sh : List Forma) : Bool :=
  List.rec true (fun y _ r => Bool.and (Forma.rec (fun D _ l =>
    todoN (Nat.sub (Nat.succ n) l) fun m => f (Nat.mul D (Nat.shiftLeft 1 m))) y) r) Sh

lemma todoF_mem {f : ℕ → Bool} {Sh : List Forma} (h : todoF n f Sh = true) :
    ∀ y ∈ Sh, ∀ m, y.l + m ≤ n → f (y.D * 2^m) = true := by
  induction Sh with
  | nil => intro y hy; exact absurd hy List.not_mem_nil
  | cons z Sh ih =>
    obtain ⟨D,c,l⟩ := z
    change (todoN (n+1-l) (fun m => f (D * 1 <<< m)) && todoF n f Sh) = true at h
    rw [Bool.and_eq_true] at h
    intro y hy m hm
    rcases List.mem_cons.mp hy with rfl | hy
    · have h1 := todoN_iff.mp h.1 m (by change l + m ≤ n at hm; omega)
      rwa [Nat.shiftLeft_eq, one_mul] at h1
    · exact ih h.2 y hy m hm

/-- The long rows with few private triples are translates of a shape in the list. -/
lemma todoF_fiel {f : ℕ → Bool} {Sh : List Forma} {N p0 : ℕ} (hC : Completa N p0 Sh) (hn : n ≤ N)
    (h : todoF n f Sh = true) (hR : R < 2^n) (h6 : 6 ≤ tam n R) (hp : #(privadas n R) < p0) :
    f R = true := by
  have h1 := priv_le_grande hn hR
  have hRN : R < 2^N := hR.trans_le (Nat.pow_le_pow_right (by decide) hn)
  have h0 : R ≠ 0 := by rintro rfl; simp [tam] at h6
  obtain ⟨m,D,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd h0
  have hD := Nat.odd_iff.mp hm
  have hDR : D ≤ R := by rw [he]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)
  have h2 : priv N R = priv N D := by
    rw [priv_sobre, priv_sobre]; conv_lhs => rw [he]
    exact sobre_corre m (he ▸ hRN)
  have h3 : tam N R = tam N D := by
    rw [tam_sobre, tam_sobre]; conv_lhs => rw [he]
    exact sobre_corre m (he ▸ hRN)
  rw [tam_grande hn hR, h3] at h6
  obtain ⟨y,hy,rfl⟩ := hC.todas D (hDR.trans_lt hRN) hD h6 (by omega)
  obtain ⟨l0,l1,l2,_⟩ := hC.largo y hy
  have hln : y.l + m ≤ n := by
    by_contra hc
    have h4 : 2^n ≤ 2^m * 2^(y.l-1) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h5 := Nat.mul_le_mul_left (2^m) l1
    omega
  rw [he, mul_comm]
  exact todoF_mem h y hy m hln

/-! ### The weight through a prescribed site -/

/-- Weight `1+x` if the triple `(i,u,v)` passes through `c`, and `1` otherwise. -/
noncomputable def pesoS (c x i u v : Nat) : Nat :=
  Bool.rec 1 (Nat.succ x) (Bool.or (Nat.beq c i) (Bool.or (Nat.beq c (Nat.add i u)) (Nat.beq c (Nat.add i v))))

/-- The triple passes through `c`. -/
def toca (c : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  Bool.or (Nat.beq c t.1) (Bool.or (Nat.beq c (Nat.add t.1 t.2.1)) (Nat.beq c (Nat.add t.1 t.2.2)))

/-- The weight as a function of the triple. -/
noncomputable def pesoT (c x : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := pesoS c x t.1 t.2.1 t.2.2

lemma pesoT_eq (c x : ℕ) (t : ℕ × ℕ × ℕ) : pesoT c x t = 1 + x * if toca c t = true then 1 else 0 := by
  change (Bool.rec 1 (x+1) (toca c t) : ℕ) = _
  cases toca c t
  · simp
  · simp [Nat.add_comm]

lemma carga_eq (R : ℕ) : carga n (pesoT c x) R =
    #(privadas n R) + x * #((privadas n R).filter fun t => toca c t = true) := by
  rw [carga, sum_congr rfl fun t _ => pesoT_eq c x t, sum_add_distrib, ← mul_sum, ← card_filter,
    sum_const, smul_eq_mul, mul_one]

/-- Triples of `[n]` through `c`. -/
def ternasC (n c : ℕ) : List (ℕ × ℕ × ℕ) := (ternasL n).filter (toca c)

lemma peso_total : ∑ t ∈ ternas n, pesoT c x t = (ternasL n).length + x * (ternasC n c).length := by
  rw [suma_ternas, ternasC]
  induction ternasL n with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih, pesoT_eq, List.length_cons, List.filter_cons]
    split
    · rw [List.length_cons]; ring
    · ring

/-! ### Covering a row -/

/-- `A` counts private triples and `B` those through `c`. The row pays `p` with its load, or it is in the
table `V` with what it lacks. -/
noncomputable def cubre (n k x : Nat) (A B : Nat → Nat) (U V p R : Nat) : Bool :=
  Bool.or (Nat.ble p (Nat.mul (Nat.succ x) (B R)))
    (Bool.or (Nat.ble p (Nat.add (A R) (Nat.mul x (B R))))
      (esta k U V (Nat.add R (Nat.mul (Nat.shiftLeft 1 n) (Nat.sub p (Nat.add (A R) (Nat.mul x (B R))))))))

lemma cubre_fiel {A B : ℕ → ℕ} (hk : n + b < k) (hF : ∀ i < N, campo k F i < 2^n)
    (hG : ∀ i < N, campo k G i < 2^b) (hF0 : F < 2^(k*N)) (hG0 : G < 2^(k*N)) (hR : R < 2^n)
    (hp : p < 2^b) (hA : A R ≤ #(privadas n R))
    (hB : B R ≤ #((privadas n R).filter fun t => toca c t = true))
    (h : cubre n k x A B (unos k N) (F + 2^n*G) p R = true) :
    p ≤ carga n (pesoT c x) R ∨ ∃ g, (R,g) ∈ filasP k N F G ∧ p ≤ carga n (pesoT c x) R + g := by
  have h0 : #((privadas n R).filter fun t => toca c t = true) ≤ #(privadas n R) := card_filter_le _ _
  have h1 := Nat.mul_le_mul_left x hB
  rw [carga_eq]
  change (Nat.ble p ((x+1) * B R) || (Nat.ble p (A R + x * B R) ||
    esta k (unos k N) (F + 2^n*G) (R + 1 <<< n * (p - (A R + x * B R))))) = true at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.shiftLeft_eq, one_mul] at h
  rcases h with h | h | h
  · rw [Nat.succ_mul] at h
    left; omega
  · left; omega
  · right
    exact ⟨_, pareja_fiel hk hF hG hF0 hG0 hR (by omega) h, by omega⟩

end Cert.Peso
