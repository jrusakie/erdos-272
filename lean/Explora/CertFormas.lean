import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Explora.CertCuatro

/-!
Shapes: long rows with first element 0. The catalogue of long rows is invariant under
translation, so one list of shapes serves all `n ≤ N`. Completeness rests on
`cuatro`: the last six elements contain a four-term progression.
-/
namespace Cert
open Finset

/-- Shape `D` (odd), number of private triples and length in bits. -/
inductive Forma where
  | mk (D c l : Nat)

namespace Forma
def D : Forma → ℕ | .mk D _ _ => D
def c : Forma → ℕ | .mk _ c _ => c
def l : Forma → ℕ | .mk _ _ l => l
end Forma

/-! ### Functions evaluated by the kernel -/

/-- `f 0 && … && f (n-1)`. -/
noncomputable def todoN (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec true (fun i r => Bool.and (f i) r) n

noncomputable def bit (A x : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight A x) 2) 1

section
variable (δ : Nat → Nat) (N p K U T : Nat)

/-- `D` is one of the fields of the table `T`. -/
noncomputable def esta (D : Nat) : Bool :=
  Bool.not (positivos (Nat.shiftLeft 1 (Nat.pred K)) U (Nat.xor T (Nat.mul D U)))

/-- Four-term progression and two further points. -/
noncomputable def hexa (a d x y : Nat) : Nat :=
  Nat.lor (mascara a d 4) (Nat.lor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y))

noncomputable def suma6 (D a d x y : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (δ (Nat.shiftRight D a)) (δ (Nat.shiftRight D (Nat.add a d))))
    (Nat.add (δ (Nat.shiftRight D (Nat.add a (Nat.mul d 2)))) (δ (Nat.shiftRight D (Nat.add a (Nat.mul d 3))))))
    (Nat.add (δ (Nat.shiftRight D x)) (δ (Nat.shiftRight D y)))

noncomputable def prueba (a d x y : Nat) : Bool :=
  Bool.or (Bool.or (bit (mascara a d 4) x) (bit (mascara a d 4) y))
    (Bool.or (esta K U T (hexa a d x y)) (Nat.ble p (suma6 δ (hexa a d x y) a d x y)))

/-- Six-element rows with first element 0 containing a 4-term progression of pitch `d+1`. -/
noncomputable def baseD (d : Nat) : Bool :=
  todoN (Nat.sub N (Nat.mul 3 (Nat.succ d))) fun a => todoN N fun y =>
    todoN (Nat.rec y (fun _ _ => Nat.sub y (Nat.pred y)) a) fun x => prueba δ p K U T a (Nat.succ d) x y

/-- All six-element rows with first element 0 containing a 4-term progression. -/
noncomputable def base : Bool := todoN N fun d => baseD δ N p K U T d

/-- Range `[u, u+m)` of pitches, to split `base` among several theorems. -/
noncomputable def baseT (u m : Nat) : Bool := todoN m fun i => baseD δ N p K U T (Nat.add u i)

/-- Adding a new first element does not leave the list. -/
noncomputable def cierre (L : List Forma) : Bool :=
  List.rec true (fun x _ r => Bool.and (Forma.rec (fun D c l => todoN (Nat.sub N l) fun t =>
    Bool.or (Nat.ble p (Nat.add c (δ (Nat.succ (Nat.shiftLeft D (Nat.succ t))))))
      (esta K U T (Nat.succ (Nat.shiftLeft D (Nat.succ t))))) x) r) L

noncomputable def privN (z : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih E => Nat.add (Bool.rec 0 (δ E) (Nat.beq (Nat.mod E 2) 1) : Nat)
    (ih (Nat.div E 2))) z

/-- Data of each shape, and increasing order. -/
noncomputable def formasOk (L : List Forma) : Bool :=
  List.rec true (fun x l r => Bool.and (Forma.rec (fun D c m =>
    Bool.and (Nat.beq (Nat.mod D 2) 1) (Bool.and (Nat.ble (Nat.shiftLeft 1 (Nat.pred m)) D)
      (Bool.and (Nat.blt D (Nat.shiftLeft 1 m)) (Bool.and (Nat.ble m N) (Bool.and (Nat.blt 0 m)
        (Bool.and (Nat.ble c (privN δ m D))
          (List.rec true (fun y _ _ => Forma.rec (fun D' _ _ => Nat.blt D D') y) l))))))) x) r) L

noncomputable def formasV (L : List Forma) : Nat :=
  List.rec 0 (fun x _ r => Nat.add (Nat.shiftLeft r K) (Forma.rec (fun D _ _ => D) x)) L
end

/-! ### What they mean -/

lemma todoN_iff {n : ℕ} {f : ℕ → Bool} : todoN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [todoN]
  | succ n ih =>
    change (f n && todoN n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

lemma base_de {δ : ℕ → ℕ} {N p K U T : ℕ} (l : List (ℕ × ℕ)) (h : ∀ x ∈ l, baseT δ N p K U T x.1 x.2 = true)
    (hl : ∀ d < N, ∃ x ∈ l, x.1 ≤ d ∧ d < x.1 + x.2) : base δ N p K U T = true := by
  refine todoN_iff.mpr fun d hd => ?_
  obtain ⟨x,hx,h1,h2⟩ := hl d hd
  have := todoN_iff.mp (h x hx) (d - x.1) (by omega)
  rwa [show Nat.add x.1 (d - x.1) = d from Nat.add_sub_cancel' h1] at this

lemma bit_eq (A x : ℕ) : bit A x = A.testBit x := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact Iff.of_eq Nat.beq_eq

lemma formasV_eq (K : ℕ) (L : List Forma) : formasV K L = emp K Forma.D L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨D,c,l⟩ := x
    change (formasV K L) <<< K + D = _
    rw [ih, Nat.shiftLeft_eq, emp_cons, mul_comm]; rfl

lemma esta_fiel {K D : ℕ} {L : List Forma} (hK : 0 < K) (hD : D < 2^(K-1)) (hL : ∀ x ∈ L, x.D < 2^(K-1))
    (h : esta K (unos K L.length) (formasV K L) D = true) : ∃ x ∈ L, x.D = D := by
  by_contra hc
  push Not at hc
  have hle : 2^(K-1) ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
  have e : formasV K L ^^^ (D * unos K L.length) = emp K (fun x => x.D ^^^ D) L := by
    rw [formasV_eq, unos_eq hK _ rfl, emp_mul, emp_xor (fun x hx => (hL x hx).trans_le hle)
      (fun x _ => by omega)]
    exact emp_congr fun x _ => by rw [mul_one]
  have hpos : positivos (1 <<< (K-1)) (unos K L.length) (formasV K L ^^^ (D * unos K L.length)) = true := by
    rw [e, unos_eq hK _ rfl, Nat.one_shiftLeft]
    have h2 : 2^K = 2 * 2^(K-1) := by rw [← Nat.pow_succ']; congr 1; omega
    have hp := Nat.two_pow_pos (K-1)
    have hf : ∀ x ∈ L, x.D ^^^ D < 2^(K-1) := fun x hx => Nat.xor_lt_two_pow (hL x hx) hD
    have h0 : ∀ x ∈ L, 0 < x.D ^^^ D := fun x hx => Nat.pos_of_ne_zero fun h0 =>
      hc x hx (Nat.xor_eq_zero_iff.mp h0)
    change Nat.beq ((emp K (fun x => x.D ^^^ D) L + (2^(K-1) - 1) * emp K (fun _ => 1) L) &&&
      (2^(K-1) * emp K (fun _ => 1) L)) (2^(K-1) * emp K (fun _ => 1) L) = true
    rw [Nat.beq_eq, emp_mul, emp_mul, emp_add, emp_and]
    · refine emp_congr fun x hx => ?_
      have := hf x hx
      have := h0 x hx
      rw [mul_one, mul_one, alto hK (by omega), ite_eq_right (by omega)]
    · intro x hx
      have := hf x hx
      omega
    · intro x _
      omega
  change (!(positivos (1 <<< (K-1)) (unos K L.length) (formasV K L ^^^ (D * unos K L.length)))) = true at h
  rw [hpos] at h
  exact Bool.noConfusion h

/-! ### Sums over the elements -/

variable {N : ℕ} {G : ℕ → ℕ}

lemma sobre_doble {D : ℕ} (h : 2*D < 2^N) : sobre N G (2*D) = sobre N G D := by
  cases N with
  | zero => simp [sobre]
  | succ N =>
    rw [sobre, sobre, sum_range_succ', sum_range_succ]
    have h1 : (2*D).testBit 0 = false := by simp
    have h2 : D.testBit N = false := Nat.testBit_lt_two_pow (by rw [Nat.pow_succ] at h; omega)
    rw [h1, h2]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_succ, Nat.shiftRight_succ_inside, show 2*D/2 = D by omega]

lemma sobre_impar {D : ℕ} (h : 2*D+1 < 2^N) : sobre N G (2*D+1) = G (2*D+1) + sobre N G D := by
  cases N with
  | zero => simp at h
  | succ N =>
    rw [sobre, sobre, sum_range_succ', sum_range_succ]
    have h1 : (2*D+1).testBit 0 = true := by simp
    have h2 : D.testBit N = false := Nat.testBit_lt_two_pow (by rw [Nat.pow_succ] at h; omega)
    rw [h1, h2]
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, Nat.shiftRight_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_succ, Nat.shiftRight_succ_inside, show (2*D+1)/2 = D by omega]

lemma sobre_corre {D : ℕ} (m : ℕ) (h : 2^m*D < 2^N) : sobre N G (2^m*D) = sobre N G D := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2^(m+1)*D = 2*(2^m*D) := by rw [Nat.pow_succ']; ring
    rw [e] at h ⊢
    rw [sobre_doble h, ih (by omega)]

lemma sobre_cero : sobre N G 0 = 0 := by simp [sobre]

/-- Decomposition of an odd word greater than one. -/
lemma impar_parte {D : ℕ} (h : D % 2 = 1) (h1 : D ≠ 1) : ∃ t E, E % 2 = 1 ∧ D = E * 2^(t+1) + 1 ∧ E < D := by
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (n := D/2) (by omega)
  have h2 := Nat.odd_iff.mp hm
  have h3 : D = m * 2^(k+1) + 1 := by rw [Nat.pow_succ]; have : D = 2*(D/2)+1 := by omega
                                      rw [this, he]; ring
  refine ⟨k,m,h2,h3,?_⟩
  have := Nat.le_mul_of_pos_right m (Nat.two_pow_pos (k+1))
  omega

lemma sobre_parte {E t : ℕ} (h : E * 2^(t+1) + 1 < 2^N) :
    sobre N G (E * 2^(t+1) + 1) = G (E * 2^(t+1) + 1) + sobre N G E := by
  have e : E * 2^(t+1) = 2 * (2^t * E) := by rw [Nat.pow_succ]; ring
  rw [e] at h ⊢
  rw [sobre_impar h, sobre_corre t (by omega)]

lemma privN_le {δ : ℕ → ℕ} (hδ : ∀ D < 2^N, D.testBit 0 = true → δ D ≤ delta N D) (z : ℕ) :
    ∀ E < 2^N, privN δ z E ≤ priv N E := by
  induction z with
  | zero => intro E _; exact Nat.zero_le _
  | succ z ih =>
    intro E hE
    change (Bool.rec 0 (δ E) (Nat.beq (E % 2) 1) : ℕ) + privN δ z (E/2) ≤ _
    have h1 := ih (E/2) (by omega)
    rw [priv_sobre] at h1 ⊢
    rcases Nat.mod_two_eq_zero_or_one E with h | h
    · rw [h]
      change 0 + _ ≤ _
      have e : E = 2*(E/2) := by omega
      rw [zero_add]
      conv_rhs => rw [e]
      rw [sobre_doble (by omega)]
      exact h1
    · rw [h]
      change δ E + _ ≤ _
      have e : E = 2*(E/2)+1 := by omega
      conv_rhs => rw [e]
      rw [sobre_impar (by omega), ← e]
      exact Nat.add_le_add (hδ E hE (by rw [Nat.testBit_zero, decide_eq_true_eq]; exact h)) h1

end Cert
