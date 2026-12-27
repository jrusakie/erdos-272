import Explora.CertBusca

/-! A table of rows and gains stored entirely in two numbers: reading its fields, absence of repeated
words, and membership of a pair (word, gain) in a single pass. -/
namespace Cert.Peso
open Finset

variable {k n N T : ℕ} {α : Type*} {f : α → ℕ} {L : List α}

/-- Field `i` of a table with fields of `k` bits. -/
def campo (k T i : ℕ) : ℕ := T / 2^(k*i) % 2^k

lemma vec_campo (N T : ℕ) : vec k N (campo k T) = T % 2^(k*N) := by
  induction N with
  | zero => simp [vec, Nat.mod_one]
  | succ N ih =>
    rw [vec, sum_range_succ, ← vec, ih, Nat.mul_succ, Nat.pow_add, Nat.mod_mul, campo,
      Nat.mul_comm (2^(k*N))]

lemma emp_campos (h : T < 2^(k*N)) : emp k (campo k T) (List.range N) = T := by
  rw [← vec_emp, vec_campo, Nat.mod_eq_of_lt h]

lemma campo_lt (k T i : ℕ) : campo k T i < 2^k := Nat.mod_lt _ (Nat.two_pow_pos k)

/-- All fields of `T` fit in `b` bits and there are at most `N`. -/
noncomputable def caben (k N b T : Nat) : Bool :=
  Bool.and (Nat.blt T (Nat.shiftLeft 1 (Nat.mul k N)))
    (Nat.beq (Nat.land T (Nat.mul (Nat.pred (Nat.shiftLeft 1 b)) (unos k N))) T)

lemma caben_fiel {b : ℕ} (hk : 0 < k) (hb : b ≤ k) (h : caben k N b T = true) :
    T < 2^(k*N) ∧ ∀ i < N, campo k T i < 2^b := by
  change (Nat.blt T (1 <<< (k*N)) && Nat.beq (T &&& ((1 <<< b - 1) * unos k N)) T) = true at h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
    one_mul] at h
  obtain ⟨h1,h2⟩ := h
  refine ⟨h1,fun i hi => ?_⟩
  have h3 := Nat.two_pow_pos b
  have h4 : 2^b ≤ 2^k := Nat.pow_le_pow_right (by decide) hb
  have e := emp_campos h1
  rw [unos_eq hk N List.length_range, emp_mul] at h2
  conv at h2 => lhs; rw [← e]
  conv at h2 => rhs; rw [← e]
  rw [emp_and (fun i _ => campo_lt k T i) (fun i _ => by rw [mul_one]; omega)] at h2
  have h5 := emp_inj (fun i _ => (Nat.and_le_left).trans_lt (campo_lt k T i))
    (fun i _ => campo_lt k T i) h2 i (List.mem_range.mpr hi)
  rw [mul_one, Nat.and_two_pow_sub_one_eq_mod] at h5
  rw [← h5]
  exact Nat.mod_lt _ h3

/-- The fields of `T` are in strictly increasing order. -/
noncomputable def crecen (k N T : Nat) : Bool :=
  domina k (Nat.pred N) (Nat.add (Nat.mod T (Nat.shiftLeft 1 (Nat.mul k (Nat.pred N)))) (unos k (Nat.pred N)))
    (Nat.shiftRight T k)

lemma crecen_fiel (hk : 0 < k) (h0 : T < 2^(k*N)) (hT : ∀ i < N, campo k T i < 2^(k-1) - 1)
    (h : crecen k N T = true) : ∀ i j, i < j → j < N → campo k T i < campo k T j := by
  have hs : ∀ i, campo k (T >>> k) i = campo k T (i+1) := by
    intro i
    rw [campo, campo, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      Nat.mul_succ, Nat.add_comm]
  have h1 : T >>> k = vec k (N-1) fun i => campo k T (i+1) := by
    rw [← show campo k (T >>> k) = fun i => campo k T (i+1) from funext hs, vec_campo,
      Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow]
    cases N with
    | zero => rw [show T = 0 by simpa using h0]; simp
    | succ N =>
      rw [Nat.add_sub_cancel]
      refine Nat.div_lt_of_lt_mul ?_
      rwa [← Nat.pow_add, Nat.add_comm, ← Nat.mul_succ]
  have h2 : domina k (N-1) (vec k (N-1) fun i => campo k T i + 1)
      (vec k (N-1) fun i => campo k T (i+1)) = true := by
    have h3 : (domina k (N-1) (T % (1 <<< (k*(N-1))) + unos k (N-1)) (T >>> k)) = true := h
    rwa [Nat.shiftLeft_eq, one_mul, ← vec_campo, unos_eq hk (N-1) List.length_range, ← vec_emp,
      vec_add, h1] at h3
  have h3 := domina_fiel hk le_rfl (fun i hi => by have := hT i (by omega); omega)
    (fun i hi => by have := hT (i+1) (by omega); omega) h2
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    have h4 := h3 j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · have := ih h (by omega); omega
    · omega

/-- Some field of `T` equals `D`. -/
noncomputable def esta (K U T D : Nat) : Bool :=
  Bool.not (positivos (Nat.shiftLeft 1 (Nat.pred K)) U (Nat.xor T (Nat.mul D U)))

lemma esta_fiel {K D : ℕ} (hK : 0 < K) (hD : D < 2^(K-1)) (hL : ∀ x ∈ L, f x < 2^(K-1))
    (h : esta K (unos K L.length) (emp K f L) D = true) : ∃ x ∈ L, f x = D := by
  by_contra hc
  push Not at hc
  have hle : 2^(K-1) ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
  have e : emp K f L ^^^ (D * unos K L.length) = emp K (fun x => f x ^^^ D) L := by
    rw [unos_eq hK _ rfl, emp_mul, emp_xor (fun x hx => (hL x hx).trans_le hle)
      (fun x _ => by omega)]
    exact emp_congr fun x _ => by rw [mul_one]
  have hpos : positivos (1 <<< (K-1)) (unos K L.length) (emp K f L ^^^ (D * unos K L.length)) = true := by
    rw [e, unos_eq hK _ rfl, Nat.one_shiftLeft]
    have h2 : 2^K = 2 * 2^(K-1) := by rw [← Nat.pow_succ']; congr 1; omega
    have hf : ∀ x ∈ L, f x ^^^ D < 2^(K-1) := fun x hx => Nat.xor_lt_two_pow (hL x hx) hD
    have h0 : ∀ x ∈ L, 0 < f x ^^^ D := fun x hx => Nat.pos_of_ne_zero fun h0 =>
      hc x hx (Nat.xor_eq_zero_iff.mp h0)
    change Nat.beq ((emp K (fun x => f x ^^^ D) L + (2^(K-1) - 1) * emp K (fun _ => 1) L) &&&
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
  change (!(positivos (1 <<< (K-1)) (unos K L.length) (emp K f L ^^^ (D * unos K L.length)))) = true at h
  rw [hpos] at h
  exact Bool.noConfusion h

/-- The pairs (word, gain) of two packed tables. -/
def filasP (k N F G : ℕ) : List (ℕ × ℕ) := (List.range N).map fun i => (campo k F i, campo k G i)

/-- If the joint table `F + 2^n·G` contains the pair, the pair is in the list. -/
lemma pareja_fiel {F G R g b : ℕ} (hk : n + b < k) (hF : ∀ i < N, campo k F i < 2^n)
    (hG : ∀ i < N, campo k G i < 2^b) (hF0 : F < 2^(k*N)) (hG0 : G < 2^(k*N))
    (hR : R < 2^n) (hg : g < 2^b)
    (h : esta k (unos k N) (F + 2^n*G) (R + 2^n*g) = true) : (R,g) ∈ filasP k N F G := by
  have hb : ∀ x < 2^n, ∀ y < 2^b, x + 2^n*y < 2^(k-1) := by
    intro x hx y hy
    have h1 : 2^n*(y+1) ≤ 2^n*2^b := Nat.mul_le_mul_left _ hy
    have h2 : 2^(n+b) ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add] at h2
    rw [Nat.mul_succ] at h1
    omega
  have e : F + 2^n*G = emp k (fun i => campo k F i + 2^n * campo k G i) (List.range N) := by
    conv_lhs => rw [← emp_campos hF0, ← emp_campos hG0]
    rw [emp_mul, emp_add]
  have h1 : esta k (unos k (List.range N).length)
      (emp k (fun i => campo k F i + 2^n * campo k G i) (List.range N)) (R + 2^n*g) = true := by
    rwa [List.length_range, ← e]
  obtain ⟨i,hi,he⟩ := esta_fiel (by omega) (hb _ hR _ hg)
    (fun i hi => hb _ (hF i (List.mem_range.mp hi)) _ (hG i (List.mem_range.mp hi))) h1
  have h2 := hF i (List.mem_range.mp hi)
  refine List.mem_map.mpr ⟨i,hi,?_⟩
  have h3 := congrArg (· % 2^n) he
  have h4 := congrArg (· / 2^n) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hR] at h3
  simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt h2, Nat.div_eq_of_lt hR,
    zero_add] at h4
  rw [h3, h4]

end Cert.Peso
