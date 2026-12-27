import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import Explora.CertNucleo

/-!
Fieldwise arithmetic inside one integer, and soundness of the simultaneous test `torcidos`:
if it returns `true`, no nonzero field is an arithmetic progression.
-/
namespace Cert

variable {α : Type*} {W n : ℕ} {f g : α → ℕ} {L : List α}

/-- Integer holding the values of `f` over `L` in successive fields of `W` bits. -/
def emp (W : ℕ) (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: L => 2^W * emp W f L + f x

@[simp] lemma emp_nil : emp W f [] = 0 := rfl
@[simp] lemma emp_cons (x : α) : emp W f (x :: L) = 2^W * emp W f L + f x := rfl

lemma emp_congr (h : ∀ x ∈ L, f x = g x) : emp W f L = emp W g L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [emp_cons, emp_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), h x List.mem_cons_self]

lemma emp_add : emp W f L + emp W g L = emp W (fun x => f x + g x) L := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [emp_cons, emp_cons, emp_cons, ← ih]; ring

lemma emp_mul (c : ℕ) : c * emp W f L = emp W (fun x => c * f x) L := by
  induction L with
  | nil => simp
  | cons x L ih => rw [emp_cons, emp_cons, ← ih]; ring

lemma emp_sub (h : ∀ x ∈ L, g x ≤ f x) : emp W f L - emp W g L = emp W (fun x => f x - g x) L := by
  have : emp W (fun x => f x - g x) L + emp W g L = emp W f L := by
    rw [emp_add]
    exact emp_congr fun x hx => Nat.sub_add_cancel (h x hx)
  omega

lemma emp_append (L' : List α) : emp W f (L ++ L') = emp W f L + 2^(W*L.length) * emp W f L' := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.cons_append, emp_cons, emp_cons, ih, List.length_cons, Nat.mul_succ, Nat.pow_add]
    ring

lemma emp_lt (h : ∀ x ∈ L, f x < 2^W) : emp W f L < 2^(W*L.length) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [emp_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
    calc _ < 2^W * emp W f L + 2^W := by omega
      _ = (emp W f L + 1) * 2^W := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2

lemma emp_and (hf : ∀ x ∈ L, f x < 2^W) (hg : ∀ x ∈ L, g x < 2^W) :
    emp W f L &&& emp W g L = emp W (fun x => f x &&& g x) L := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := hf x List.mem_cons_self
    have h2 := hg x List.mem_cons_self
    rw [emp_cons, emp_cons, emp_cons, ← ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (fun y hy => hg y (List.mem_cons_of_mem _ hy))]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2,
      Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ h2)]
    split <;> simp

lemma emp_xor (hf : ∀ x ∈ L, f x < 2^W) (hg : ∀ x ∈ L, g x < 2^W) :
    emp W f L ^^^ emp W g L = emp W (fun x => f x ^^^ g x) L := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := hf x List.mem_cons_self
    have h2 := hg x List.mem_cons_self
    rw [emp_cons, emp_cons, emp_cons, ← ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (fun y hy => hg y (List.mem_cons_of_mem _ hy))]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2,
      Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow h1 h2)]
    split <;> simp

/-- Shifting the whole integer amounts to shifting each field if there is room on the left. -/
lemma emp_shift {s : ℕ} (hf : ∀ x ∈ L, f x < 2^n) (hs : n + s ≤ W) :
    emp W f L &&& (emp W f L >>> s) = emp W (fun x => f x &&& (f x >>> s)) L := by
  have hn : 2^n ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  induction L with
  | nil => simp
  | cons x L ih =>
    have h0 := hf x List.mem_cons_self
    have h1 := h0.trans_le hn
    rw [emp_cons, emp_cons, ← ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ h1,
      Nat.testBit_two_pow_mul_add _ h1,
      Nat.testBit_two_pow_mul_add _ ((Nat.and_le_left).trans_lt h1)]
    by_cases h : i < W
    · rw [ite_eq_left h, ite_eq_left h, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases h' : s + i < W
      · rw [ite_eq_left h']
      · have : (f x).testBit i = false :=
          Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this, Bool.false_and, Bool.false_and]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega), Nat.testBit_and, Nat.testBit_shiftRight,
        show s + i - W = s + (i - W) by omega]

lemma emp_inj (hf : ∀ x ∈ L, f x < 2^W) (hg : ∀ x ∈ L, g x < 2^W)
    (h : emp W f L = emp W g L) : ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := hf x List.mem_cons_self
    have h2 := hg x List.mem_cons_self
    rw [emp_cons, emp_cons] at h
    have h3 : f x = g x := by
      have := congrArg (· % 2^W) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    have h4 : emp W f L = emp W g L := by
      rw [h3] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos W) (Nat.add_right_cancel h)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h3
    · exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        (fun y hy => hg y (List.mem_cons_of_mem _ hy)) h4 y hy

lemma emp_unos : (2^W - 1) * emp W (fun _ => 1) L + 1 = 2^(W*L.length) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have := Nat.two_pow_pos W
    rw [List.length_cons, Nat.mul_succ, Nat.pow_add, ← ih, emp_cons]
    obtain ⟨c, hc⟩ : ∃ c, 2^W = c + 1 := ⟨2^W - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel]
    ring

lemma unos_eq (hW : 0 < W) (s : ℕ) (hs : L.length = s) : unos W s = emp W (fun _ => 1) L := by
  subst hs
  have h2 : 2 ≤ 2^W := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hW
  have h := emp_unos (W := W) (L := L)
  change (1 <<< (W * L.length) - 1) / (1 <<< W - 1) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, ← h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)

/-! ### Simultaneous tests -/

lemma alto {y : ℕ} (hW : 0 < W) (hy : y < 2^W) :
    y &&& 2^(W-1) = if y < 2^(W-1) then 0 else 2^(W-1) := by
  rw [Nat.and_two_pow]
  split
  · rename_i h
    rw [Nat.testBit_lt_two_pow h]; simp
  · rename_i h
    have h2 : 2^W = 2 * 2^(W-1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have : y.testBit (W-1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
        Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    rw [this]; simp

lemma positivos_fiel (hW : 0 < W) (hf : ∀ x ∈ L, f x < 2^(W-1))
    (h : positivos (2^(W-1)) (emp W (fun _ => 1) L) (emp W f L) = true) :
    ∀ x ∈ L, 0 < f x := by
  have h2 : 2^W = 2 * 2^(W-1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (W-1)
  have h1 := Nat.eq_of_beq_eq_true h
  change (emp W f L + (2^(W-1) - 1) * emp W (fun _ => 1) L) &&& (2^(W-1) * emp W (fun _ => 1) L)
    = 2^(W-1) * emp W (fun _ => 1) L at h1
  rw [emp_mul, emp_mul, emp_add, emp_and] at h1
  · have h3 := emp_inj ?_ ?_ h1
    · intro x hx
      have h4 := h3 x hx
      have h5 := hf x hx
      simp only [mul_one] at h4
      rw [alto hW (by omega)] at h4
      by_contra h6
      rw [ite_eq_left (by omega)] at h4
      omega
    · intro x hx
      exact (Nat.and_le_right).trans_lt (by omega)
    · intro x hx
      omega
  · intro x hx
    have := hf x hx
    omega
  · intro x hx
    omega

lemma poda_campos (hf : ∀ x ∈ L, f x < 2^W) (h : ∀ x ∈ L, 0 < f x) :
    poda (emp W (fun _ => 1) L) (emp W f L) = emp W (fun x => f x &&& (f x - 1)) L := by
  change emp W f L &&& (emp W f L - emp W (fun _ => 1) L) = _
  rw [emp_sub (g := fun _ => 1) (fun x hx => h x hx), emp_and hf]
  intro x hx
  exact (Nat.sub_le _ _).trans_lt (hf x hx)

lemma rellena_campos (hW : 0 < W) (hf : ∀ x ∈ L, f x < 2^(W-1)) :
    rellena W (2^(W-1)) (emp W (fun _ => 1) L) (emp W f L)
      = emp W (fun x => if f x = 0 then 11 else f x) L := by
  have h2 : 2^W = 2 * 2^(W-1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hp := Nat.two_pow_pos (W-1)
  change emp W f L + 11 * ((2^(W-1) * emp W (fun _ => 1) L -
    ((emp W f L + (2^(W-1) - 1) * emp W (fun _ => 1) L) &&& (2^(W-1) * emp W (fun _ => 1) L))) >>> (W-1)) = _
  rw [emp_mul, emp_mul, emp_add, emp_and, emp_sub]
  · have : emp W (fun x => 2^(W-1) * 1 - ((f x + (2^(W-1) - 1) * 1) &&& (2^(W-1) * 1))) L
        = 2^(W-1) * emp W (fun x => if f x = 0 then 1 else 0) L := by
      rw [emp_mul]
      apply emp_congr
      intro x hx
      have := hf x hx
      simp only [mul_one]
      rw [alto hW (by omega)]
      split <;> split <;> omega
    rw [this, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hp, emp_mul, emp_add]
    apply emp_congr
    intro x _
    split <;> omega
  · intro x _
    exact Nat.and_le_right
  · intro x hx
    have := hf x hx
    omega
  · intro x _
    omega

/-! ### Progressions as masks -/

/-- `x` is the mask of a nonempty arithmetic progression. -/
def PA (x : ℕ) : Prop := ∃ a d m, 0 < d ∧ 0 < m ∧ ∀ i, x.testBit i = true ↔ ∃ j < m, i = a + d*j

lemma PA.ne_zero {x : ℕ} (h : PA x) : x ≠ 0 := by
  obtain ⟨a,d,m,_,hm,h⟩ := h
  rintro rfl
  have := (h a).mpr ⟨0,hm,by simp⟩
  simp at this

/-- After clearing the lowest bit, every remaining bit has another set bit below it. -/
lemma bit_poda {y i : ℕ} (h : (y &&& (y-1)).testBit i = true) :
    y.testBit i = true ∧ ∃ j < i, y.testBit j = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  by_contra! hn
  have h0 : y % 2^i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < i
    · rw [Bool.eq_false_iff.mpr (hn j hj)]; simp
    · simp [hj]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
  have hp := Nat.two_pow_pos i
  have h1 := h.1
  have h2 := h.2
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h1 h2
  rw [hq, Nat.mul_div_cancel_left _ hp] at h1
  have hq0 : 0 < q := by omega
  have h3 : (y-1) / 2^i = q-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [hq, Nat.sub_mul, mul_comm q, one_mul]; omega
    · rw [hq, Nat.sub_add_cancel hq0, mul_comm q]
      have := Nat.mul_pos hp hq0
      omega
  rw [h3] at h2
  omega

lemma poda_nula {y : ℕ} (h : ∀ i j, y.testBit i = true → y.testBit j = true → i = j) :
    y &&& (y-1) = 0 := by
  by_contra hn
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hn
  obtain ⟨h1, j, hj, h2⟩ := bit_poda hi
  exact hj.ne (h _ _ h2 h1)

/-- The elements of `x` with no successor at distance `s`, as a mask. -/
def ultimos (x s : ℕ) : ℕ := x ^^^ (x &&& (x >>> s))

lemma ultimos_bit (x s i : ℕ) :
    (ultimos x s).testBit i = (x.testBit i && !x.testBit (s+i)) := by
  rw [ultimos, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  cases x.testBit i <;> cases x.testBit (s+i) <;> rfl

lemma ultimos_pos {x s : ℕ} (hx : 0 < x) (hs : 0 < s) : 0 < ultimos x s := by
  by_contra! h
  have h0 : ultimos x s = 0 := by omega
  have ht : x.testBit x.log2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have h1 := Nat.log2_self_le hx.ne'
    have h2 := Nat.lt_log2_self (n := x)
    rw [Nat.pow_succ] at h2
    rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
  have h1 := ultimos_bit x s x.log2
  rw [h0, Nat.zero_testBit, ht, Nat.testBit_lt_two_pow] at h1
  · simp at h1
  · exact (Nat.lt_log2_self (n := x)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- The three local conditions exclude progressions. -/
lemma local_torcido {x G : ℕ} (hx : x < 2^n) (hG : n ≤ 2*G+2)
    (h1 : 0 < x &&& (x-1))
    (h2 : 0 < (x &&& (x-1)) &&& ((x &&& (x-1)) - 1))
    (h3 : ∀ s, 0 < s → s ≤ G → 0 < ultimos x s &&& (ultimos x s - 1)) : ¬ PA x := by
  rintro ⟨a,d,m,hd,hm,h⟩
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl|rfl|h4
  · refine h1.ne' (poda_nula fun i j hi hj => ?_)
    obtain ⟨u,hu,rfl⟩ := (h i).mp hi
    obtain ⟨v,hv,rfl⟩ := (h j).mp hj
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 0 := by omega
    rfl
  · refine h2.ne' (poda_nula fun i j hi hj => ?_)
    have key : ∀ i, (x &&& (x-1)).testBit i = true → i = a + d := by
      intro i hi
      obtain ⟨h5,j,hj,h6⟩ := bit_poda hi
      obtain ⟨u,hu,rfl⟩ := (h i).mp h5
      obtain ⟨v,hv,rfl⟩ := (h j).mp h6
      have : v < u := by
        by_contra! hc
        have := Nat.mul_le_mul_left d hc
        omega
      obtain rfl : u = 1 := by omega
      rw [mul_one]
    rw [key i hi, key j hj]
  · have h5 : a + d*2 < n := by
      by_contra! hc
      have h6 := (h (a+d*2)).mpr ⟨2,by omega,rfl⟩
      rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hc))] at h6
      exact Bool.noConfusion h6
    refine (h3 d hd (by omega)).ne' (poda_nula fun i j hi hj => ?_)
    have key : ∀ i, (ultimos x d).testBit i = true → i = a + d*(m-1) := by
      intro i hi
      rw [ultimos_bit, Bool.and_eq_true, Bool.not_eq_true'] at hi
      obtain ⟨u,hu,rfl⟩ := (h i).mp hi.1
      by_contra hne
      have hu' : u + 1 < m := by
        by_contra! hc
        obtain rfl : u = m-1 := by omega
        exact hne rfl
      have := (h (d + (a+d*u))).mpr ⟨u+1,hu',by ring⟩
      rw [this] at hi
      exact Bool.noConfusion hi.2
    rw [key i hi, key j hj]

lemma pasos_fiel {G : ℕ} (hW : 0 < W) (hf : ∀ x ∈ L, f x < 2^n) (h0 : ∀ x ∈ L, 0 < f x)
    (hG : n + G + 1 ≤ W)
    (h : pasos (2^(W-1)) (emp W (fun _ => 1) L) (emp W f L) G = true) :
    ∀ x ∈ L, ∀ s, 0 < s → s ≤ G → 0 < ultimos (f x) s &&& (ultimos (f x) s - 1) := by
  have hn : 2^n ≤ 2^(W-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn' : 2^(W-1) ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : ∀ x ∈ L, ∀ s, ultimos (f x) s < 2^n := fun x hx s =>
    Nat.xor_lt_two_pow (hf x hx) ((Nat.and_le_left).trans_lt (hf x hx))
  induction G with
  | zero => intro x _ s h1 h2; omega
  | succ G ih =>
    change (positivos (2^(W-1)) (emp W (fun _ => 1) L) (poda (emp W (fun _ => 1) L)
      (emp W f L ^^^ (emp W f L &&& (emp W f L >>> (G+1))))) &&
      pasos (2^(W-1)) (emp W (fun _ => 1) L) (emp W f L) G) = true at h
    rw [Bool.and_eq_true] at h
    intro x hx s hs hs'
    rcases Nat.lt_or_ge s (G+1) with h1 | h1
    · exact ih (by omega) h.2 x hx s hs (by omega)
    obtain rfl : s = G+1 := by omega
    have h2 := h.1
    rw [emp_shift hf (by omega), emp_xor (fun x hx => (hf x hx).trans_le (hn.trans hn'))
      (fun x hx => (Nat.and_le_left).trans_lt ((hf x hx).trans_le (hn.trans hn')))] at h2
    rw [show (fun x => f x ^^^ (f x &&& f x >>> (G+1))) = fun x => ultimos (f x) (G+1) from rfl,
      poda_campos (fun x hx => (hu x hx _).trans_le (hn.trans hn'))
        (fun x hx => ultimos_pos (h0 x hx) hs)] at h2
    exact positivos_fiel hW (fun x hx => (Nat.and_le_left).trans_lt ((hu x hx _).trans_le hn)) h2 x hx

/-- **Soundness of the simultaneous test.** If `torcidos` returns `true` on the integer that packs the
list `L`, each element of `L` is zero or is not an arithmetic progression. -/
theorem torcidos_fiel {G : ℕ} {L : List ℕ} (h4 : 4 ≤ n) (hf : ∀ x ∈ L, x < 2^n)
    (hG : n ≤ 2*G+2) (hW : n + G + 1 ≤ W)
    (h : torcidos W G (unos W L.length) (emp W id L) = true) : ∀ x ∈ L, x = 0 ∨ ¬ PA x := by
  have hW0 : 0 < W := by omega
  have hn : 2^n ≤ 2^(W-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn' : 2^(W-1) ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  have h16 : 2^4 ≤ 2^n := Nat.pow_le_pow_right (by decide) h4
  let F : ℕ → ℕ := fun x => if x = 0 then 11 else x
  have hF : ∀ x ∈ L, F x < 2^n := by
    intro x hx
    have := hf x hx
    simp only [F]
    split <;> omega
  have hF0 : ∀ x ∈ L, 0 < F x := by
    intro x _
    simp only [F]
    split <;> omega
  unfold torcidos at h
  rw [show Nat.shiftLeft 1 (Nat.pred W) = 2^(W-1) from by
    change 1 <<< (W-1) = _
    rw [Nat.shiftLeft_eq, one_mul], unos_eq hW0 _ rfl,
    rellena_campos (f := id) hW0 (fun x hx => (hf x hx).trans_le hn)] at h
  change torcidos1 G _ _ (emp W F L) = true at h
  rw [torcidos1, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨a1,a2,a3⟩ := h
  rw [poda_campos (fun x hx => (hF x hx).trans_le (hn.trans hn')) hF0] at a1 a2
  have hV : ∀ x ∈ L, F x &&& (F x - 1) < 2^n := fun x hx => (Nat.and_le_left).trans_lt (hF x hx)
  have b1 := positivos_fiel hW0 (fun x hx => (hV x hx).trans_le hn) a1
  rw [poda_campos (fun x hx => (hV x hx).trans_le (hn.trans hn')) b1] at a2
  have b2 := positivos_fiel hW0
    (fun x hx => ((Nat.and_le_left).trans_lt (hV x hx)).trans_le hn) a2
  have b3 := pasos_fiel hW0 hF hF0 hW a3
  intro x hx
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  have e : F x = x := by simp only [F]; rw [ite_eq_right h0]
  have c1 := b1 x hx
  have c2 := b2 x hx
  have c3 := b3 x hx
  rw [e] at c1 c2 c3
  exact local_torcido (hf x hx) hG c1 c2 c3

end Cert
