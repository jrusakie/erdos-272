import Explora.CertCatalogo
import Explora.CertBusca

/-!
A row of six elements with at most 14 private triples contains a four-term progression.
This is why the catalogue of long rows can be generated quickly.
-/
namespace Cert
open Finset

variable {N D : ℕ}

/-- Sum over the elements of a word of a function of the shifted word. -/
def sobre (N : ℕ) (G : ℕ → ℕ) (D : ℕ) : ℕ := ∑ i ∈ range N, if D.testBit i = true then G (D >>> i) else 0

lemma tam_sobre (D : ℕ) : tam N D = sobre N (fun _ => 1) D := rfl
lemma priv_sobre (D : ℕ) : priv N D = sobre N (delta N) D := rfl

/-- Elements of a word. -/
def puntos (N D : ℕ) : Finset ℕ := (range N).filter fun i => D.testBit i = true

lemma sobre_eq (G : ℕ → ℕ) (D : ℕ) : sobre N G D = ∑ i ∈ puntos N D, G (D >>> i) := by
  rw [sobre, puntos, sum_filter]

lemma puntos_card (D : ℕ) : #(puntos N D) = tam N D := by
  rw [tam_sobre, sobre_eq, sum_const, smul_eq_mul, mul_one]

lemma mem_puntos (hD : D < 2^N) {i : ℕ} : i ∈ puntos N D ↔ D.testBit i = true := by
  rw [puntos, mem_filter, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hc
  rw [Nat.testBit_lt_two_pow (hD.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hc)))] at h
  exact Bool.noConfusion h

/-- Without 4-term progressions, a contained hull can only be that of a triple in progression. -/
lemma casca_doble (H : ∀ a d, 0 < d → ¬ ∀ j < 4, D.testBit (a+d*j) = true) {x u v : ℕ}
    (hu : 0 < u) (huv : u < v) (h : Casca D x u v) : 2*u = v := by
  have hg : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left _ hu
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left u v
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right u v
  by_cases h3 : 3 ≤ t
  · exact absurd (fun j hj => h j (by
      calc Nat.gcd u v * j ≤ Nat.gcd u v * t := Nat.mul_le_mul_left _ (by omega)
        _ = v := ht.symm)) (H x _ hg)
  · have h1 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs; omega)
    have h2 : s < t := by
      by_contra hc
      have := Nat.mul_le_mul_left (Nat.gcd u v) (not_lt.mp hc)
      omega
    obtain ⟨rfl,rfl⟩ : s = 1 ∧ t = 2 := by omega
    omega

/-- Lower bound for the new triples from an explicit list of pairs. -/
lemma delta_ge (H : ∀ a d, 0 < d → ¬ ∀ j < 4, D.testBit (a+d*j) = true) (x : ℕ) (l : List (ℕ × ℕ))
    (hl : l.Nodup) (hp : ∀ p ∈ l, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧ D.testBit (x+p.1) = true ∧
      D.testBit (x+p.2) = true) :
    (l.map fun p => if 2*p.1 = p.2 then 0 else 1).sum ≤ delta N (D >>> x) := by
  classical
  have h1 : (l.map fun p => if 2*p.1 = p.2 then 0 else 1).sum = l.countP fun p => decide (2*p.1 ≠ p.2) := by
    rw [← suma_indicador]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    by_cases h : 2*p.1 = p.2 <;> simp [h]
  have hs : List.Subperm l (paresL N) := List.Nodup.subperm hl fun p hp' =>
    mem_paresL.mpr ⟨(hp p hp').1,(hp p hp').2.1,(hp p hp').2.2.1⟩
  rw [h1, delta]
  refine le_trans ?_ (hs.countP_le _)
  refine List.countP_mono_left fun p hp' h => ?_
  obtain ⟨h2,h3,_,h5,h6⟩ := hp p hp'
  rw [decide_eq_true_eq] at h ⊢
  refine ⟨by rwa [Nat.testBit_shiftRight], by rwa [Nat.testBit_shiftRight], fun hc => h ?_⟩
  refine casca_doble H (x := x) h2 h3 fun t ht => ?_
  have := hc t ht
  rwa [zero_add, Nat.testBit_shiftRight] at this

/-- The six three-term progressions that would be needed force a four-term one. -/
lemma seis_sin {a b c d e f : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < f)
    (q1 : ¬ (b+d = 2*c ∧ c+e = 2*d)) (q2 : ¬ (a+d = 2*b ∧ b+e = 2*d)) (q3 : ¬ (a+c = 2*b ∧ b+e = 2*c))
    (c1 : a+c = 2*b ∨ a+d = 2*b ∨ a+e = 2*b ∨ a+f = 2*b)
    (c2 : a+d = 2*c ∨ a+e = 2*c ∨ a+f = 2*c) (c3 : b+d = 2*c ∨ b+e = 2*c ∨ b+f = 2*c)
    (c4 : a+e = 2*d ∨ b+e = 2*d ∨ c+e = 2*d) (c5 : a+f = 2*d ∨ b+f = 2*d ∨ c+f = 2*d)
    (c6 : a+f = 2*e ∨ b+f = 2*e ∨ c+f = 2*e ∨ d+f = 2*e) : False := by
  rcases c3 with c3|c3|c3 <;> rcases c2 with c2|c2|c2 <;> omega

lemma tres_de {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : ¬ (p ∧ q) ∧ ¬ (p ∧ r) ∧ ¬ (q ∧ r)) :
    2 ≤ (if p then 0 else 1) + (if q then 0 else 1) + (if r then 0 else 1) ∧
    ((if p then 0 else 1) + (if q then 0 else 1) + (if r then 0 else 1) = 2 → p ∨ q ∨ r) := by
  split_ifs <;> simp_all

lemma cuatro_de {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    (h : ¬ (p ∧ q) ∧ ¬ (p ∧ r) ∧ ¬ (p ∧ s) ∧ ¬ (q ∧ r) ∧ ¬ (q ∧ s) ∧ ¬ (r ∧ s)) :
    3 ≤ (if p then 0 else 1) + (if q then 0 else 1) + (if r then 0 else 1) + (if s then 0 else 1) ∧
    ((if p then 0 else 1) + (if q then 0 else 1) + (if r then 0 else 1) + (if s then 0 else 1) = 3 →
      p ∨ q ∨ r ∨ s) := by
  split_ifs <;> simp_all

/-- Six increasing integers without a four-term progression contain at most five three-term ones. -/
lemma seis_cuenta {a b c d e f : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < f)
    (q1 : ¬ (b+d = 2*c ∧ c+e = 2*d)) (q2 : ¬ (a+d = 2*b ∧ b+e = 2*d)) (q3 : ¬ (a+c = 2*b ∧ b+e = 2*c)) :
    15 ≤ ((if a+c = 2*b then 0 else 1) + (if a+d = 2*b then 0 else 1) + (if a+e = 2*b then 0 else 1)
      + (if a+f = 2*b then 0 else 1))
    + ((if a+d = 2*c then 0 else 1) + (if a+e = 2*c then 0 else 1) + (if a+f = 2*c then 0 else 1))
    + ((if b+d = 2*c then 0 else 1) + (if b+e = 2*c then 0 else 1) + (if b+f = 2*c then 0 else 1))
    + ((if a+e = 2*d then 0 else 1) + (if b+e = 2*d then 0 else 1) + (if c+e = 2*d then 0 else 1))
    + ((if a+f = 2*d then 0 else 1) + (if b+f = 2*d then 0 else 1) + (if c+f = 2*d then 0 else 1))
    + ((if a+f = 2*e then 0 else 1) + (if b+f = 2*e then 0 else 1) + (if c+f = 2*e then 0 else 1)
      + (if d+f = 2*e then 0 else 1)) := by
  obtain ⟨a1,b1⟩ := cuatro_de (p := a+c = 2*b) (q := a+d = 2*b) (r := a+e = 2*b) (s := a+f = 2*b)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨a2,b2⟩ := tres_de (p := a+d = 2*c) (q := a+e = 2*c) (r := a+f = 2*c) ⟨by omega, by omega, by omega⟩
  obtain ⟨a3,b3⟩ := tres_de (p := b+d = 2*c) (q := b+e = 2*c) (r := b+f = 2*c) ⟨by omega, by omega, by omega⟩
  obtain ⟨a4,b4⟩ := tres_de (p := a+e = 2*d) (q := b+e = 2*d) (r := c+e = 2*d) ⟨by omega, by omega, by omega⟩
  obtain ⟨a5,b5⟩ := tres_de (p := a+f = 2*d) (q := b+f = 2*d) (r := c+f = 2*d) ⟨by omega, by omega, by omega⟩
  obtain ⟨a6,b6⟩ := cuatro_de (p := a+f = 2*e) (q := b+f = 2*e) (r := c+f = 2*e) (s := d+f = 2*e)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  generalize (if a+c = 2*b then 0 else 1) + (if a+d = 2*b then 0 else 1) + (if a+e = 2*b then 0 else 1)
      + (if a+f = 2*b then 0 else 1) = s1 at *
  generalize (if a+d = 2*c then 0 else 1) + (if a+e = 2*c then 0 else 1) + (if a+f = 2*c then 0 else 1) = s2 at *
  generalize (if b+d = 2*c then 0 else 1) + (if b+e = 2*c then 0 else 1) + (if b+f = 2*c then 0 else 1) = s3 at *
  generalize (if a+e = 2*d then 0 else 1) + (if b+e = 2*d then 0 else 1) + (if c+e = 2*d then 0 else 1) = s4 at *
  generalize (if a+f = 2*d then 0 else 1) + (if b+f = 2*d then 0 else 1) + (if c+f = 2*d then 0 else 1) = s5 at *
  generalize (if a+f = 2*e then 0 else 1) + (if b+f = 2*e then 0 else 1) + (if c+f = 2*e then 0 else 1)
      + (if d+f = 2*e then 0 else 1) = s6 at *
  by_contra hc
  have e1 : s1 = 3 := by clear b1 b2 b3 b4 b5 b6 q1 q2 q3; omega
  have e2 : s2 = 2 := by clear b1 b2 b3 b4 b5 b6 q1 q2 q3; omega
  have e3 : s3 = 2 := by clear b1 b2 b3 b4 b5 b6 q1 q2 q3; omega
  have e4 : s4 = 2 := by clear b1 b2 b3 b4 b5 b6 q1 q2 q3; omega
  have e5 : s5 = 2 := by clear b1 b2 b3 b4 b5 b6 q1 q2 q3; omega
  have e6 : s6 = 3 := by clear b1 b2 b3 b4 b5 b6 q1 q2 q3; omega
  exact seis_sin h1 h2 h3 h4 h5 q1 q2 q3 (b1 e1) (b2 e2) (b3 e3) (b4 e4) (b5 e5) (b6 e6)

/-- **Four-term progression lemma.** -/
theorem cuatro (hD : D < 2^N) (ht : tam N D = 6) (hf : priv N D ≤ 14) :
    ∃ a d, 0 < d ∧ ∀ j < 4, D.testBit (a + d*j) = true := by
  by_contra hc
  have H : ∀ a d, 0 < d → ¬ ∀ j < 4, D.testBit (a+d*j) = true := fun a d hd h => hc ⟨a,d,hd,h⟩
  have h6 : #(puntos N D) = 6 := by rw [puntos_card, ht]
  let r := (puntos N D).orderEmbOfFin h6
  have hm : ∀ i, D.testBit (r i) = true := fun i =>
    (mem_puntos hD).mp ((puntos N D).orderEmbOfFin_mem h6 i)
  have hn : ∀ i, r i < N := fun i => mem_range.mp (mem_filter.mp ((puntos N D).orderEmbOfFin_mem h6 i)).1
  have mono : ∀ i j, i < j → r i < r j := fun i j h => r.strictMono h
  have h1 := mono 0 1 (by decide)
  have h2 := mono 1 2 (by decide)
  have h3 := mono 2 3 (by decide)
  have h4 := mono 3 4 (by decide)
  have h5 := mono 4 5 (by decide)
  have n5 := hn 5
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  have m3 := hm 3
  have m4 := hm 4
  have m5 := hm 5
  generalize r 0 = a at *
  generalize r 1 = b at *
  generalize r 2 = c at *
  generalize r 3 = d at *
  generalize r 4 = e at *
  generalize r 5 = f at *
  have cuatroAP : ∀ x y z w : ℕ, D.testBit x = true → D.testBit y = true → D.testBit z = true →
      D.testBit w = true → x < y → ¬ (x + z = 2*y ∧ y + w = 2*z) := by
    rintro x y z w hx hy hz hw hxy ⟨e1,e2⟩
    refine H x (y-x) (by omega) fun j hj => ?_
    interval_cases j
    · simpa using hx
    · rwa [show x + (y-x)*1 = y by omega]
    · rwa [show x + (y-x)*2 = z by omega]
    · rwa [show x + (y-x)*3 = w by omega]
  have key := seis_cuenta h1 h2 h3 h4 h5 (cuatroAP b c d e m1 m2 m3 m4 h2) (cuatroAP a b d e m0 m1 m3 m4 h1)
    (cuatroAP a b c e m0 m1 m2 m4 h1)
  have bit : ∀ x y, x < y → D.testBit y = true → D.testBit (x+(y-x)) = true := fun x y h hy => by
    rwa [show x+(y-x) = y by omega]
  have t1 := delta_ge (N := N) H a [(b-a,c-a),(b-a,d-a),(b-a,e-a),(b-a,f-a),(c-a,d-a),(c-a,e-a),(c-a,f-a),
    (d-a,e-a),(d-a,f-a),(e-a,f-a)] (by simp [List.nodup_cons]; omega) (by
      have := bit a b (by omega) m1; have := bit a c (by omega) m2; have := bit a d (by omega) m3
      have := bit a e (by omega) m4; have := bit a f (by omega) m5
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> refine ⟨?_,?_,?_,?_,?_⟩ <;>
        first | assumption | (dsimp only; omega))
  have t2 := delta_ge (N := N) H b [(c-b,d-b),(c-b,e-b),(c-b,f-b),(d-b,e-b),(d-b,f-b),(e-b,f-b)]
    (by simp [List.nodup_cons]; omega) (by
      have := bit b c (by omega) m2; have := bit b d (by omega) m3
      have := bit b e (by omega) m4; have := bit b f (by omega) m5
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl|rfl|rfl|rfl|rfl|rfl) <;> refine ⟨?_,?_,?_,?_,?_⟩ <;>
        first | assumption | (dsimp only; omega))
  have t3 := delta_ge (N := N) H c [(d-c,e-c),(d-c,f-c),(e-c,f-c)]
    (by simp [List.nodup_cons]; omega) (by
      have := bit c d (by omega) m3; have := bit c e (by omega) m4; have := bit c f (by omega) m5
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl|rfl|rfl) <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> first | assumption | (dsimp only; omega))
  have t4 := delta_ge (N := N) H d [(e-d,f-d)] (by simp) (by
      have := bit d e (by omega) m4; have := bit d f (by omega) m5
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p rfl
      refine ⟨?_,?_,?_,?_,?_⟩ <;> first | assumption | (dsimp only; omega))
  have t5 : delta N (D >>> a) + (delta N (D >>> b) + (delta N (D >>> c) + delta N (D >>> d))) ≤ priv N D := by
    rw [priv_sobre, sobre_eq]
    have : ({a,b,c,d} : Finset ℕ) ⊆ puntos N D := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> exact (mem_puntos hD).mpr (by assumption)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset this)
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
  have conv : ∀ x y z : ℕ, x < y → y < z → (if 2*(y-x) = z-x then 0 else 1) = if x+z = 2*y then 0 else 1 := by
    intro x y z hxy hyz
    by_cases h : x+z = 2*y
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at t1 t2 t3 t4
  rw [conv a b c (by omega) (by omega), conv a b d (by omega) (by omega), conv a b e (by omega) (by omega),
    conv a b f (by omega) (by omega), conv a c d (by omega) (by omega), conv a c e (by omega) (by omega),
    conv a c f (by omega) (by omega), conv a d e (by omega) (by omega), conv a d f (by omega) (by omega),
    conv a e f (by omega) (by omega)] at t1
  rw [conv b c d (by omega) (by omega), conv b c e (by omega) (by omega), conv b c f (by omega) (by omega),
    conv b d e (by omega) (by omega), conv b d f (by omega) (by omega), conv b e f (by omega) (by omega)] at t2
  rw [conv c d e (by omega) (by omega), conv c d f (by omega) (by omega), conv c e f (by omega) (by omega)] at t3
  rw [conv d e f (by omega) (by omega)] at t4
  clear conv bit cuatroAP H hc mono hm hn
  linarith

end Cert
