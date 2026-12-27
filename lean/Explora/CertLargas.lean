import Explora.CertCompleta
import Explora.CertDatos

/-! Long rows: the catalogue of `[n]` is obtained by translating a complete list of shapes in `[N]`. -/
namespace Cert
open Finset Erdos272 Erdos272.Check

section
variable (k n h p : Nat)

/-- Number of translates of a shape that fit in `[n]` and meet the first `h` sites. -/
noncomputable def veces : Forma → Nat := Forma.rec fun _ c l =>
  Bool.rec 0 (Bool.rec h (Nat.sub (Nat.succ n) l) (Nat.ble (Nat.sub (Nat.succ n) l) h))
    (Bool.and (Nat.blt c p) (Nat.ble l n))

noncomputable def tablaL (L : List Forma) : Nat :=
  List.rec 0 (fun x _ r => Nat.add (Nat.mul (Forma.rec (fun D _ _ => D) x : Nat) (unos (Nat.succ k) (veces n h p x)))
    (Nat.shiftLeft r (Nat.mul k (veces n h p x)))) L

noncomputable def ganaL (L : List Forma) : Nat :=
  List.rec 0 (fun x _ r => Nat.add (Nat.mul (Forma.rec (fun _ c _ => Nat.sub p c) x : Nat) (unos k (veces n h p x)))
    (Nat.shiftLeft r (Nat.mul k (veces n h p x)))) L

noncomputable def cuentaL (L : List Forma) : Nat := List.rec 0 (fun x _ r => Nat.add (veces n h p x) r) L

noncomputable def filasL (L : List Forma) : List (ℕ × ℕ) :=
  L.flatMap fun x => (List.range (veces n h p x)).map fun m => (x.D * 2^m, p - x.c)
end

variable {k n h p N p0 : ℕ} {L : List Forma}

lemma veces_eq (x : Forma) : veces n h p x = if x.c < p ∧ x.l ≤ n then min (n+1-x.l) h else 0 := by
  obtain ⟨D,c,l⟩ := x
  change (Bool.rec 0 (Bool.rec h (n+1-l) (Nat.ble (n+1-l) h)) (Nat.blt c p && Nat.ble l n) : ℕ) =
    if c < p ∧ l ≤ n then min (n+1-l) h else 0
  have h1 : (Nat.blt c p && Nat.ble l n) = true ↔ c < p ∧ l ≤ n := by
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  by_cases hc : c < p ∧ l ≤ n
  · rw [ite_eq_left hc, h1.mpr hc]
    change (Bool.rec h (n+1-l) (Nat.ble (n+1-l) h) : ℕ) = _
    by_cases h2 : n+1-l ≤ h
    · rw [Nat.ble_eq_true_of_le h2, min_eq_left h2]
    · rw [Bool.eq_false_iff.mpr fun hc => h2 (Nat.le_of_ble_eq_true hc), min_eq_right (by omega)]
  · rw [ite_eq_right hc, Bool.eq_false_iff.mpr fun h => hc (h1.mp h)]

lemma emp_const (hk : 0 < k) (g M : ℕ) : emp k (fun _ => g) (List.range M) = g * unos k M := by
  rw [unos_eq hk M List.length_range, emp_mul]
  exact emp_congr fun _ _ => (mul_one g).symm

lemma emp_corre (D M : ℕ) : emp k (fun m => D * 2^m) (List.range M) = D * unos (k+1) M := by
  rw [unos_eq (Nat.succ_pos k) M List.length_range, ← vec_emp, ← vec_emp, vec, vec, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [one_mul, mul_assoc, ← Nat.pow_add, Nat.succ_mul, Nat.add_comm i]

lemma tablaL_eq : tablaL k n h p L = emp k Prod.fst (filasL n h p L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : filasL n h p (x :: L) = (List.range (veces n h p x)).map (fun m => (x.D * 2^m, p - x.c)) ++
      filasL n h p L := by rw [filasL, List.flatMap_cons]; rfl
    rw [e, emp_append, ← ih, List.length_map, List.length_range, emp_map]
    obtain ⟨D,c,l⟩ := x
    change D * unos (k+1) _ + (tablaL k n h p L) <<< (k * _) = _
    rw [Nat.shiftLeft_eq, mul_comm (tablaL k n h p L), ← emp_corre]
    rfl

lemma ganaL_eq (hk : 0 < k) : ganaL k n h p L = emp k Prod.snd (filasL n h p L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : filasL n h p (x :: L) = (List.range (veces n h p x)).map (fun m => (x.D * 2^m, p - x.c)) ++
      filasL n h p L := by rw [filasL, List.flatMap_cons]; rfl
    rw [e, emp_append, ← ih, List.length_map, List.length_range, emp_map]
    obtain ⟨D,c,l⟩ := x
    change (p - c) * unos k _ + (ganaL k n h p L) <<< (k * _) = _
    rw [Nat.shiftLeft_eq, mul_comm (ganaL k n h p L), ← emp_const hk]
    rfl

lemma cuentaL_eq : cuentaL n h p L = (filasL n h p L).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : filasL n h p (x :: L) = (List.range (veces n h p x)).map (fun m => (x.D * 2^m, p - x.c)) ++
      filasL n h p L := by rw [filasL, List.flatMap_cons]; rfl
    rw [e, List.length_append, ← ih, List.length_map, List.length_range]
    rfl

lemma mem_filasL {y : ℕ × ℕ} : y ∈ filasL n h p L ↔ ∃ x ∈ L, ∃ m < veces n h p x, y = (x.D * 2^m, p - x.c) := by
  rw [filasL, List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,m,List.mem_range.mp hm,rfl⟩
  · rintro ⟨x,hx,m,hm,rfl⟩
    exact ⟨x,hx,List.mem_map.mpr ⟨m,List.mem_range.mpr hm,rfl⟩⟩

/-- An odd number times a power of two determines both factors. -/
lemma impar_unico {D E m t : ℕ} (hD : D % 2 = 1) (hE : E % 2 = 1) (h : D * 2^m = E * 2^t) : D = E ∧ m = t := by
  have aux : ∀ {D E m t : ℕ}, D % 2 = 1 → D * 2^m = E * 2^t → t ≤ m := by
    intro D E m t hD h
    by_contra hc
    obtain ⟨s,rfl⟩ : ∃ s, t = m + (s+1) := ⟨t-m-1, by omega⟩
    have h1 : D * 2^m = (E * 2^(s+1)) * 2^m := by rw [h, Nat.pow_add]; ring
    have h2 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) h1
    rw [Nat.pow_succ, ← mul_assoc] at h2
    omega
  have h1 : m = t := le_antisymm (aux hE h.symm) (aux hD h)
  subst h1
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) h, rfl⟩

lemma filasL_nodup (hC : Completa N p0 L) : ((filasL n h p L).map Prod.fst).Nodup := by
  have h1 : ∀ L : List Forma, (∀ x ∈ L, x.D % 2 = 1) → (L.Pairwise fun x y => x.D < y.D) →
      ((filasL n h p L).map Prod.fst).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; exact List.nodup_nil
    | cons x L ih =>
      intro hi ho
      rw [List.pairwise_cons] at ho
      have e : filasL n h p (x :: L) = (List.range (veces n h p x)).map (fun m => (x.D * 2^m, p - x.c)) ++
        filasL n h p L := by rw [filasL, List.flatMap_cons]; rfl
      rw [e, List.map_append, List.nodup_append]
      refine ⟨?_, ih (fun y hy => hi y (List.mem_cons_of_mem _ hy)) ho.2, ?_⟩
      · rw [List.map_map]
        refine List.nodup_range.map ?_
        intro a b hab
        exact (impar_unico (hi x List.mem_cons_self) (hi x List.mem_cons_self) hab).2
      · intro a ha b hb he
        rw [List.map_map] at ha
        obtain ⟨m,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
        obtain ⟨y,hy,t,_,rfl⟩ := mem_filasL.mp hz
        have := (impar_unico (hi x List.mem_cons_self) (hi y (List.mem_cons_of_mem _ hy)) he).1
        have := ho.1 y hy
        omega
  exact h1 L hC.impar hC.orden

/-- Private triples counted with the pairs of a larger board. -/
lemma priv_le_grande {R : ℕ} (hn : n ≤ N) (hR : R < 2^n) : priv N R ≤ #(privadas n R) := by
  classical
  refine (priv_le (hR.trans_le (Nat.pow_le_pow_right (by decide) hn))).trans (card_le_card ?_)
  intro t ht
  obtain ⟨h1,h2,h3,h4,h5⟩ := mem_filter.mp ht
  obtain ⟨_,h6,h7,h8,h9⟩ := mem_filter.mp h1
  have hin : t.1 + t.2.2 < n := by
    by_contra! hc
    rw [Nat.testBit_lt_two_pow (hR.trans_le (Nat.pow_le_pow_right (by decide) hc))] at h4
    exact Bool.noConfusion h4
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h6,h7,hin,h9⟩,h2,h3,h4,h5⟩
  simp only [mem_product, mem_range]; omega

lemma tam_grande {R : ℕ} (hn : n ≤ N) (hR : R < 2^n) : tam n R = tam N R := by
  rw [← puntos_card, ← puntos_card]
  congr 1
  ext i
  rw [mem_puntos hR, mem_puntos (hR.trans_le (Nat.pow_le_pow_right (by decide) hn))]

/-- **The translated catalogue covers every long row.** -/
theorem cobertura_larga (hC : Completa N p0 L) (hp : p ≤ p0) (hn : n ≤ N) {R : ℕ} (hR : R < 2^n)
    (h6 : 6 ≤ tam n R) (hw : 0 < R &&& (2^h-1)) :
    p ≤ #(privadas n R) ∨ ∃ g, (R, g) ∈ filasL n h p L ∧ p ≤ #(privadas n R) + g := by
  have h1 := priv_le_grande hn hR
  by_cases hf : priv N R < p
  · right
    have hRN : R < 2^N := hR.trans_le (Nat.pow_le_pow_right (by decide) hn)
    have h0 : R ≠ 0 := by rintro rfl; simp at hw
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
    rw [h2] at hf h1
    obtain ⟨x,hx,rfl⟩ := hC.todas D (hDR.trans_lt hRN) hD h6 (hf.trans_le hp)
    obtain ⟨l0,l1,l2,_⟩ := hC.largo x hx
    have hc := hC.cuenta x hx
    have hln : x.l + m ≤ n := by
      by_contra hc
      have h4 : 2^n ≤ 2^m * 2^(x.l-1) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h5 := Nat.mul_le_mul_left (2^m) l1
      omega
    have hmh : m < h := by
      obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hw.ne'
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
      by_contra hc
      have h4 := hi.1
      rw [he, mul_comm, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq] at h4
      omega
    refine ⟨p - x.c, mem_filasL.mpr ⟨x,hx,m,?_,?_⟩, by omega⟩
    · rw [veces_eq, ite_eq_left ⟨by omega, by omega⟩]
      exact lt_min (by omega) hmh
    · rw [he, mul_comm]
  · exact Or.inl (by omega)

lemma filasL_lt (hC : Completa N p0 L) : ∀ y ∈ filasL n h p L, y.1 < 2^n := by
  intro y hy
  obtain ⟨x,hx,m,hm,rfl⟩ := mem_filasL.mp hy
  obtain ⟨l0,_,l2,_⟩ := hC.largo x hx
  rw [veces_eq] at hm
  split at hm
  · have h1 := lt_of_lt_of_le hm (min_le_left _ _)
    calc x.D * 2^m < 2^x.l * 2^m := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos m)
      _ = 2^(x.l+m) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  · omega

namespace Datos

/-- The tables of rows and gains come from translating the shapes. The price is `tope`. -/
noncomputable def okL (D : Datos) (h : Nat) (L : List Forma) : Bool :=
  Datos.rec (fun n k _ _ _ tope _ _ NF _ _ _ F _ Gn _ _ _ _ =>
    Bool.and (Nat.beq (tablaL k n h tope L) F) (Bool.and (Nat.beq (ganaL k n h tope L) Gn)
      (Nat.beq (cuentaL n h tope L) NF))) D

/-- **Bound for long rows**: families all of whose rows have six or more elements. -/
theorem cotaL (D : Datos) {R : List Regla} {Sh : List Forma} {SF SI SD P m Q h T N p0 : ℕ}
    (hC : Completa N p0 Sh) (hp : D.tope ≤ p0) (hnN : D.n ≤ N)
    (h1 : D.okL h Sh = true) (h5 : D.okC = true) (h6 : D.okT = true)
    (hR : ∀ r ∈ R, r.Fiel D.k D.n D.F D.C)
    (hSF : (R.map (izqF D.k)).sum = SF) (hSI : (R.map (izqC D.k)).sum = SI)
    (hSD : (R.map (derC D.k)).sum = SD) (hP : (R.map paga).sum = P) (hm : (R.map masa).sum = m)
    (h7 : D.okD SF SI SD P m Q = true) (hh : D.n ≤ 2*h) (hT : #(ternas D.n) ≤ T)
    {F : Family} (hf : IsArithInterSet D.n F) (hs : ∀ S ∈ F, 6 ≤ #S) :
    D.e * (D.tope * #F) ≤ D.e * T + Q := by
  obtain ⟨n,k,a,m0,R0,tope,e,w0,NF,NC,per,pr,F0,C,Gn,Cn,Fi,LC,LT⟩ := D
  dsimp only at *
  change (Nat.beq (tablaL k n h tope Sh) F0 && (Nat.beq (ganaL k n h tope Sh) Gn &&
    Nat.beq (cuentaL n h tope Sh) NF)) = true at h1
  change (cascosOk n LC && (Nat.beq (cascoV k LC) C && (Nat.beq (costeV k LC) Cn && Nat.beq LC.length NC)))
    = true at h5
  change (Nat.blt 0 per && (faseOk k (2^n-1) F0 NF per LT && (faseTodas w0 LT per && Nat.beq (faseV k LT) Fi)))
    = true at h6
  change ((Nat.blt 0 k && (Nat.ble n k && (Nat.blt n a && Nat.blt (paresL n).length (2^a-1)))) &&
    (Nat.blt (m + faseMasa LT + e * (tope + n)) (2^(k-1)) && (Nat.ble (P + w0) Q &&
      (domina k NF (e * Gn) (SF + Fi) && domina k NC SD (SI + e * Cn))))) = true at h7
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h1 h5 h6 h7
  obtain ⟨a1,a2,a3⟩ := h1
  obtain ⟨c4,c5,c6,c7⟩ := h5
  obtain ⟨d1,d2,d3,d4⟩ := h6
  obtain ⟨⟨hk,b1,b2,b3⟩,b4,b5,b6,b7⟩ := h7
  obtain ⟨F',f1,f2,f3,f5⟩ := pivote hh hf
    fun S hS => card_pos.mp (by have := hs S hS; omega)
  have hb : ∀ {S}, S ∈ F' → S ⊆ Icc 1 n := fun hs => mem_powerset.mp (f1.1 hs)
  have hw : ∀ A ∈ palabras F', 0 < A &&& (2^h-1) := fun A hA => by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
    exact toca (hb hS) (f5 S hS)
  have hs6 : ∀ A ∈ palabras F', 6 ≤ tam n A := fun A hA => by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
    obtain ⟨T,hT,he⟩ := f3 S hS
    rw [tam_word (hb hS), he]; exact hs T hT
  have hM := legal_palabras f1
  have := montajeL (pr := fun _ => tope) (L := filasL n h tope Sh) b1 hk hM
    (fun hc => by simpa using hw 0 hc) (filasL_lt hC)
    (fun x hx => by obtain ⟨_,_,_,_,rfl⟩ := mem_filasL.mp hx; exact Nat.sub_le _ _)
    (filasL_nodup hC) (fun A hA => cobertura_larga hC hp hnN (hM.1 A hA) (hs6 A hA) (hw A hA))
    (tablaL_eq.symm.trans a1) ((ganaL_eq hk).symm.trans a2) (cuentaL_eq.symm.trans a3)
    c4 (by rw [c5]; exact Nat.beq_refl _) (by rw [c6]; exact Nat.beq_refl _) c7 d1 d2 d3
    (by rw [d4]; exact Nat.beq_refl _) hR hSF hSI hSD hP hm b6 b7 b4
  rw [suma_palabras f1 (fun _ => tope), f2 (fun _ => tope), sum_const, smul_eq_mul, mul_comm #F] at this
  have := Nat.mul_le_mul_left e hT
  omega
end Datos

end Cert
