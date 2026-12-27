import Explora.EnlaceCubre
import Explora.EnlaceMontaje
import Explora.CertBloques

/-! One record of eq:twenties:light (O'Keefe, §18.5): the data form a structure and each kernel check
is a short boolean. `Datos.cota` gives the price bound for every legal family whose rows have
three or more sites. Weights: five for a triple through `c`, one for the others. Prices: fifteen per row;
five if it is a triple through `c`; and, for the rows of five or fewer sites that omit `c`, the number of
their own private triples. -/
namespace Cert.Peso
open Finset

structure Datos where
  n : Nat
  k : Nat
  a : Nat
  c : Nat
  e : Nat
  w0 : Nat
  NF : Nat
  NC : Nat
  per : Nat
  F : Nat
  C : Nat
  Gn : Nat
  Cn : Nat
  Fi : Nat
  LC : List Casco
  LT : List Tramo

/-- Price of a word. -/
noncomputable def precio (n c R : ℕ) : ℕ :=
  if R.testBit c = true then (if tam n R = 3 then 5 else 15)
  else if tam n R ≤ 5 then #(privadas n R) else 15

/-- Counter of private triples using the table of a list of triples. -/
noncomputable def cuenta (a : Nat) (L : List (ℕ × ℕ × ℕ)) : Nat → Nat :=
  cuantasN a (emp a cascoT L) (emp a tresT L) (emp a (fun _ => 1) L)

namespace Datos

/-- The tables of rows and gains fit in their fields and do not repeat rows. -/
noncomputable def okF : Datos → Bool := Datos.rec fun n k _ _ _ _ NF _ _ F _ Gn _ _ _ _ =>
  Bool.and (Nat.blt (Nat.add n 4) k) (Bool.and (caben k NF n F) (Bool.and (caben k NF 4 Gn) (crecen k NF F)))
/-- Triples and rows of four sites through `c`. -/
noncomputable def okR : Datos → Bool := Datos.rec fun n k a c _ _ NF _ _ F _ Gn _ _ _ _ =>
  Bool.and
    (todoS (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
      (Nat.add F (Nat.mul (Nat.pow 2 n) Gn)) 5) 2 n (Nat.shiftLeft 1 c))
    (todoS (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
      (Nat.add F (Nat.mul (Nat.pow 2 n) Gn)) 15) 3 n (Nat.shiftLeft 1 c))
/-- Rows of five sites through `c`. -/
noncomputable def okQ : Datos → Bool := Datos.rec fun n k a c _ _ NF _ _ F _ Gn _ _ _ _ =>
  todoS (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
    (Nat.add F (Nat.mul (Nat.pow 2 n) Gn)) 15) 4 n (Nat.shiftLeft 1 c)
/-- Rows of six or more sites. -/
noncomputable def okL (Sh : List Forma) : Datos → Bool := Datos.rec fun n k a c _ _ NF _ _ F _ Gn _ _ _ _ =>
  todoF n (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
    (Nat.add F (Nat.mul (Nat.pow 2 n) Gn)) 15) Sh
/-- Hulls: distinct progressions inside `[n]`, and their weights. -/
noncomputable def okC : Datos → Bool := Datos.rec fun n k _ c _ _ _ NC _ _ C _ Cn _ LC _ =>
  Bool.and (cascosOk n LC) (Bool.and (Nat.beq (cascoV k LC) C)
    (Bool.and (Nat.beq (pesoV k (pesoS c 4) LC) Cn) (Nat.beq LC.length NC)))
/-- Phases. -/
noncomputable def okT : Datos → Bool := Datos.rec fun n k _ _ _ w0 NF _ per F _ _ _ Fi _ LT =>
  Bool.and (Nat.blt 0 per) (Bool.and (faseOk k (Nat.pred (Nat.pow 2 n)) F NF per LT)
    (Bool.and (faseTodas w0 LT per) (Nat.beq (faseV k LT) Fi)))
/-- Numerical conditions and dual inequality; `T` is the bound obtained. -/
noncomputable def okD (D : Datos) (SF SI SD P m T : Nat) : Bool :=
  Datos.rec (fun n k a c e w0 NF NC _ _ _ Gn Cn Fi _ LT =>
    Bool.and (Bool.and (Nat.blt n a) (Nat.blt (ternasL n).length (Nat.pred (Nat.pow 2 a))))
      (Bool.and (Nat.blt (Nat.add (Nat.add m (faseMasa LT)) (Nat.mul e (Nat.add 15 (Nat.mul 5 n)))) (Nat.pow 2 (Nat.pred k)))
        (Bool.and (Nat.blt (Nat.add (Nat.mul e (Nat.add (ternasL n).length (Nat.mul 4 (ternasC n c).length)))
            (Nat.add P w0)) (Nat.mul e (Nat.succ T)))
          (Bool.and (domina k NF (Nat.mul e Gn) (Nat.add SF Fi))
            (domina k NC SD (Nat.add SI (Nat.mul e Cn))))))) D

lemma filasP_cobertura {n k a c NF F Gn : ℕ} {Sh : List Forma} (hC : Completa 38 15 Sh) (hn : n ≤ 38)
    (f0 : n + 4 < k) (f1 : caben k NF n F = true) (f2 : caben k NF 4 Gn = true)
    (r1 : todoS (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
      (F + 2^n * Gn) 5) 2 n (Nat.shiftLeft 1 c) = true)
    (r2 : todoS (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
      (F + 2^n * Gn) 15) 3 n (Nat.shiftLeft 1 c) = true)
    (r3 : todoS (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
      (F + 2^n * Gn) 15) 4 n (Nat.shiftLeft 1 c) = true)
    (r4 : todoF n (cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
      (F + 2^n * Gn) 15) Sh = true)
    (ha : n < a) (hl : (ternasL n).length < 2^a-1) {R : ℕ} (hR : R < 2^n) (h3 : 3 ≤ tam n R) :
    precio n c R ≤ carga n (pesoT c 4) R ∨
      ∃ g, (R,g) ∈ filasP k NF F Gn ∧ precio n c R ≤ carga n (pesoT c 4) R + g := by
  classical
  obtain ⟨g1,g2⟩ := caben_fiel (by omega) (by omega) f1
  obtain ⟨g3,g4⟩ := caben_fiel (by omega) (by omega) f2
  have hA : cuenta a (ternasL n) R ≤ #(privadas n R) :=
    (cuantasN_le ha hR (fun t ht => mem_ternasL.mp ht) (ternasL_nodup n) hl).trans (card_filter_le _ _)
  have hB : cuenta a (ternasC n c) R ≤ #((privadas n R).filter fun t => toca c t = true) := by
    refine (cuantasN_le ha hR (fun t ht => mem_ternasL.mp (List.mem_filter.mp ht).1)
      ((ternasL_nodup n).filter _) ((List.length_filter_le _ _).trans_lt hl)).trans (card_le_card ?_)
    intro t ht
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨h1,(List.mem_filter.mp h2).2⟩
  have key : ∀ p, p < 2^4 → cubre n k 4 (cuenta a (ternasL n)) (cuenta a (ternasC n c)) (unos k NF)
      (F + 2^n * Gn) p R = true → p ≤ carga n (pesoT c 4) R ∨
      ∃ g, (R,g) ∈ filasP k NF F Gn ∧ p ≤ carga n (pesoT c 4) R + g :=
    fun p hp h => cubre_fiel f0 g2 g4 g1 g3 hR hp hA hB h
  have hcar : #(privadas n R) ≤ carga n (pesoT c 4) R := by rw [carga_eq]; exact Nat.le_add_right _ _
  have largas : 6 ≤ tam n R → 15 ≤ carga n (pesoT c 4) R ∨
      ∃ g, (R,g) ∈ filasP k NF F Gn ∧ 15 ≤ carga n (pesoT c 4) R + g := fun h6 => by
    by_cases hp : #(privadas n R) < 15
    · exact key 15 (by norm_num) (todoF_fiel hC hn r4 hR h6 hp)
    · exact Or.inl (by omega)
  unfold precio
  split_ifs with h1 h2 h2
  · exact key 5 (by norm_num) (todoS_uno r1 hR h1 h2)
  · by_cases h4 : tam n R = 4
    · exact key 15 (by norm_num) (todoS_uno r2 hR h1 h4)
    · by_cases h5 : tam n R = 5
      · exact key 15 (by norm_num) (todoS_uno r3 hR h1 h5)
      · exact largas (by omega)
  · exact Or.inl hcar
  · exact largas (by omega)

/-- **Price bound of a record.** -/
theorem cota (D : Datos) {R : List Regla} {Sh : List Forma} {SF SI SD P m T : ℕ}
    (hC : Completa 38 15 Sh) (hn : D.n ≤ 38)
    (h1 : D.okF = true) (h2 : D.okR = true) (h3 : D.okQ = true) (h4 : D.okL Sh = true)
    (h5 : D.okC = true) (h6 : D.okT = true)
    (hR : ∀ r ∈ R, r.Fiel D.k D.n D.F D.C)
    (hSF : (R.map (izqF D.k)).sum = SF) (hSI : (R.map (izqC D.k)).sum = SI)
    (hSD : (R.map (derC D.k)).sum = SD) (hP : (R.map paga).sum = P) (hm : (R.map masa).sum = m)
    (h7 : D.okD SF SI SD P m T = true) {M : Finset ℕ} (hM : Legal D.n M)
    (hs : ∀ A ∈ M, 3 ≤ tam D.n A) : ∑ A ∈ M, precio D.n D.c A ≤ T := by
  obtain ⟨n,k,a,c,e,w0,NF,NC,per,F,C,Gn,Cn,Fi,LC,LT⟩ := D
  dsimp only at *
  change (Nat.blt (n+4) k && (caben k NF n F && (caben k NF 4 Gn && crecen k NF F))) = true at h1
  change (todoS _ 2 n _ && todoS _ 3 n _) = true at h2
  change (cascosOk n LC && (Nat.beq (cascoV k LC) C && (Nat.beq (pesoV k (pesoS c 4) LC) Cn &&
    Nat.beq LC.length NC))) = true at h5
  change (Nat.blt 0 per && (faseOk k (2^n-1) F NF per LT && (faseTodas w0 LT per &&
    Nat.beq (faseV k LT) Fi))) = true at h6
  change ((Nat.blt n a && Nat.blt (ternasL n).length (2^a-1)) &&
    (Nat.blt (m + faseMasa LT + e * (15 + 5*n)) (2^(k-1)) &&
      (Nat.blt (e * ((ternasL n).length + 4 * (ternasC n c).length) + (P + w0)) (e * (T+1)) &&
        (domina k NF (e * Gn) (SF + Fi) && domina k NC SD (SI + e * Cn))))) = true at h7
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1 h2 h5 h6 h7
  obtain ⟨f0,f1,f2,f3⟩ := h1
  obtain ⟨r1,r2⟩ := h2
  obtain ⟨c4,c5,c6,c7⟩ := h5
  obtain ⟨d1,d2,d3,d4⟩ := h6
  obtain ⟨⟨b0,b1⟩,b2,b3,b4,b5⟩ := h7
  obtain ⟨g1,g2⟩ := caben_fiel (by omega) (by omega) f1
  obtain ⟨g3,g4⟩ := caben_fiel (by omega) (by omega) f2
  have hp : 2^n < 2^(k-1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hord := crecen_fiel (by omega) g1 (fun i hi => by have := g2 i hi; omega) f3
  have key := montaje (q := precio n c) (v := pesoS c 4) (β := 5) (tope := 15) (L := filasP k NF F Gn)
    (by omega) (by omega) hM (fun h0 => by have := hs 0 h0; simp [tam] at this)
    (fun i u v => by
      change (Bool.rec 1 5 (toca c (i,u,v)) : ℕ) ≤ 5
      cases toca c (i,u,v) <;> decide)
    (fun x hx => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact g2 i (List.mem_range.mp hi))
    (fun x hx => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have := g4 i (List.mem_range.mp hi)
      dsimp only; omega)
    (by
      rw [filasP, List.map_map]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj he
      have hi := List.mem_range.mp hi
      have hj := List.mem_range.mp hj
      change campo k F i = campo k F j at he
      rcases lt_trichotomy i j with h | h | h
      · have := hord i j h hj; omega
      · exact h
      · have := hord j i h hi; omega)
    (fun A hA => filasP_cobertura hC hn f0 f1 f2 r1 r2 h3 h4 b0 b1 (hM.1 A hA) (hs A hA))
    (by rw [filasP, emp_map]; exact emp_campos g1)
    (by rw [filasP, emp_map]; exact emp_campos g3)
    (by rw [filasP, List.length_map, List.length_range])
    c4 c5 c6 c7 d1 d2 d3 d4 hR hSF hSI hSD hP hm b4 b5 b2
  have h8 : ∑ t ∈ ternas n, pesoS c 4 t.1 t.2.1 t.2.2 = (ternasL n).length + 4 * (ternasC n c).length :=
    peso_total
  rw [h8] at key
  have h9 : e * ∑ A ∈ M, precio n c A < e * (T+1) := by omega
  have := Nat.lt_of_mul_lt_mul_left h9
  omega

end Datos
end Cert.Peso
