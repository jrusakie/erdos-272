import Explora.PlanoVacio
import Explora.PlanoCert

/- Entry point of the case tree: exactly what is assumed in order to close 21 ≤ n ≤ 299, and the
   assembly that turns it into the exact value. Compared with `Hojas`, the following are already discharged
   here: the assembly for 21–27, the upper range of the two leaves with `H₃ = ∅`, and the case in which all
   rows have six or more sites for 28 to 38. The leaves receive as hypotheses the bounds for `r` and `s` that
   come from the shared statements (`Puentes`, `Estrellas`, `Seis`, `Largas`), so that each leaf is
   independent of the proofs of those statements.
   Section numbers refer to D. O'Keefe, A sharp bound for families with arithmetic progression
   intersections, v1 ("the article"). -/
namespace Erdos272.Plano
open Finset Erdos272.Star
open scoped Classical

variable {F : Family} {n : ℕ}

/-- The premises. Each field is a statement of the article, or a certificate, with explicit hypotheses. -/
structure Pendiente : Prop where
  /-- §9, lem:bridge. -/
  puentes : Puentes
  /-- §11, lem:star. -/
  estrellas : Estrellas
  /-- Orders 21–27. -/
  veinte : Veinte
  /-- §14.4: enumeration of positions. The article carries it out up to 57; from 44 on it is not needed. -/
  u_vacio : ∀ n F h x, 28 ≤ n → n ≤ 43 → PairCase n F h x → Common n F 3 = ∅ → False
  /-- §14.6. -/
  u_uno : ∀ n F h x, 28 ≤ n → n ≤ 51 → PairCase n F h x → #(Common n F 3) = 1 →
    ss n F < starMin n → False
  /-- §14.5. -/
  u_dos : ∀ n F h x, 28 ≤ n → n ≤ 299 → PairCase n F h x → #(Common n F 3) = 2 →
    ss n F < starMin n → False
  /-- §19.1. -/
  centro_corto : ∀ n F h, 28 ≤ n → n ≤ 51 → Strict n F → Common n F 3 = {h} →
    (∀ A ⊆ Icc 1 n, #A = 2 → 2 ≤ #(Skips F A)) → ss n F < starMin n → False
  /-- §19.1, without using case U. -/
  centro_largo : ∀ n F h, 52 ≤ n → n ≤ 299 → Strict n F → Common n F 3 = {h} →
    ss n F < starMin n → False
  /-- §19.3: enumeration of positions. From 74 on the statement is proved (`t_vacio_alto`). -/
  t_vacio : ∀ n F, 28 ≤ n → n ≤ 73 → TripleCase n F → Common n F 3 = ∅ → False
  /-- §19.4. -/
  t_ancho : ∀ n F, 28 ≤ n → n ≤ 299 → TripleCase n F → 2 ≤ #(Common n F 3) →
    ss n F < bridgeN n → False
  /-- Common lemmas of §20 (six:gain6, six:prefix, six:upper, six:sevens). -/
  seis : Seis
  /-- Certificate `rows28`, in the form `Largas`. -/
  filas28 : Largas 28 14 1381
  /-- Certificate `rows37`, in the form `Largas`. With it, `r ≤ 5` at 36 and 37. -/
  filas37 : Largas 37 15 2151
  /-- §21. -/
  l_cuatro : ∀ n F, 28 ≤ n → n ≤ 79 → LargeCase n F → (∃ S ∈ F, #S = 4) →
    ss n F < bridgeB n → rr n F ≤ (if n ≤ 37 then 5 else 6) → False
  /-- §17 (1). -/
  l_cinco : ∀ n F, 28 ≤ n → n ≤ 36 → LargeCase n F → (∀ S ∈ F, 5 ≤ #S) → (∃ S ∈ F, #S = 5) →
    ss n F < bridgeB n → rr n F ≤ 5 → False
  /-- §17 (2). -/
  l_cinco_medio : ∀ n F, 37 ≤ n → n ≤ 79 → LargeCase n F → (∀ S ∈ F, 5 ≤ #S) →
    (∃ S ∈ F, #S = 5) → ss n F < bridgeB n → (rr n F ≤ 6 ∨ 50 ≤ n ∧ rr n F = 7 ∧ ss n F = 7) →
    False
  /-- §20: only `m = 6`, `r ≤ 7` (`r = 6` if `n ≤ 49`) and not `r = s = 7` remain. -/
  l_seis : ∀ n F, 39 ≤ n → n ≤ 79 → LargeCase n F → (∀ S ∈ F, 6 ≤ #S) → (∃ S ∈ F, #S = 6) →
    ss n F < bridgeB n → rr n F ≤ 7 → (n ≤ 49 → rr n F = 6) → ¬ (rr n F = 7 ∧ ss n F = 7) → False
  /-- §22. -/
  l_grande : ∀ n F, 80 ≤ n → n ≤ 299 → LargeCase n F → ss n F < bridgeB n → False

lemma Pendiente.estrella (P : Pendiente) (h1 : 21 ≤ n) (h2 : n ≤ 299) (hs : Strict n F) :
    ss n F < starMin n := (P.estrellas n h1 h2).ss_lt hs (by omega)

lemma Pendiente.puente (P : Pendiente) (h1 : 21 ≤ n) (h2 : n ≤ 299) (c : LargeCase n F) :
    ss n F < bridgeB n := (P.puentes n h1 h2).1.ss_lt c.strict (by omega) c.four

lemma Pendiente.tabla (P : Pendiente) : TablaSeis := tabla_resto P.filas28 P.filas37

theorem Pendiente.seis_hoja (P : Pendiente) (h1 : 37 ≤ n) (h2 : n ≤ 79) (c : LargeCase n F)
    (h6 : ∀ S ∈ F, 6 ≤ #S) : False := by
  by_cases h38 : n ≤ 38
  · exact filas_seis (by omega) h38 c.strict h6
  have h : 39 ≤ n := by omega
  have hb := P.puente (by omega) (by omega) c
  by_cases h49 : n ≤ 49
  · have hr := P.seis.rr_le h1 h49 c.strict c.four
    have hm := c.strict.min_rr (by omega) h6
    have hx : ∃ S ∈ F, #S = 6 := by
      by_contra! hu
      have := c.strict.min_rr (m:=7) (by omega) fun S hS ↦ by
        have := h6 S hS
        have := hu S hS
        omega
      omega
    exact P.l_seis n F h h2 c h6 hx hb (by omega) (fun _ ↦ by omega) (by omega)
  · obtain ⟨hx,hr⟩ := P.seis.tope n F (by omega) h2 c.strict h6
    exact P.l_seis n F h h2 c h6 hx hb hr (fun h ↦ absurd h h49)
      (P.seis.sietes n F (by omega) h2 c.strict h6 hx)

theorem Pendiente.hojas (P : Pendiente) : Hojas where
  u_corto _ _ _ _ h1 h2 c := P.veinte.u_corto h1 h2 c
  u_vacio n F h x h1 h2 c h0 := by
    by_cases h : n ≤ 43
    · exact P.u_vacio n F _ _ h1 h c h0
    · exact u_vacio_alto (by omega) c h0
  u_uno n F h x h1 h2 c h0 := P.u_uno n F h x h1 h2 c h0 (P.estrella (by omega) (by omega) c.strict)
  u_dos n F h x h1 h2 c h0 := P.u_dos n F h x h1 h2 c h0 (P.estrella (by omega) h2 c.strict)
  centro_corto n F h h1 h2 hs h0 hp :=
    P.centro_corto n F h h1 h2 hs h0 hp (P.estrella (by omega) (by omega) hs)
  centro_largo n F h h1 h2 hs h0 := P.centro_largo n F h h1 h2 hs h0 (P.estrella (by omega) h2 hs)
  t_corto _ _ h1 h2 c := P.veinte.t_corto h1 h2 c
  t_vacio n F h1 h2 c h0 := by
    by_cases h : n ≤ 73
    · exact P.t_vacio n F h1 h c h0
    · exact t_vacio_alto (by omega) c h0
  t_ancho n F h1 h2 c h0 := P.t_ancho n F h1 h2 c h0
    ((P.puentes n (by omega) h2).2.ancho_lt c.strict (by omega) c.three h0)
  l_corto _ _ h1 h2 c := P.veinte.l_corto h1 h2 c
  l_cuatro n F h1 h2 c h4 := by
    refine P.l_cuatro n F h1 h2 c h4 (P.puente (by omega) (by omega) c) ?_
    split_ifs with h37
    · exact P.tabla.rr_le paleta_45 h1 h37 c.strict c.four
    by_cases h49 : n ≤ 49
    · exact P.seis.rr_le (by omega) h49 c.strict c.four
    · exact Nat.lt_succ_iff.mp
        ((P.seis.prefijo_corto n F (by omega) h2 c.strict c.four).1 h4)
  l_cinco n F h1 h2 c h5 := by
    by_cases hx : ∃ S ∈ F, #S = 5
    · exact P.l_cinco n F h1 h2 c h5 hx (P.puente (by omega) (by omega) c)
        (P.tabla.rr_le paleta_45 h1 (by omega) c.strict c.four)
    · refine filas_seis (by omega) (by omega) c.strict fun S hS ↦ ?_
      push Not at hx
      have := h5 S hS
      have := hx S hS
      omega
  l_cinco_medio n F h1 h2 c h5 hx := by
    refine P.l_cinco_medio n F h1 h2 c h5 hx (P.puente (by omega) (by omega) c) ?_
    by_cases h49 : n ≤ 49
    · exact Or.inl (P.seis.rr_le h1 h49 c.strict c.four)
    · by_cases h7 : 7 ≤ rr n F
      · exact Or.inr ⟨by omega,
          (P.seis.prefijo_corto n F (by omega) h2 c.strict c.four).2 h5 hx h7⟩
      · exact Or.inl (by omega)
  l_seis _ _ h1 h2 c h6 := P.seis_hoja h1 h2 c h6
  l_grande n F h1 h2 c := P.l_grande n F h1 h2 c (P.puente (by omega) h2 c)

/-- Given the premises, the exact value in the whole range. -/
theorem cierre (P : Pendiente) (h1 : 21 ≤ n) (h2 : n ≤ 299) :
    maxArithInterCard n = erdos_272.answer n := tramo_exacto P.hojas h1 h2

end Erdos272.Plano
