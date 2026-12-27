import Explora.CertFilas21D
import Explora.CertFilas21E
import Explora.CertDatos

/-!
End-to-end pilot: the certificate `check/five/rows21.xz` of D. O'Keefe (Erdős #272),
checked by the kernel, and the bound for families deduced from it.
-/
namespace Cert.Filas21
open Finset Erdos272 Erdos272.Check Cert.Filas21D

/-- Prices: 3 for a quartet, 9 for a larger row. -/
noncomputable def pr (s : Nat) : Nat := Bool.rec 9 3 (Nat.beq s 4)

/-- The data of the certificate. -/
noncomputable def D : Datos where
  n := 21
  k := 36
  a := 23
  m0 := 4
  R0 := 2047
  tope := 9
  e := 100000
  w0 := 426629
  NF := 3619
  NC := 285
  per := 60
  pr := pr
  F := Filas21D.F
  C := C
  Gn := Gn
  Cn := Cn
  Fi := Fi
  LC := LC
  LT := LT

/-! ### Checks done by the kernel -/

theorem k1 : D.okF = true := by decide +kernel
theorem k2 : D.okG = true := by decide +kernel
theorem k3 : D.okN = true := by decide +kernel
theorem k4 : D.okC = true := by decide +kernel
theorem k5 : D.okT = true := by decide +kernel
theorem k6 : legal 36 (2^21-1) 32 Filas21D.F C 10 todo = true := by decide +kernel
theorem k7 : D.okD (pliega (izqF 36) Nat.add todo) (pliega (izqC 36) Nat.add todo)
    (pliega (derC 36) Nat.add todo) (pliega paga Nat.add todo) (pliega masa Nat.add todo) 47699997 = true := by
  decide +kernel
theorem k8 : ternasN 21 = 1230 := by decide +kernel

/-! ### Consequence for families -/

theorem pr_le (s : ℕ) : pr s ≤ 9 := by
  unfold pr; cases Nat.beq s 4 <;> decide

theorem pr_eq (s : ℕ) : pr s + (if s = 4 then 6 else 0) = 9 := by
  unfold pr
  by_cases h : s = 4
  · subst h; rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)]

/-- Price bound for every legal family on `[21]` whose rows have at least four elements. -/
theorem precio {F : Family} (hf : IsArithInterSet 21 F) (h4 : ∀ S ∈ F, 4 ≤ #S) :
    ∑ S ∈ F, pr #S ≤ 1706 := by
  have h : 100000 * ∑ S ∈ F, pr #S ≤ 100000 * 1230 + 47699997 :=
    D.cota (h := 11) k1 k2 k3 k4 k5 (legal_fiel (n := 21) (k := 36) (by omega) (by omega) (by omega) k6)
      (pliega_suma _ _).symm (pliega_suma _ _).symm (pliega_suma _ _).symm (pliega_suma _ _).symm
      (pliega_suma _ _).symm k7 pr_le rfl (by change 21 ≤ 22; omega) (by change 0 < 4; omega)
      ((ternas_card 21).trans_eq k8) hf h4
  omega

/-- **Pilot.** O'Keefe's certificate `rows21` as a Lean theorem. -/
theorem filas21 {F : Family} (hf : IsArithInterSet 21 F) (h4 : ∀ S ∈ F, 4 ≤ #S) :
    9 * #F ≤ 1706 + 6 * #(F.filter fun S => #S = 4) := by
  have h1 := precio hf h4
  have h2 : ∑ S ∈ F, pr #S + 6 * #(F.filter fun S => #S = 4) = 9 * #F := by
    rw [card_filter, mul_sum, ← sum_add_distrib, mul_comm 9, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun S _ => ?_
    have h3 := pr_eq #S
    by_cases h : #S = 4
    · rw [ite_eq_left h] at h3 ⊢; omega
    · rw [ite_eq_right h] at h3 ⊢; omega
  omega

end Cert.Filas21

#print axioms Cert.Filas21.filas21
