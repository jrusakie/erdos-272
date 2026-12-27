import Explora.CertB38x
import Explora.CertFilas38E
import Explora.CertFormas38

/-!
Medium-sized certificate from end to end: `check/five/rows38.xz` of D. O'Keefe (Erdős #272),
45,893 rules, checked by the kernel, with the catalogue generated from `formas38`.
-/
namespace Cert.Filas38
open Finset Erdos272 Cert.Filas38D

noncomputable def D : Datos where
  n := 38
  k := 44
  a := 40
  m0 := 6
  R0 := 2^19-1
  tope := 15
  e := 10000000
  w0 := 170522377
  NF := 11936
  NC := 1315
  per := 420
  pr := fun _ => 15
  F := Filas38D.F
  C := C
  Gn := Gn
  Cn := Cn
  Fi := Fi
  LC := LC
  LT := LT

theorem k1 : D.okL 19 formas38 = true := by decide +kernel
theorem k4 : D.okC = true := by decide +kernel
theorem k5 : D.okT = true := by decide +kernel
theorem k7 : D.okD Sf Si Sd Sp Sm 25179999513 = true := by decide +kernel
theorem k8 : ternasN 38 = 8094 := by decide +kernel

/-- Total price of a family on `[38]` all of whose rows have six or more elements. -/
theorem precio {F : Family} (hf : IsArithInterSet 38 F) (h6 : ∀ S ∈ F, 6 ≤ #S) : 15 * #F ≤ 8094 + 2517 := by
  have h : 10000000 * (15 * #F) ≤ 10000000 * 8094 + 25179999513 :=
    D.cotaL completa38 (by change 15 ≤ 15; omega) (by change 38 ≤ 38; omega) k1 k4 k5 total.fiel
      total.f total.i total.d total.p total.m k7 (by change 38 ≤ 38; omega) ((ternas_card 38).trans_eq k8) hf h6
  omega

/-- **Certificate `rows38` as a Lean theorem.** A legal family on `[38]` has at most 707 rows
with six or more elements (`B(38) = 713`). -/
theorem filas38 {F : Family} (hf : IsArithInterSet 38 F) : #(F.filter fun S => 6 ≤ #S) ≤ 707 := by
  have : 15 * #(F.filter fun S => 6 ≤ #S) ≤ 8094 + 2517 := precio
    ⟨(filter_subset _ _).trans hf.1, hf.2.mono (coe_subset.mpr (filter_subset _ _))⟩
    fun S hS => (mem_filter.mp hS).2
  omega

end Cert.Filas38

#print axioms Cert.Filas38.filas38
