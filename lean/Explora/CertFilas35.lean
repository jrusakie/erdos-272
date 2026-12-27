import Explora.CertB35x
import Explora.CertFilas35E
import Explora.CertFormas38

/-!
`check/five/rows35.xz` of D. O'Keefe (Erdős #272), checked by the kernel. Machine-generated.
-/
namespace Cert.Filas35
open Finset Erdos272 Cert.Filas35D

noncomputable def D : Datos where
  n := 35
  k := 36
  a := 40
  m0 := 6
  R0 := 2^18-1
  tope := 15
  e := 100000
  w0 := 5929429
  NF := 9462
  NC := 1078
  per := 60
  pr := fun _ => 15
  F := Filas35D.F
  C := C
  Gn := Gn
  Cn := Cn
  Fi := Fi
  LC := LC
  LT := LT

theorem k1 : D.okL 18 formas38 = true := by decide +kernel
theorem k4 : D.okC = true := by decide +kernel
theorem k5 : D.okT = true := by decide +kernel
theorem k7 : D.okD Sf Si Sd Sp Sm 227399251 = true := by decide +kernel
theorem k8 : ternasN 35 = 6256 := by decide +kernel

/-- Total price of a legal family on `[m]`, `m ≤ 35`, all of whose rows have six or more elements. -/
theorem precio {m : ℕ} (hm : m ≤ 35) {F : Family} (hf : IsArithInterSet m F) (h6 : ∀ S ∈ F, 6 ≤ #S) :
    15 * #F ≤ 6256 + 2273 := by
  have hf' : IsArithInterSet 35 F := ⟨hf.1.trans (powerset_mono.mpr (Icc_subset_Icc_right hm)), hf.2⟩
  have h : 100000 * (15 * #F) ≤ 100000 * 6256 + 227399251 :=
    D.cotaL completa38 (by change 15 ≤ 15; omega) (by change 35 ≤ 38; omega) k1 k4 k5 total.fiel
      total.f total.i total.d total.p total.m k7 (by change 35 ≤ 2*18; omega) ((ternas_card 35).trans_eq k8) hf' h6
  omega

/-- A legal family on `[m]`, `m ≤ 35`, has at most 568 rows with six or more elements. -/
theorem filas {m : ℕ} (hm : m ≤ 35) {F : Family} (hf : IsArithInterSet m F) :
    #(F.filter fun S => 6 ≤ #S) ≤ 568 := by
  have : 15 * #(F.filter fun S => 6 ≤ #S) ≤ 6256 + 2273 := precio hm
    ⟨(filter_subset _ _).trans hf.1, hf.2.mono (coe_subset.mpr (filter_subset _ _))⟩
    fun S hS => (mem_filter.mp hS).2
  omega

/-- `n = 34`: if every row has six or more elements, |F| ≤ 568 ≤ B(34) = 570. -/
theorem cierra34 {F : Family} (hf : IsArithInterSet 34 F) (h6 : ∀ S ∈ F, 6 ≤ #S) :
    #F ≤ erdos_272.answer 34 := by
  have h := precio (by omega) hf h6
  have : erdos_272.answer 34 = 570 := by decide +kernel
  omega

/-- `n = 35`: if every row has six or more elements, |F| ≤ 568 ≤ B(35) = 604. -/
theorem cierra35 {F : Family} (hf : IsArithInterSet 35 F) (h6 : ∀ S ∈ F, 6 ≤ #S) :
    #F ≤ erdos_272.answer 35 := by
  have h := precio (by omega) hf h6
  have : erdos_272.answer 35 = 604 := by decide +kernel
  omega

end Cert.Filas35

#print axioms Cert.Filas35.filas
#print axioms Cert.Filas35.cierra34
#print axioms Cert.Filas35.cierra35
