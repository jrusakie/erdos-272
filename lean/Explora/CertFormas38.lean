import Explora.CertFormas38D
import Explora.CertLargas

/-! One list of shapes for all `n ≤ 38` and prices up to 15, checked by the kernel. -/
namespace Cert
noncomputable def nuevas38 : Nat → Nat := Datos.nuevas 38 40

lemma nuevas38_le (D : ℕ) (hD : D < 2^38) (h0 : D.testBit 0 = true) : nuevas38 D ≤ delta 38 D :=
  deltaN_le (n := 38) (W := 40) (by omega) hD h0 (by decide +kernel)

theorem f38a : formasOk nuevas38 38 formas38 = true := by decide +kernel
local notation "B38" => baseT nuevas38 38 15 40 (unos 40 formas38.length) (formasV 40 formas38)
theorem f38b0 : B38 0 1 = true := by decide +kernel
theorem f38b1 : B38 1 1 = true := by decide +kernel
theorem f38b2 : B38 2 2 = true := by decide +kernel
theorem f38b4 : B38 4 2 = true := by decide +kernel
theorem f38b6 : B38 6 3 = true := by decide +kernel
theorem f38b9 : B38 9 29 = true := by decide +kernel
theorem f38b : base nuevas38 38 15 40 (unos 40 formas38.length) (formasV 40 formas38) = true :=
  base_de [(0,1),(1,1),(2,2),(4,2),(6,3),(9,29)]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨f38b0,f38b1,f38b2,f38b4,f38b6,f38b9⟩)
    (by decide)
theorem f38c : cierre nuevas38 38 15 40 (unos 40 formas38.length) (formasV 40 formas38) formas38 = true := by
  decide +kernel

/-- **Complete catalogue of long rows for all `n ≤ 38`.** -/
theorem completa38 : Completa 38 15 formas38 :=
  completa_de (by omega) (by omega) nuevas38_le f38a f38b f38c

end Cert

#print axioms Cert.completa38
