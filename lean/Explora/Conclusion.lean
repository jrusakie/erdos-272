import Explora.PlanoAudit
import Explora.PlanoCert
import Explora.RejaAspera
import Explora.RejaSoporte
import Explora.RejaRejilla
import Explora.ReservaTeorema
import Explora.EnlaceLigera
import Explora.RaizAudit
import Explora.RejaAudit
import Solution.SummitCeiling
import Solution.Order11
import Solution.Order12
import Solution.CrossDone

/- Summary module. What the Lean part of this package proves with no hypothesis, and the exact
   list of statements that it takes as hypotheses in the middle range.

   `reduction` has two hypotheses. `outer` is the published theorem of Samyak Jain for
   n ≤ 20 and n ≥ 300 (`Erdos272.outer_value_20_300` in his repository). `P : Pendiente`
   lists the propositions of Devin O'Keefe's paper that are checked here by reading and by
   computer, not by Lean. Nothing else is assumed: the case split itself is a theorem. -/
namespace Erdos272.Summary

/-- The value at every positive order, from the outer range and the listed propositions. -/
theorem reduction
    (outer : ∀ n, 1 ≤ n ∧ n ≤ 20 ∨ 300 ≤ n → maxArithInterCard n = erdos_272.answer n)
    (P : Plano.Pendiente) : ∀ n ≥ 1, maxArithInterCard n = erdos_272.answer n := by
  intro n hn
  by_cases h1 : n ≤ 20
  · exact outer n (.inl ⟨hn, h1⟩)
  by_cases h2 : 300 ≤ n
  · exact outer n (.inr h2)
  exact Plano.cierre P (by omega) (by omega)

/-- Orders settled in this package without any hypothesis. -/
theorem small (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 12) :
    maxArithInterCard n = erdos_272.answer n := by
  by_cases h : n ≤ 10
  · exact exact_ten hn h
  obtain rfl | rfl : n = 11 ∨ n = 12 := by omega
  · exact Check.exact_11
  · exact Check.exact_12

end Erdos272.Summary

#check @Erdos272.lower_bound
#check @Erdos272.centered_upper
#check @Erdos272.exact_8000
#print axioms Erdos272.lower_bound
#print axioms Erdos272.centered_upper
#print axioms Erdos272.exact_8000
#print axioms Erdos272.Summary.small
#print axioms Erdos272.Plano.tramo_exacto
#print axioms Erdos272.Plano.cierre
#print axioms Erdos272.Summary.reduction
#print axioms Erdos272.Plano.u_vacio_alto
#print axioms Erdos272.Plano.t_vacio_alto
#print axioms Erdos272.Plano.filas_seis
#print axioms Erdos272.Plano.rr_cinco
#print axioms Erdos272.Plano.ligera
#print axioms Erdos272.two_members_upper
#print axioms Erdos272.Plano.doble
#print axioms Erdos272.Plano.tasas
#print axioms Erdos272.Plano.encierro
#print axioms Erdos272.Plano.raices
#print axioms Erdos272.Wu.sparse
#print axioms Erdos272.Reja.soporte
#print axioms Erdos272.Reja.aspera
#print axioms Erdos272.Reja.rejilla
#print axioms Erdos272.Reserva.reservado
