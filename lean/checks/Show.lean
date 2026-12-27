import Explora.Conclusion

/-!
Prints the definitions behind the problem and the main theorems with their full types
and axioms. The output must equal checks/Show.expected.
Run from the directory lean/, after `lake build`:  lake env lean checks/Show.lean
-/

set_option pp.fullNames true
set_option pp.proofs true
set_option format.width 110

-- The problem, as in Google DeepMind Formal Conjectures, and the value.
#print Set.IsAPOfLengthWith
#print Set.IsAPOfLength
#print Erdos272.IsArithInterSet
#print Erdos272.maxArithInterCard
#print Erdos272.erdos_272.answer

-- Without hypotheses.
#check (@Erdos272.lower_bound : ∀ n : ℕ, 1 ≤ n → Erdos272.erdos_272.answer n ≤ Erdos272.maxArithInterCard n)
#check (Erdos272.Summary.small : ∀ n : ℕ, 1 ≤ n → n ≤ 12 → Erdos272.maxArithInterCard n = Erdos272.erdos_272.answer n)
#check (@Erdos272.exact_8000 : ∀ {n : ℕ}, 8000 ≤ n → Erdos272.maxArithInterCard n = Erdos272.erdos_272.answer n)

-- With hypotheses. `Pendiente` is the structure of the 18 premises, printed through its constructor.
#check (Erdos272.Summary.reduction :
  (∀ n : ℕ, 1 ≤ n ∧ n ≤ 20 ∨ 300 ≤ n → Erdos272.maxArithInterCard n = Erdos272.erdos_272.answer n) →
  Erdos272.Plano.Pendiente → ∀ n ≥ 1, Erdos272.maxArithInterCard n = Erdos272.erdos_272.answer n)
#check @Erdos272.Plano.cierre
#check @Erdos272.Plano.Pendiente.mk

-- Lemmas of the paper of D. O'Keefe, without hypotheses other than those of each lemma.
#check @Erdos272.centered_upper
#check @Erdos272.two_members_upper
#check @Erdos272.Plano.tramo_exacto
#check @Erdos272.Plano.u_vacio_alto
#check @Erdos272.Plano.t_vacio_alto
#check @Erdos272.Plano.filas_seis
#check @Erdos272.Plano.rr_cinco
#check @Erdos272.Plano.ligera
#check @Erdos272.Plano.doble
#check @Erdos272.Plano.tasas
#check @Erdos272.Plano.encierro
#check @Erdos272.Plano.raices
#check @Erdos272.Wu.sparse
#check @Erdos272.Reja.soporte
#check @Erdos272.Reja.aspera
#check @Erdos272.Reja.rejilla
#check @Erdos272.Reserva.reservado

#print axioms Erdos272.lower_bound
#print axioms Erdos272.Summary.small
#print axioms Erdos272.exact_8000
#print axioms Erdos272.Plano.cierre
#print axioms Erdos272.Summary.reduction
