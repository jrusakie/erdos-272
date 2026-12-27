import Explora.RaizChico
import Explora.RaizNumero
import Explora.RaizCat0
import Explora.RaizCat1
import Explora.RaizCat2
import Explora.RaizCat3

/- The whole catalogue is closed, and the finite table of loose sites is correct. -/
namespace Erdos272.Plano.Raiz

theorem closed : allTree (entry rules catalogue) catalogue = true :=
  all_node (all_node (all_node ok0 (by decide +kernel) ok1) (by decide +kernel)
      (all_node ok2 (by decide +kernel) ok3)) (by decide +kernel)
    (all_node (all_node ok4 (by decide +kernel) ok5) (by decide +kernel)
      (all_node ok6 (by decide +kernel) ok7))

theorem rooted : known catalogue (mask [1]) (mask []) = true := by decide +kernel

theorem table_ok : table rules = true := by decide +kernel

theorem primes6_ok : primes6 = true := by decide +kernel

theorem fair : ∀ r ∈ rules, r.Fair ∧ r.c ≤ 6 := by
  unfold Rule.Fair
  decide

end Erdos272.Plano.Raiz

#print axioms Erdos272.Plano.Raiz.closed
