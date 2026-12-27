import Explora.RaizDoble
import Explora.RaizEncierro
import Explora.RaizCuenta

/- Audit of the results on deficient pairs at a root: the four statements of `PlanoEnunciados` with their
   exact type, without hypotheses, and the axioms of everything used elsewhere. -/
namespace Erdos272.Plano

example : Doble := doble
example : Encierro := encierro
example : Tasas := tasas
example : Raices := raices

end Erdos272.Plano

open Erdos272.Plano
#print axioms doble
#print axioms doble_cerrado
#print axioms encierro
#print axioms encierro_total
#print axioms inner_count
#print axioms tasas
#print axioms raices
#print axioms raiz_cinco
#print axioms raiz_cinco_todo
#print axioms raiz_seis
#print axioms raiz_siete
#print axioms raiz_ocho
#print axioms raiz_nueve
#print axioms raiz_seis_fuerte
#print axioms raiz_siete_fuerte
#print axioms cinco_opcional
#print axioms weights_le
#print axioms root_sum_at
#print axioms root_sum
#print axioms rate_count
#print axioms rates
#print axioms excess_nine
#print axioms raiz_count
#print axioms fuerte_count
#print axioms raiz_mass
#print axioms cinco_mass
#print axioms seis_mass
#print axioms siete_mass
#print axioms cinco_opcional_count
#print axioms faults_avail
#print axioms avail_card
