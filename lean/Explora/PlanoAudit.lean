import Explora.PlanoArbol
import Explora.PlanoListas
import Explora.PlanoApoyo

/- Checks of the common definitions in small cases, and the axioms used. -/
namespace Erdos272.Plano
open Finset

example : hull {1,3,7} = {1,3,5,7} := by decide
example : hull {2,5} = {2,5} := by decide
example : hull {4} = {4} := by decide
example : hull {2,6,12} = {2,4,6,8,10,12} := by decide
example : (List.range 13).map (lineCount · 1) = (List.range 13).map fun L ↦ (L+1)^2/4 := by decide
example : (List.range 8).all fun a ↦ (List.range 8).all fun d ↦ (List.range 17).all fun k ↦
    decide (boxCount (a+1) (d+1) k ≤ lineCount (a+d+1) k) := by decide
example : lineCount 9 3 = boxCount 5 5 3 := by decide

/-! The tables, at points where a mistake is easy. -/
example : [21,24,25,30,31,54,55,60,61,64,65,70,71,74,75,79].map (fun n ↦ (bridgeB n,bridgeN n)) =
    [(9,9),(9,9),(10,10),(10,10),(14,14),(14,14),(14,15),(14,15),(15,15),(15,15),(15,16),(15,16),
      (16,16),(16,16),(16,17),(16,17)] := by decide
example : [80,129,130,140,141,151,152,249,250,299].map (fun n ↦ (bridgeB n,bridgeN n)) =
    [(16,18),(16,18),(17,18),(17,18),(18,18),(18,18),(28,28),(28,28),(30,30),(30,30)] := by decide
example : [28,31,32,33,34,38,51,52,79,239,240,299].map starMin =
    [19,21,21,20,21,21,21,19,22,43,34,42] := by decide
example : (tarifa 4 2,tarifa 4 3,tarifa 30 3,tarifa 31 3,tarifa 60 5) = (4,0,698,510,737) := by decide
example : ([37,38,49].map badCount,excess T7 79) = ([7446,8094,17848],180) := by decide


/-! The block bound, in the three counts of case A of §21 at `n = 24` (82, 60 and 76), and the bound
    `bills g ≤ g-1` for the bills, which vanish at the powers of two. -/
example : (contact 24 4,contact 23 3,contact 22 2+contact 21 2) = (82,60,76) := by decide
example : (List.range 40).all fun g ↦ decide (bills (g+1) ≤ g) := by decide +kernel
example : [1,2,4,8,16].map bills = [0,0,0,0,0] := by decide +kernel

end Erdos272.Plano

#print axioms Erdos272.Plano.tramo_exacto
#print axioms Erdos272.Plano.replace
#print axioms Erdos272.Plano.hull_private
#print axioms Erdos272.Plano.intrinsic_at
#print axioms Erdos272.Plano.total_price
#print axioms Erdos272.Plano.toll_far
#print axioms Erdos272.Plano.pitch_len
#print axioms Erdos272.Plano.activation
#print axioms Erdos272.Plano.clique_one
#print axioms Erdos272.Plano.clique_below
#print axioms Erdos272.Plano.clique_against
#print axioms Erdos272.Plano.residues
#print axioms Erdos272.Plano.five_share
#print axioms Erdos272.Plano.centered_long
#print axioms Erdos272.Plano.veinte
#print axioms Erdos272.Plano.witness_rel
#print axioms Erdos272.Plano.witness
#print axioms Erdos272.Plano.ap_through
#print axioms Erdos272.Plano.interval_box
#print axioms Erdos272.Plano.interval_contact
#print axioms Erdos272.Plano.empty_count
#print axioms Erdos272.Plano.line_fast
#print axioms Erdos272.Plano.t_vacio_alto
#print axioms Erdos272.Plano.u_vacio_alto
#print axioms Erdos272.Plano.bad_le
#print axioms Erdos272.Plano.Ocupado.tope
#print axioms Erdos272.Plano.Tope.use
#print axioms Erdos272.Plano.Largas.closed
#print axioms Erdos272.Plano.Largas.rr_le
#print axioms Erdos272.Plano.TablaSeis.rr_le
#print axioms Erdos272.Plano.Paso.paleta
#print axioms Erdos272.Plano.paleta_45
#print axioms Erdos272.Plano.paleta_46
#print axioms Erdos272.Plano.paleta_55
#print axioms Erdos272.Plano.paleta_56
#print axioms Erdos272.Plano.paleta_66
#print axioms Erdos272.Plano.Puente.ancho_lt
#print axioms Erdos272.Plano.three_kinds
#print axioms Erdos272.Plano.units_covered
#print axioms Erdos272.Plano.Puente.ss_lt
#print axioms Erdos272.Plano.Estrella.ss_lt
#print axioms Erdos272.Plano.cierre
#print axioms Erdos272.Plano.Bloque.crooked
#print axioms Erdos272.Plano.block_closed
#print axioms Erdos272.Plano.support_paid
#print axioms Erdos272.Plano.support
#print axioms Erdos272.Plano.soporte_uno
