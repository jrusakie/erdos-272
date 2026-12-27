import Solution.FlowFan
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

def need (e N t : ℕ) := 30*Scale.extra e N N t + M*N^2

lemma need_mono (e N : ℕ) (ht : t ≤ w) : need e N w ≤ need e N t :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (extra_mono e N le_rfl ht)) _

lemma need_scale (e N x t : ℕ) : need e (x*N) (x*t) = x^2*need e N t := by
  unfold need
  rw [extra_scale]
  ring

lemma flat_test (he : Scale.Mode e) :
    need e 1000 81 ≤ 5*value e 1000 300 1 4 ∧
    need e 1000 300 ≤ 5*value e 1000 500 1 4 := by
  rcases he with rfl|rfl|rfl <;> decide +kernel

lemma flat_apply (hl : N*k ≤ 1000*t) (hr : 1000*t ≤ N*w)
    (ht : need e 1000 k ≤ 5*value e 1000 w 1 4) :
    need e N t ≤ 5*value e N t 1 4 := by
  have he := Nat.mul_le_mul_left (N^2) ht
  rw [← need_scale,mul_left_comm,← value_scale,mul_comm N 1000] at he
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000^2)
  rw [← need_scale,mul_left_comm,← value_scale]
  exact (need_mono e _ hl).trans (he.trans (Nat.mul_le_mul_left _ (value_mono e _ _ _ hr)))

lemma flat_ok (he : Scale.Mode e) (ht : 81*N ≤ 1000*t) (hw : t ≤ N/2) :
    need e N t ≤ 5*value e N t 1 4 := by
  rcases le_total (1000*t) (N*300) with hh|hh
  · exact flat_apply (by omega) hh (flat_test he).1
  exact flat_apply hh (by omega) (flat_test he).2

namespace Root
variable (p : Root N h F)
include p

lemma fixed_gap (hf : Face F h) (ha : ¬Anchor F h) (ht : T ∈ Omits F h) :
    2*(N-(#T-2))^2 ≤ 4*#(unused (N+1) h F)+10*N := by
  have hu := shortest_gap p.legal p.meet p.board ht
  rw [Nat.add_sub_cancel,free hf ha,card_empty] at hu
  have hc := diff_sq (x:=N-(#T-2)) (y:=N-#T) (z:=2) (by omega) (by omega)
  have := twice_pairs (N-#T)
  omega

lemma no_anchor (hf : Face F h) (ha : ¬Anchor F h) (he : Branch F h e)
    (ht : T ∈ secondary F h) (hs : ∀ S ∈ secondary F h, #T ≤ #S) : False := by
  have hF : Side N h N F := ⟨hf,.inr ⟨rfl,ha⟩⟩
  have hp := p.flat_limit (faced hf) (p.test he.2.1)
  have hv := p.credit hF he
  rw [Nat.sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hv
  have ht' := (secondary_mem.mp ht).1
  have hu := p.fixed_gap hf ha ht'
  have h3 := p.triple ht'
  have hz := p.scaled hF he (p.long ht') (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ #T)])
  have hk := flat_ok he.1 (p.long ht') ((Nat.sub_le_sub_right (p.upper ht) 2).trans (by omega))
  unfold need value at hk
  linarith only [hk,hv,hz,Nat.mul_le_mul_left M hu,Nat.mul_lt_mul_of_pos_left hp M_pos,
    Nat.mul_le_mul_left M (Nat.mul_le_mul_right N p.large),Nat.zero_le (M*N)]

end Root
end Erdos272.Flow
