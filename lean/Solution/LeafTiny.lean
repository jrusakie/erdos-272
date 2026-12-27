import Solution.LeafMode
namespace Erdos272.Cross.Solver
open Finset Balance Erdos272.Star

def slim (u d : ℕ) := spot 1 1 (1/d) (9/d) (u/d)

lemma slim_ok : ∀ u < 10, Scale.total (slim u) 11 ≤ 3 := by decide +kernel

theorem tiny {u D Z : ℕ} (c : Challenge 1 9 D 2 3 Z u) (hd : D ≤ 4) (hz : Z ≤ 8) : False := by
  have hh : Charge 1 9 D 2 u 1 1 (slim u) :=
    fun d _ _ ↦ at_spot 1 1 (1/d) (9/d) (u/d)
  have he := c.price 1 1 (by decide) _ hh
  rw [← total_segment] at he
  have hg := c.gap
  have hb : 4 ≤ hold 1 9 D 2 := by interval_cases D <;> decide
  have hl := slim_ok u (c.cut.trans_lt (by decide : 9 < 10))
  rw [show dividend D 2 = 1 by simp [dividend,hd]] at he
  change 3*(2+1)+1*21+1*hold 1 9 D 2 < 3*Z+1*(3+4)+Scale.total (slim u) 11 at he
  omega

end Erdos272.Cross.Solver
