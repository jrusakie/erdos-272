import Solution.LeafFan0
import Solution.LeafFan2
import Solution.LeafFan3
import Solution.LeafFan4

namespace Erdos272.Cross.Solver
open Finset
variable {L R D m s Z u N n e : ℕ}

theorem thousand (c : Challenge L R D m s Z u) (hn : 1000 ≤ L+R) : False := by
  obtain ⟨e,he,h⟩ := mode c
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact large0 c h hn
  · exact large2 c h hn
  · exact large3 c h hn
  · exact large4 c h hn

end Erdos272.Cross.Solver
