import Solution.Summit8000
import Solution.Summit9000
import Solution.Summit11200
import Solution.Summit14400

namespace Erdos272
open Finset
variable {F : Family} {n : ℕ}

theorem upper_8000 (hn : 8000 ≤ n) (hf : IsArithInterSet n F) :
    #F ≤ erdos_272.answer n := by
  rcases le_or_gt 25000 n with h|h
  · exact upper_25000 h hf
  by_contra! hst
  obtain ⟨x,m,p⟩ := Integral.summit_exists hn h.le hf hst
  rcases le_total n 9000 with hl|hu
  · exact p.band8000 hn hl
  rcases le_total n 11200 with hl|hv
  · exact p.band9000 hu hl
  rcases le_total n 14400 with hl|hw
  · exact p.band11200 hv hl
  exact p.band14400 hw h.le

theorem exact_8000 (hn : 8000 ≤ n) : maxArithInterCard n = erdos_272.answer n :=
  le_antisymm ((max_le_iff _ _).mpr (fun _ hf ↦ upper_8000 hn hf))
    (lower_bound n (by omega))

end Erdos272
