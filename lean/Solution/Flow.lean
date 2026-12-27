import Solution.FlowFlat
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

lemma Root.facing (p : Root N h F) (hf : Face F h) : False := by
  obtain ⟨e,he⟩ := branch_exists F h
  obtain ⟨T,ht,hs⟩ := exists_min_image (secondary F h) Finset.card (p.issue (faced hf))
  by_cases ha : Anchor F h
  · have hh := mem_Icc.mp p.board
    exact closed he.1 (by omega : h-1 ≤ N) (p.long (secondary_mem.mp ht).1)
      (p.upper ht) (p.push hf ha he ht hs)
  exact p.no_anchor hf ha he ht hs

/-- In a strict family on at least 5001 sites, deleting the rows through
    any point leaves more than one five-hundredth of (n−1)^2 crooked rows. -/
theorem forced (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F)
    (hh : h ∈ Icc 1 n) (hn : 5000 ≤ n-1) : (n-1)^2 < 500*#(Omits (crooked F) h) := by
  by_contra! hle
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel] at hn hle
    have p : Root N h F := ⟨hn,hh,hf,hst,hle⟩
    by_cases hr : Face F h
    · exact p.facing hr
    obtain ⟨q,hq⟩ := p.turn hr
    exact q.facing hq

end Erdos272.Flow
