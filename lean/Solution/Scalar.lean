import Solution.Homogeneous

namespace Erdos272.Scale

variable {n x t e l r w : ℕ}

lemma apply_step (hn : 0 < n) (hl : n*l ≤ K*t) (hr : K*t ≤ n*r)
    (test : checkStep e l r w = true) :
    leftTest n x t t ∨ rightTest e n x t t := by
  obtain ⟨_,hw,hleft,hright⟩ := of_decide_eq_true test
  rcases le_or_gt (n*w) (K*x) with h|h
  · exact Or.inr (apply_right hn hl hr h hright)
  · have hnw : w ≠ 0 := by intro he;rw [he,mul_zero] at h;omega
    exact Or.inl (apply_left hn hl hr h.le hw (hleft.resolve_left hnw))

lemma apply_list (hn : 0 < n) (hl : n*l ≤ K*t) (hr : K*t < n*50100)
    {data : List (ℕ × ℕ)} (hc : check e l data = true) :
    leftTest n x t t ∨ rightTest e n x t t := by
  induction data generalizing l with
  | nil =>
    have hu : 50100 ≤ l := of_decide_eq_true hc
    exact (hr.not_ge ((Nat.mul_le_mul_left n hu).trans hl)).elim
  | cons p tail ih =>
    obtain ⟨r,w⟩ := p
    rw [check,Bool.and_eq_true] at hc
    rcases le_total (K*t) (n*r) with h|h
    · exact apply_step hn hl h hc.1
    · exact ih h hc.2

def Mode (e : ℕ) := e = 0 ∨ e = 2 ∨ e = 3

/-- Entire closed lower endpoint and open upper endpoint with rational
    homogeneous inequalities. Each of the 62 strips was kernel checked. -/
theorem alternatives (x : ℕ) (hn : 0 < n) (ht : 77*n ≤ 1000*t)
    (ht' : 1000*t < 501*n) (he : Mode e) :
    leftTest n x t t ∨ rightTest e n x t t := by
  have hl : n*7700 ≤ K*t := by unfold K;omega
  have hr : K*t < n*50100 := by unfold K;omega
  rcases he with rfl|rfl|rfl
  · exact apply_list hn hl hr over0
  · exact apply_list hn hl hr over2
  · exact apply_list hn hl hr over3

theorem scalar_close (x : ℕ) (hn : 0 < n) (ht : 77*n ≤ 1000*t)
    (ht' : 1000*t < 501*n) (he : Mode e)
    (hl : 2000 * target n t < 2000 * supply n x t + 4*M*n^2)
    (hr : 2000 * saving e n x t < 2000*6*extra e n x t + 24*M*n^2) : False := by
  rcases alternatives x hn ht ht' he with h|h
  · exact hl.not_ge h
  · exact hr.not_ge h

end Erdos272.Scale
