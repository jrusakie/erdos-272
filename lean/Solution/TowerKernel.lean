import Solution.TowerForm

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

structure Trace (F : Family) (w : Row → ℚ) : Prop where
  short : Relation F w
  tight : ∀ S ∈ F, w S ≠ 0 → margin S = 0
  follow : ∀ S ∈ F, w S ≠ 0 → 0 < rate #S → ∃ T ∈ F, w T ≠ 0 ∧ S ⊂ T

lemma follow (hf : F ⊆ (Icc 1 n).powerset) (hz : ∑ k ∈ Icc 1 n, charges F w k = 0)
    (hs : S ∈ F) (hw : w S ≠ 0) (hr : 0 < rate #S) :
    ∃ T ∈ F, w T ≠ 0 ∧ S ⊂ T := by
  have hn : #S ∈ Icc 1 n := by
    refine mem_Icc.mpr ⟨by have := rate_pos.mp hr; omega,?_⟩
    exact (card_le_card (mem_powerset.mp (hf hs))).trans (by simp)
  have he := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ show 0 ≤ charges F w k from
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))).mp hz #S hn
  have hq : (rate #S : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hb := (mul_eq_zero.mp he).resolve_left hq
  have hz' := squares (f:=tally F #S w) hb.le (linked F #S S) (mem_image_of_mem _ hs)
  by_contra! h
  rw [tally,sum_eq_single_of_mem S hs] at hz'
  · exact hw (by simpa [flag] using hz')
  intro T ht hn
  by_cases hw' : w T = 0
  · simp [hw']
  have hh : ¬ (linked F #S T = linked F #S S ∧ #S ≤ #T) := by
    intro he
    have hu := linked_ge hs he.1 le_rfl
    have hi : T ∩ S = S := eq_of_subset_of_card_le inter_subset_right hu
    have hu' : S ⊆ T := by
      conv_lhs => rw [← hi]
      exact inter_subset_left
    exact h T ht hw' ⟨hu',fun h' ↦ hn (Subset.antisymm h' hu')⟩
  simp only [flag,ite_eq_right hh,mul_zero]

lemma trace (hf : IsArithInterSet n F) (hm : Meets F)
    (hc : Nested F) (hk : Kills F w (Icc 1 n)) : Trace F w := by
  have hs := signed hf.1 w
  rw [whole hf hc,hk.1,show (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) = 0 from
    sum_eq_zero fun x hx ↦ by rw [hk.2 x hx]; norm_num] at hs
  have hD : ∀ S ∈ F, 0 ≤ w S ^ 2 * margin S :=
    fun S hS ↦ mul_nonneg (sq_nonneg _) (margin_nonneg (meets_pos hm hS))
  have h0 := sum_nonneg hD
  have hc' : 0 ≤ ∑ k ∈ Icc 1 n, charges F w k :=
    sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 : 0 ≤ ∑ i ∈ Icc 1 n, weight F w (one i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (three i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (four i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨?_,?_,fun _ ↦ follow hf.1 (by linarith)⟩
  · apply recover hf.1 hk
    · apply squares (f:=fun i ↦ weight F w (one i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (three i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (four i))
      linarith
  intro S hS hw
  have he : (∑ S ∈ F, w S ^ 2 * margin S) = 0 := by linarith
  have hz := (sum_eq_zero_iff_of_nonneg hD).mp he S hS
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hw)

end Tower
end Erdos272.Diagram
