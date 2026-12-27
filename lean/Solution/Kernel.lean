import Solution.Incidence

namespace Erdos272.Diagram
open Finset

def Kills (F : Family) (w : Row → ℚ) (U : Row) : Prop :=
  (∑ S ∈ F, w S) = 0 ∧ ∀ x ∈ edges U, weight F w (two x) = 0

def Relation (F : Family) (w : Row → ℚ) : Prop :=
  ∀ A, FirstFour A → weight F w A = 0

def Restricted (F : Family) (w : Row → ℚ) : Prop :=
  ∀ S ∈ F, w S ≠ 0 → FirstFour S ∨ Five S

variable {F : Family} {w : Row → ℚ} {U A : Row}

lemma weight_out (hf : F ⊆ U.powerset) (ha : ¬ A ⊆ U) : weight F w A = 0 := by
  apply sum_eq_zero
  intro S hs
  have hn : ¬ A ⊆ S := fun h ↦ ha (h.trans (mem_powerset.mp (hf hs)))
  simp [inc,hn]

lemma recover (hf : F ⊆ U.powerset) (hk : Kills F w U)
    (h1 : ∀ i ∈ U, weight F w (one i) = 0)
    (h3 : ∀ x ∈ edges U, weight F w (three x) = 0)
    (h4 : ∀ x ∈ edges U, weight F w (four x) = 0) : Relation F w := by
  intro A h
  by_cases ha : A ⊆ U
  · rcases h with hs|⟨a,b,c,hab,he,rfl⟩|⟨a,b,c,d,hab,he,he',rfl⟩
    · rcases (show #A = 0 ∨ #A = 1 ∨ #A = 2 by omega) with hz|ho|ht
      · rw [card_eq_zero.mp hz]
        simpa [weight,inc] using hk.1
      · obtain ⟨i,rfl⟩ := card_eq_one.mp ho
        exact h1 _ (singleton_subset_iff.mp ha)
      · obtain ⟨i,j,hij,rfl⟩ := ordered_two ht
        exact hk.2 (i,j) (mem_edges.mpr ⟨ha (mem_insert_self _ _),
          ha (mem_insert_of_mem (mem_singleton_self _)),hij⟩)
    · have hp := h3 (a,b) (mem_edges.mpr ⟨ha (mem_insert_self _ _),
        ha (mem_insert_of_mem (mem_insert_self _ _)),hab⟩)
      simpa only [three,show 2*b-a=c by omega] using hp
    · have hp := h4 (a,b) (mem_edges.mpr ⟨ha (mem_insert_self _ _),
        ha (mem_insert_of_mem (mem_insert_self _ _)),hab⟩)
      simpa only [four,show 2*b-a=c by omega,show 3*b-2*a=d by omega] using hp
  · exact weight_out hf ha

lemma squares {α : Type} {D : Finset α} {f : α → ℚ} (hs : (∑ x ∈ D, f x ^ 2) ≤ 0) :
    ∀ x ∈ D, f x = 0 := by
  have hn : ∀ x ∈ D, 0 ≤ f x ^ 2 := fun _ _ ↦ sq_nonneg _
  intro x hx
  exact (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg hn).mp
    (le_antisymm hs (sum_nonneg hn)) x hx))

theorem support (hf : F ⊆ U.powerset) (hm : Meets F) (hc : CompactMeets F) (hk : Kills F w U) :
    Restricted F w ∧ Relation F w := by
  have hs := signed hf w
  rw [diagonal hc, hk.1,show (∑ x ∈ edges U, weight F w (two x)^2) = 0 from
    sum_eq_zero fun x hx ↦ by rw [hk.2 x hx]; norm_num] at hs
  have hD : ∀ S ∈ F, 0 ≤ w S ^ 2 * defect S :=
    fun S hS ↦ mul_nonneg (sq_nonneg _) (defect_nonneg (meets_pos hm hS))
  have h0 := sum_nonneg hD
  have h1 : 0 ≤ ∑ i ∈ U, weight F w (one i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ edges U, weight F w (three i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ i ∈ edges U, weight F w (four i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · have he : (∑ S ∈ F, w S ^ 2 * defect S) = 0 := by linarith
    intro S hS hw
    have hz := (sum_eq_zero_iff_of_nonneg hD).mp he S hS
    exact tight_shape (meets_pos hm hS)
      (defect_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hw)))
  · apply recover hf hk
    · apply squares (f:=fun i ↦ weight F w (one i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (three i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (four i))
      linarith

end Erdos272.Diagram
