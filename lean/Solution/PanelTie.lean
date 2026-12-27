import Solution.Panel
import Solution.Missing
namespace Erdos272.Panel
open Finset Diagram
open scoped Classical
variable {F G H J : Family} {n h x y : ℕ} {S T U P : Row} {e : Cord} {w : Row → ℚ}
  {D : Finset Cord}

def Tie (G : Family) (S : Row) : Prop :=
  ∀ T ∈ G, 1 ≤ #(S ∩ T) ∧ #(S ∩ T) ≤ 2

lemma sum_inc (S T : Row) :
    (∑ e ∈ edges S, inc (two e) T) = (#(S ∩ T)).choose 2 := by
  have he := card_two (Subset.refl S) T
  rw [Scale.edges_exact] at he
  rw [he]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ hxy
  have hi : two (x,y) ⊆ S := insert_subset (mem_edges.mp hxy).1
    (singleton_subset_iff.mpr (mem_edges.mp hxy).2.1)
  simp [inc,hi]

lemma sum_point (S T : Row) :
    (∑ x ∈ S, inc (one x) T) = #(S ∩ T) := by
  rw [card_one (Subset.refl S) T]
  exact sum_congr rfl fun x hx ↦ by simp [inc,one,hx]

lemma tie_dot (hS : Tie G S) (hT : T ∈ G) :
    (∑ e ∈ edges S, inc (two e) T) = (∑ x ∈ S, inc (one x) T) - 1 := by
  rw [sum_inc,sum_point]
  obtain ⟨h1,h2⟩ := hS T hT
  rcases (show #(S ∩ T) = 1 ∨ #(S ∩ T) = 2 by omega) with he|he <;>
    rw [he] <;> norm_num

lemma tie_zero (hS : Tie G S) (hv : Vanish G w) :
    (∑ e ∈ edges S, weight G w (two e)) = 0 := by
  simp only [weight]
  rw [sum_comm]
  calc
    _ = ∑ T ∈ G, ((∑ x ∈ S, w T * inc (one x) T) - w T) := by
      refine sum_congr rfl fun T hT ↦ ?_
      rw [← mul_sum,← mul_sum,tie_dot hS hT,mul_sub,mul_one]
    _ = 0 := by
      rw [sum_sub_distrib,hv.const,sub_zero,sum_comm]
      exact sum_eq_zero fun x _ ↦ hv.site x

def Peel (H : Family) : Prop :=
  ∀ J ⊆ H, J.Nonempty → ∃ S ∈ J, ∃ e ∈ edges S, e ∉ shadow (J.erase S)

def Resolves (G H : Family) (D : Finset Cord) : Prop :=
  ∀ w, Vanish G w → (∀ e ∈ shadow H \ D, weight G w (two e) = 0) →
    ∀ e ∈ shadow H, weight G w (two e) = 0

lemma peel_one (hv : Vanish G w) (hS : Tie G S) (he : e ∈ edges S)
    (hz : ∀ i ∈ edges S, i ≠ e → weight G w (two i) = 0) :
    weight G w (two e) = 0 := by
  have heq := tie_zero hS hv
  rwa [sum_eq_single_of_mem e he hz] at heq

lemma peel_step (hs : S ∈ H) (ht : Tie G S)
    (he : e ∈ edges S) (hfree : e ∉ shadow (H.erase S))
    (hdD : D ⊆ shadow (H.erase S)) (hr : Resolves G (H.erase S) D) :
    Resolves G H (insert e D) := by
  have hu : shadow (H.erase S) ⊆ shadow H := shadow_mono (erase_subset _ _)
  have heq : shadow H = edges S ∪ shadow (H.erase S) := by
    conv => lhs; rw [← insert_erase hs]
    simp only [shadow,biUnion_insert]
  intro w hv hz
  have hz' : ∀ i ∈ shadow (H.erase S), weight G w (two i) = 0 := by
    refine hr w hv ?_
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    refine hz _ (mem_sdiff.mpr ⟨hu hi,?_⟩)
    simp [hni,show i ≠ e from fun h ↦ hfree (h ▸ hi)]
  intro i hi
  by_cases hn : i = e
  · subst i
    refine peel_one hv ht he ?_
    intro j hj hne
    by_cases hj' : j ∈ shadow (H.erase S)
    · exact hz' _ hj'
    · exact hz _ (mem_sdiff.mpr ⟨by rw [heq];exact mem_union_left _ hj,
        by simp [hne,show j ∉ D from fun h ↦ hj' (hdD h)]⟩)
  by_cases h : i ∈ D
  · exact hz' _ (hdD h)
  exact hz _ (mem_sdiff.mpr ⟨hi,by simp [hn,h]⟩)

end Erdos272.Panel
