import Solution.TowerLines

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma line_delta (hd : 0 < d) (a i k : ℕ) :
    delta (a+6*d*i) d (runs a (6*d) k) =
      if i+1 < k ∧ k ≤ i+3 then 1 else 0 := by
  have he : 0 < 6*d := by omega
  have hx : a+6*d*i+6*d ∈ runs a (6*d) k ↔ i+1 < k := by
    rw [show a+6*d*i+6*d=a+6*d*(i+1) by ring,at_index he]
  by_cases h : i+1 < k
  · have h1 := (at_index he a i k).mpr (by omega)
    have h2 := hx.mpr h
    have h3 : a+6*d*i+12*d ∈ runs a (6*d) k ↔ i+2 < k := by
      rw [show a+6*d*i+12*d=a+6*d*(i+2) by ring,at_index he]
    have h4 : a+6*d*i+18*d ∈ runs a (6*d) k ↔ i+3 < k := by
      rw [show a+6*d*i+18*d=a+6*d*(i+3) by ring,at_index he]
    rw [delta,pitch_probe hd h1 h2]
    simp only [inc,insert_subset_iff,singleton_subset_iff,h1,h2,h3,h4,true_and,h]
    split_ifs <;> first | omega | norm_num
  have hn : delta (a+6*d*i) d (runs a (6*d) k) = 0 :=
    Classical.byContradiction fun ht ↦ h (hx.mp (delta_ends ht).2)
  simp [hn,h]

def sign (d x : ℕ) : ℚ := (-1 : ℚ) ^ (x/(6*d))
def test (n d : ℕ) (S : Row) : ℚ := ∑ x ∈ Icc 1 n, sign d x * delta x d S

lemma changed (hd : 0 < d) (x : ℕ) : sign d (x+6*d) = -sign d x := by
  rw [sign,sign,Nat.add_div_right _ (by omega : 0 < 6*d),pow_succ]
  ring

lemma line_zero (hd : 0 < d) (hk : 3 ≤ k)
    (hu : runs a (6*d) k ⊆ Icc 1 n) : test n d (runs a (6*d) k) = 0 := by
  let i := k-3
  let f := fun j ↦ a+6*d*j
  have hi : i+3 = k := by unfold i; omega
  have hs : ({f i,f (i+1)} : Row) ⊆ Icc 1 n :=
    insert_subset (hu (run_mem _ _ (by omega : i < k)))
      (singleton_subset_iff.mpr (hu (run_mem _ _ (by omega : i+1 < k))))
  have he : f (i+1) = f i+6*d := by unfold f;ring
  have hn : f i ≠ f (i+1) := by omega
  rw [test,← sum_subset hs]
  · rw [sum_pair hn]
    have hh (j : ℕ) (hl : j+1 < k) (hm : k ≤ j+3) : delta (f j) d (runs a (6*d) k) = 1 :=
      (line_delta hd a j k).trans (ite_eq_left ⟨hl,hm⟩)
    rw [hh i (by omega) (by omega),hh (i+1) (by omega) (by omega),he,changed hd]
    ring
  intro x _ h
  suffices hh : delta x d (runs a (6*d) k) = 0 by rw [hh,mul_zero]
  by_contra ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp (delta_ends ht).1
  have hh : j+1 < k ∧ k ≤ j+3 := by
    by_contra hv
    rw [line_delta hd,ite_eq_right hv] at ht
    exact ht rfl
  rcases (show j=i ∨ j=i+1 by omega) with rfl|rfl
  · exact h (mem_insert_self _ _)
  exact h (mem_insert_of_mem (mem_singleton_self _))

end Tower
end Erdos272.Diagram
