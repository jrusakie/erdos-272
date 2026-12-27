import Solution.DualCost

namespace Erdos272.Cross
open Finset
variable {m g s r : ℕ}

def layers (m g s : ℕ) := ∑ k ∈ Icc s m, min (k-g) (m+1-k)

def area (m g s : ℕ) :=
  let t := max (g+1) s
  (m+2-t)*(m+1-t)/2 - (m+g+2-2*t)^2/4

lemma drop_square (z : ℕ) : z^2/4 = (z-2)^2/4 + (z-1) := by
  by_cases hz : 2 ≤ z
  · have h : (z-2)^2 + 4*(z-1) = z^2 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hz
      rw [show 2+i-2=i by omega,show 2+i-1=i+1 by omega]
      ring
    omega
  interval_cases z <;> decide

lemma layers_step (g m s : ℕ) (hs : s ≤ m) :
    layers m g s = min (s-g) (m+1-s) + layers m g (s+1) := by
  have he : Icc s m = insert s (Icc (s+1) m) := by
    ext x
    simp only [mem_insert,mem_Icc]
    omega
  unfold layers
  rw [he,sum_insert (by simp)]

lemma layers_eq (m g s : ℕ) : layers m g s = area m g s := by
  suffices h : ∀ t, g+1 ≤ t →
      layers m g t + (m+g+2-2*t)^2/4 = (m+2-t)*(m+1-t)/2 by
    have hc : layers m g s = layers m g (max (g+1) s) := by
      symm
      apply sum_subset
      · intro k hk
        simp only [mem_Icc] at hk ⊢
        omega
      intro k hk he
      simp only [mem_Icc] at hk he
      omega
    rw [hc,area]
    have := h _ (le_max_left (g+1) s)
    omega
  intro t
  induction ht : m+1-t generalizing t with
  | zero =>
    intro h
    have hem : Icc t m = ∅ := by
      ext k
      simp [show m < t by omega]
    unfold layers
    rw [hem,sum_empty,show m+g+2-2*t=0 by omega]
    simp
  | succ k ih =>
    intro h
    have he := ih (t+1) (by omega) (by omega)
    rw [layers_step g m t (by omega)]
    have hh := drop_square (m+g+2-2*t)
    rw [show m+g+2-2*t-2 = m+g+2-2*(t+1) by omega] at hh
    have hi : (m+2-t)*(m+1-t) =
        (m+2-(t+1))*(m+1-(t+1)) + 2*(m+1-t) := by
      rw [show m+2-t=k+2 by omega,show m+2-(t+1)=k+1 by omega,show m+1-(t+1)=k by omega,ht]
      ring
    rw [ht,show m+1-(t+1)=k by omega] at hi
    omega

lemma area_mono {m' g' s' : ℕ} (hm : m ≤ m') (hg : g' ≤ g) (hs : s' ≤ s) :
    area m g s ≤ area m' g' s' := by
  rw [← layers_eq,← layers_eq]
  unfold layers
  apply (sum_le_sum (s:=Icc s m) (g:=fun k ↦ min (k-g') (m'+1-k)) (fun k _ ↦ by omega)).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Nat.zero_le _)
  intro k hk
  simp only [mem_Icc] at hk ⊢
  omega

end Erdos272.Cross
