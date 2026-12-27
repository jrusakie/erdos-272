import Solution.LeafEstimate
namespace Erdos272.Cross.Solver
open Scale
variable {e a i j k d l r u v w : ℕ}

def population (e k : ℕ) := k - k/e

lemma population_inc (e k : ℕ) :
    population e (k+1) = population e k + if e ∣ k+1 then 0 else 1 := by
  have ha := Nat.div_le_self k e
  unfold population
  rw [Nat.succ_div]
  split <;> omega

lemma population_le (h : i ≤ j) : population e i ≤ population e j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [population_inc]
    exact ih.trans (Nat.le_add_right _ _)

def edge (l r d : ℕ) := max (l/(l/d+1)) (r/(r/d+1))

lemma drops (h : 0 < d) (l : ℕ) : l/(l/d+1) < d :=
  (Nat.div_lt_iff_lt_mul (Nat.succ_pos (l/d))).mpr (Nat.lt_mul_div_succ l h)

lemma same (hu : l/(l/d+1) < u) (hd : u ≤ d) : l/u = l/d := by
  have hp : 0 < u := Nat.zero_lt_of_lt hu
  apply le_antisymm _ (Nat.div_le_div_left hd hp)
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hp,mul_comm]
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos (l/d))).mp hu

lemma block_charge (a e l r : ℕ) (hl : edge l r d ≤ k) (hk : k ≤ d) :
    total (levy a e l r) k = total (levy a e l r) (edge l r d) +
      (population e k-population e (edge l r d))*cost a (l/d) (r/d) := by
  induction k,hl using Nat.le_induction with
  | base => rw [Nat.sub_self,zero_mul,add_zero]
  | succ k hl ih =>
    have hh := population_le (e:=e) hl
    have hu := (max_lt_iff.mp (Nat.lt_succ_of_le hl))
    rw [total,ih (by omega),levy,same hu.1 hk,same hu.2 hk,population_inc]
    by_cases h : e ∣ k+1
    · have he : e ≠ 0 := by intro he;subst e;simp at h
      rw [ite_eq_left ⟨he,h⟩,ite_eq_left h,add_zero,add_zero]
    rw [ite_eq_right (by simp [h] : ¬ (e ≠ 0 ∧ e ∣ k+1)),ite_eq_right h,
      show population e k+1-population e (edge l r d)=population e k-population e (edge l r d)+1 by omega,
      add_mul,one_mul,add_assoc]

def bundles (a e l r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, d =>
    if d=0 then 0 else
    let k := edge l r d
    bundles a e l r fuel k + (population e d-population e k)*cost a (l/d) (r/d)

lemma bundles_eq (a e l r : ℕ) (hv : d ≤ v) :
    bundles a e l r v d = total (levy a e l r) d := by
  induction v generalizing d with
  | zero => rw [show d=0 by omega];rfl
  | succ v ih =>
    rw [bundles]
    split
    · next hz => rw [hz];rfl
    next hd =>
      have hp := Nat.pos_of_ne_zero hd
      have he : edge l r d < d := max_lt (drops hp l) (drops hp r)
      dsimp only
      rw [ih (by omega : edge l r d ≤ v)]
      exact (block_charge a e l r he.le le_rfl).symm

lemma fast_eq (a e l r : ℕ) : bundles a e l r r r = fees a e l r :=
  bundles_eq _ _ _ _ le_rfl

end Erdos272.Cross.Solver
