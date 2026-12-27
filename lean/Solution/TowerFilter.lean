import Solution.TowerTest

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma sample_formula (hd : 0 < d) (hx : x ∈ runs a d k) (hy : x+m ∈ runs a d k) :
    sampler x m (runs a d k) =
    1 - (if 2*d ∣ m then 1 else 0) - (if 3*d ∣ m then 1 else 0) := by
  have hh (t : ℕ) (ht : t ≤ m) : x+t ∈ runs a d k ↔ d ∣ t := by
    simpa only [Nat.add_sub_cancel_left] using
      segment_iff (x:=x+t) hd hx hy (by omega) (by omega)
  have he (r : ℕ) (hr : 0 < r) : r*d ∣ m ↔ r ∣ m ∧ d ∣ m/r := by
    constructor
    · rintro ⟨i,rfl⟩
      rw [mul_assoc,Nat.mul_div_cancel_left _ hr]
      exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
    rintro ⟨hi,hj⟩
    have hu := Nat.mul_dvd_mul_left r hj
    rwa [Nat.mul_div_cancel' hi] at hu
  have h2 := hh (m/2) (by omega)
  have h3 := hh (m/3) (by omega)
  have h4 := hh (2*(m/3)) (by omega)
  have hv : (d ∣ m/3 ∧ d ∣ 2*(m/3)) ↔ d ∣ m/3 :=
    ⟨And.left,fun h ↦ ⟨h,dvd_mul_of_dvd_right h _⟩⟩
  simp only [sampler,inc,insert_subset_iff,singleton_subset_iff,hx,hy,h2,h3,h4,
    and_true,true_and,ite_true,hv,he 2 (by decide),he 3 (by decide)]
  have hi (p q : Prop) [Decidable p] [Decidable q] :
      (if p then if q then (1:ℚ) else 0 else 0) = if p ∧ q then 1 else 0 := by
    by_cases h : p <;> simp [h]
  simp only [hi]

lemma sample_cases (hm : 0 < m) (hd : 0 < d) (hp : sampler x m (runs a d k) ≠ 0) :
    m = d ∨ 5*d ≤ m := by
  obtain ⟨hx,hy⟩ := sample_ends hp
  rw [sample_formula hd hx hy] at hp
  have hu := (segment_iff hd hx hy (Nat.le_add_right _ _) le_rfl).mp hy
  rw [Nat.add_sub_cancel_left] at hu
  obtain ⟨i,rfl⟩ := hu
  simp only [Nat.mul_comm 2 d,Nat.mul_comm 3 d,Nat.mul_dvd_mul_iff_left hd] at hp
  by_cases h : 5 ≤ i
  · exact .inr (by rw [Nat.mul_comm 5 d];exact Nat.mul_le_mul_left d h)
  interval_cases i
  · simp at hm
  · simp
  all_goals norm_num at hp

lemma sample_outer (hd : 0 < d) (hx : x ∈ runs a d 7) (hy : x+5*d ∈ runs a d 7) :
    sampler x (5*d) (runs a d 7) ≠ 0 := by
  rw [sample_formula hd hx hy]
  simp only [Nat.mul_comm 2 d,Nat.mul_comm 3 d,Nat.mul_comm 5 d,
    Nat.mul_dvd_mul_iff_left hd]
  norm_num

end Tower
end Erdos272.Diagram
