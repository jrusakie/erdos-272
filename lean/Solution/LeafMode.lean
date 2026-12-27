import Solution.LeafRates
namespace Erdos272.Cross.Solver
open Finset Balance Erdos272.Star
open scoped Classical
variable {L R D m s Z u N n e d r lo hi t : ℕ}

def threshold (e : ℕ) := if e=0 then 5 else e

structure Mode (N D m s e : ℕ) : Prop where
  active : e=0 ∨ e=m ∧ m ≤ D
  known : e ≠ 0 → Relevant N D s e
  on_axis : ∀ d, d ∣ D → d < threshold e → d < m

lemma mode (c : Challenge L R D m s Z u) :
    ∃ e ∈ ({0,2,3,4} : Finset ℕ), Mode (L+R) D m s e := by
  have hh := c.step
  rcases c.branch with he|hr
  · refine ⟨0,by simp,.inl rfl,fun hn ↦ (hn rfl).elim,?_⟩
    intro d hd _
    have := Nat.le_of_dvd ((by decide : 0 < 2).trans_le c.gap) hd
    omega
  by_cases hm : m ≤ 4
  · refine ⟨m,by simp;omega,.inr ⟨rfl,Nat.le_of_dvd ((by decide : 0 < 2).trans_le c.gap) hr.2.1⟩,
      fun _ ↦ hr,?_⟩
    intro d _ hd
    rwa [threshold,ite_eq_right (by omega : m ≠ 0)] at hd
  refine ⟨0,by simp,.inl rfl,fun hn ↦ (hn rfl).elim,?_⟩
  intro d _ hd
  change d < 5 at hd
  omega

def modulus (e d : ℕ) := if e=0 then d else Nat.lcm e d

def start (e d lo : ℕ) :=
  let v := modulus e d
  v*((lo+v-1)/v)

lemma divides_start (hd : 0 < d) (he : modulus e d ∣ D) (hl : lo ≤ D) :
    start e d lo ≤ D := by
  have hp : 0 < modulus e d := by
    unfold modulus
    split
    · exact hd
    exact Nat.lcm_pos (by omega) hd
  obtain ⟨k,hk⟩ := he
  unfold start
  dsimp only
  rw [hk]
  apply Nat.mul_le_mul_left
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hp,mul_comm (k+1),mul_add,mul_one]
  omega

def units (N r e d : ℕ) := if d < threshold e then r/d else N/d+1

def term (N r e t lo hi d : ℕ) :=
  if d < 2 ∨ hi < start e d lo then 0 else
    area (units N r e d) (start e d lo/d) t

def bound (N r e t lo hi : ℕ) :=
  Scale.total (term N r e t lo hi) (min hi (N/(t-1)))

lemma total_segment (f : ℕ → ℕ) (k : ℕ) :
    Scale.total f k = ∑ d ∈ segment k, f d := by
  induction k with
  | zero => simp [segment,Scale.total]
  | succ k ih => rw [Balance.segment_succ,sum_insert (by simp [segment]),Scale.total,ih,add_comm]

lemma agrees (h : Mode N D m s e) (hD : d ∣ D) : modulus e d ∣ D := by
  unfold modulus
  split
  · exact hD
  next he => exact Nat.lcm_dvd (h.known he).2.1 hD

lemma bound_ok (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hn : L+R ≤ N) (hr : R ≤ r) (ht : t ≤ s) (h2 : 2 ≤ t)
    (hl : lo ≤ D) (hu : D ≤ hi) :
    Z ≤ bound N r e t lo hi := by
  let J := segment (min hi (N/(t-1)))
  let I := J.filter (Relevant (L+R) D s)
  have he : ∀ d, Relevant (L+R) D s d → d ∈ I := by
    intro d hd
    obtain ⟨hd1,hd2,hd3⟩ := hd
    have := Nat.le_of_dvd ((by decide : 0 < 2).trans_le c.gap) hd2
    have hm : d ≤ N/(t-1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      apply (Nat.mul_le_mul_left d (show t-1 ≤ (L+R)/d by omega)).trans
      exact (Nat.mul_div_le _ _).trans hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hd1,hd2,hd3⟩
  unfold bound
  rw [total_segment]
  apply (c.quota I he).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show I ⊆ J from filter_subset _ _)
    (fun _ _ _ ↦ Nat.zero_le _))
  apply sum_le_sum
  intro d hd
  obtain ⟨_,h2,hd,_⟩ := mem_filter.mp hd
  have hsv := divides_start (by omega : 0 < d) (agrees h hd) hl
  unfold term allowanceAt
  rw [ite_eq_right (show ¬(d < 2 ∨ hi < start e d lo) by omega)]
  apply area_mono _ (Nat.div_le_div_right hsv) ht
  unfold units
  by_cases hb : d < threshold e
  · rw [ite_eq_left hb,ite_eq_left (h.on_axis d hd hb)]
    exact Nat.div_le_div_right hr
  rw [ite_eq_right hb]
  split
  · exact (Nat.div_le_div_right (show R ≤ N by omega)).trans (Nat.le_succ _)
  exact Nat.add_le_add_right (Nat.div_le_div_right hn) _

end Erdos272.Cross.Solver
