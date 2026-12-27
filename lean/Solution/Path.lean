import Solution.Small
import Mathlib.Data.Nat.Dist

namespace Erdos272.Star
open Finset

/-- All the steps from h to y occur inside S. The first equation
    avoids an accidental solution from truncated subtraction. -/
def path (h d : ℕ) (S : Row) (y : ℕ) : Prop :=
  (∃ k : ℕ, y+d*k = h ∧ ∀ j ≤ k, h-d*j ∈ S) ∨
  (∃ k : ℕ, h+d*k = y ∧ ∀ j ≤ k, h+d*j ∈ S)

lemma good_paths {h : ℕ} {S U : Row} (hg : Good U) (hu : U ⊆ S) (hh : h ∈ U) :
    ∃ d, ∀ y ∈ U, path h d S y := by
  obtain ⟨m,_,ha⟩ := hg
  obtain ⟨a,d,he⟩ := ha.eq
  have hm : ∀ z, z ∈ U ↔ ∃ i : ℕ, (i : ℕ∞) < m ∧ a + d*i = z := by
    intro z
    change z ∈ SetLike.coe U ↔ _
    rw [he]
    simp [Nat.mul_comm d]
  obtain ⟨b,hb,rfl⟩ := (hm _).mp hh
  refine ⟨d,?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (hm _).mp hy
  rcases le_total i b with hib|hbi
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hib
    left
    refine ⟨k,by ring,?_⟩
    intro j hj
    apply hu
    apply (hm _).mpr
    refine ⟨i+k-j,lt_of_le_of_lt (by exact_mod_cast Nat.sub_le (i+k) j) hb,?_⟩
    have h : d*j ≤ d*(i+k) := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_sub]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hbi
    right
    refine ⟨k,by ring,?_⟩
    intro j hj
    apply hu
    apply (hm _).mpr
    exact ⟨b+j,lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_left hj b) hi,by ring⟩

lemma nearest {h x d : ℕ} {S : Row} (hne : x ≠ h)
    (hmin : ∀ z ∈ S, z ≠ h → Nat.dist h x ≤ Nat.dist h z)
    (hp : path h d S x) : d = Nat.dist h x := by
  unfold Nat.dist at *
  rcases hp with ⟨k,hk,hp⟩|⟨k,hk,hp⟩
  · have hk1 : 1 ≤ k := by by_contra! h; interval_cases k; simp_all
    have hd : 0 < d := by by_contra! h; interval_cases d; simp_all
    have hdk : d ≤ d*k := by simpa using Nat.mul_le_mul_left d hk1
    have hz := hp 1 hk1
    rw [Nat.mul_one] at hz
    have := hmin _ hz (by omega)
    omega
  · have hk1 : 1 ≤ k := by by_contra! h; interval_cases k; simp_all
    have hd : 0 < d := by by_contra! h; interval_cases d; simp_all
    have hdk : d ≤ d*k := by simpa using Nat.mul_le_mul_left d hk1
    have hz := hp 1 hk1
    rw [Nat.mul_one] at hz
    have := hmin _ hz (by omega)
    omega

/-- Both sides of a grid anchored at h, extending l steps to the left
    and r steps to the right. -/
def grid (h d l r : ℕ) : Row :=
  ((range (l+1)).image fun i ↦ h-d*i) ∪ ((range (r+1)).image fun i ↦ h+d*i)

lemma in_left {h d l r i : ℕ} (hi : i ≤ l) : h-d*i ∈ grid h d l r :=
  mem_union.mpr (.inl (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr hi),rfl⟩))

lemma in_right {h d l r i : ℕ} (hi : i ≤ r) : h+d*i ∈ grid h d l r :=
  mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr hi),rfl⟩))

private lemma left_path {h d y : ℕ} {S : Row} (hm : h ∈ S) (hy : y ≤ h)
    (hp : path h d S y) : ∃ k, y+d*k=h ∧ ∀ j ≤ k, h-d*j ∈ S := by
  rcases hp with ha|⟨k,hk,_⟩
  · exact ha
  · refine ⟨0,by omega,?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    simpa

private lemma right_path {h d y : ℕ} {S : Row} (hm : h ∈ S) (hy : h ≤ y)
    (hp : path h d S y) : ∃ k, h+d*k=y ∧ ∀ j ≤ k, h+d*j ∈ S := by
  rcases hp with ⟨k,hk,_⟩|ha
  · refine ⟨0,by omega,?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    simpa
  · exact ha

lemma paths_grid {n h x d : ℕ} {S : Row} (hs : S ⊆ Icc 1 n) (hh : h ∈ S)
    (hx : x ∈ S) (hn : x ≠ h) (hd : 0 < d) (hp : ∀ y ∈ S, path h d S y) :
    ∃ l r, d*l < h ∧ h+d*r ≤ n ∧ 0 < l+r ∧ S = grid h d l r := by
  have hne : S.Nonempty := ⟨h,hh⟩
  have ha := min'_mem S hne
  have hb := max'_mem S hne
  obtain ⟨l,hl,hsl⟩ := left_path hh (min'_le _ _ hh) (hp _ ha)
  obtain ⟨r,hr,hsr⟩ := right_path hh (le_max' _ _ hh) (hp _ hb)
  have hlo := (mem_Icc.mp (hs ha)).1
  have hhi := (mem_Icc.mp (hs hb)).2
  refine ⟨l,r,by omega,by omega,?_,?_⟩
  · have h1 := min'_le _ _ hx
    have h2 := le_max' _ _ hx
    by_contra! hz
    rw [show l = 0 by omega,Nat.mul_zero] at hl
    rw [show r = 0 by omega,Nat.mul_zero] at hr
    omega
  · apply Subset.antisymm
    · intro y hy
      rcases hp _ hy with ⟨k,hk,_⟩|⟨k,hk,_⟩
      · have := min'_le _ _ hy
        have hkl := Nat.le_of_mul_le_mul_left (show d*k ≤ d*l by omega) hd
        rw [show y = h-d*k by omega]
        exact in_left hkl
      · have := le_max' _ _ hy
        have hkr := Nat.le_of_mul_le_mul_left (show d*k ≤ d*r by omega) hd
        rw [← hk]
        exact in_right hkr
    · intro y hy
      simp only [grid,mem_union,mem_image,mem_range,Nat.lt_succ_iff] at hy
      rcases hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · exact hsl i hi
      · exact hsr i hi

end Erdos272.Star
