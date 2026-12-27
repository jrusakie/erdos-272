import Solution.Shift
import Solution.Scalar

namespace Erdos272.Scale
open Finset Stock Erdos272.Star
open scoped Classical
variable {F : Family} {n a b c d h t w x k e : ℕ}

lemma spread_span (hf : IsArithInterSet n F) (hd : 0 < d) (hc : c ∈ Icc 1 n)
    (hp : Centered (lines F d) c) (hl : ∀ S ∈ lines F d, t+3 ≤ #S) :
    4*d^2*#(lines F d) ≤ phi n (d*t) + 6*d*n := by
  have hh := mem_Icc.mp hc
  have hs := spread_count hf hd hp hl (a:=c-1) (b:=n-c) (by intros;omega)
  have he : c-1+(n-c) ≤ n := by omega
  exact hs.trans (Nat.add_le_add (phi_mono_b he _) (Nat.mul_le_mul_left _ he))

theorem all_pitch (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (hl : ∀ S ∈ Omits F h, t+3 ≤ #S)
    (hd : 0 < d) (hdn : d ≤ n) (hx : x=shortSide n h) :
    4*d^2*#(lines F d) ≤ 4*x*(n-x) + phi (n-2*x) (d*t) + 23*d*n := by
  rcases (lines F d).eq_empty_or_nonempty with he|hu
  · simp [he]
  obtain ⟨c,hc,hp⟩ := pivot hf hm hd hu
  have h1 := mem_Icc.mp hc
  have h2 := mem_Icc.mp hh
  unfold shortSide at hx
  by_cases hr : c % d = h % d
  · rcases le_total h c with hch|hch
    · obtain ⟨w,hw⟩ := displacement hr hch
      exact extend_shift hd hdn (by omega) hx (by omega) (pivot_right hf hd hp hl hw)
    · obtain ⟨w,hw⟩ := displacement hr.symm hch
      rw [min_comm] at hx
      exact extend_shift hd hdn (by omega) hx (by omega) (pivot_left hf hd hp hl hw)
  have h3 : ∀ S ∈ lines F d, t+3 ≤ #S := by
    intro S hs
    refine hl S (mem_filter.mpr ⟨(mem_filter.mp hs).1,fun hz ↦ ?_⟩)
    exact hr (same_line (mem_filter.mp hs).2 (hp S hs) hz)
  have hu' := spread_span hf hd hc hp h3
  have hs := phi_spread x (n-x) (d*t)
  rw [show x+(n-x)=n by omega,show Nat.dist x (n-x)=n-2*x by unfold Nat.dist; omega] at hs
  linarith only [hu',hs,Nat.zero_le (d*n)]

lemma limited_omitters (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (hl : ∀ S ∈ Omits F h, t+3 ≤ #S)
    (hd : 0 < d) (hx : x=shortSide n h) (ho : ¬ Off F h d) :
    4*d^2*#(lines (Omits F h) d) ≤ phi (n-x) (d*t) + 6*d*n := by
  rcases (lines (Omits F h) d).eq_empty_or_nonempty with he|hu
  · simp [he]
  have hf' := legal_sub hf (omit_sub F h)
  obtain ⟨c,hc,hp⟩ := pivot hf' (meets_sub hm (omit_sub F h)) hd hu
  obtain ⟨S,hs⟩ := hu
  have hr : c % d = h % d := by
    by_contra ht
    obtain ⟨hS,hline⟩ := mem_filter.mp hs
    exact ho ⟨S,mem_filter.mpr ⟨omit_sub _ _ hS,hline⟩,c,hp S hs,ht⟩
  have h1 := mem_Icc.mp hc
  have h2 := mem_Icc.mp hh
  have h3 : ∀ S ∈ lines (Omits F h) d, t+3 ≤ #S := fun _ hS ↦ hl _ (mem_filter.mp hS).1
  unfold shortSide at hx
  suffices ∃ a b, a+b ≤ n-x ∧
      ∀ S ∈ lines (Omits F h) d, ∀ i j, S = grid c d i j → d*i < c → c+d*j ≤ n →
       d*i ≤ a ∧ d*j ≤ b by
    obtain ⟨a,b,hab,hbound⟩ := this
    exact (spread_count hf' hd hp h3 hbound).trans
      (Nat.add_le_add (phi_mono_b hab _) (Nat.mul_le_mul_left _ (by omega)))
  rcases le_total h c with hlc|hlc
  · obtain ⟨w,hw⟩ := displacement hr hlc
    refine ⟨c-h,n-c,by omega,?_⟩
    intro T ht i j hg hi hj
    have hut := (mem_filter.mp (mem_filter.mp ht).1).2
    have hlw : i < w := by
      by_contra! hle
      apply hut
      rw [hg,show h=c-d*w by omega]
      exact in_left hle
    have := Nat.mul_le_mul_left d hlw.le
    omega
  · obtain ⟨w,hw⟩ := displacement hr.symm hlc
    refine ⟨c-1,h-c,by omega,?_⟩
    intro T ht i j hg hi hj
    have hut := (mem_filter.mp (mem_filter.mp ht).1).2
    have hlw : j < w := by
      by_contra! hle
      apply hut
      rw [hg,hw]
      exact in_right hle
    have := Nat.mul_le_mul_left d hlw.le
    omega

def Branch (F : Family) (h e : ℕ) :=
  Mode e ∧ (e ≠ 0 → Off F h e) ∧
    ∀ d, (d=2 ∨ d=3) → (e=0 ∨ d<e) → ¬ Off F h d

lemma branch_exists (F : Family) (h : ℕ) : ∃ e, Branch F h e := by
  by_cases h2 : Off F h 2
  · exact ⟨2,Or.inr (Or.inl rfl),fun _ ↦ h2,by intros;omega⟩
  by_cases h3 : Off F h 3
  · refine ⟨3,Or.inr (Or.inr rfl),fun _ ↦ h3,?_⟩
    intro d hd he
    rwa [show d=2 by omega]
  · refine ⟨0,Or.inl rfl,by intro;contradiction,?_⟩
    rintro d (rfl|rfl) _
    · exact h2
    · exact h3

theorem omit_pitch (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (hl : ∀ S ∈ Omits F h, t+3 ≤ #S)
    (hd : 0 < d) (hx : x=shortSide n h) (he : Branch F h e) :
    4*d^2*#(lines (Omits F h) d) ≤ phi (span e n x d) (d*t) + 6*d*n := by
  unfold span
  split
  · rename_i htest
    exact limited_omitters hf hm hh hl hd hx (he.2.2 _ htest.1 htest.2)
  · rcases (lines (Omits F h) d).eq_empty_or_nonempty with hem|hu
    · simp [hem]
    have hf' := legal_sub hf (omit_sub F h)
    obtain ⟨c,hc,hp⟩ := pivot hf' (meets_sub hm (omit_sub F h)) hd hu
    exact spread_span hf' hd hc hp (fun _ hS ↦ hl _ (mem_filter.mp hS).1)

end Erdos272.Scale
