import Solution.Problem
import Mathlib.Tactic.IntervalCases

namespace Erdos272
open Finset

theorem good_single (a : ℕ) : Good {a} :=
  ⟨1,by decide,Set.IsAPOfLength.one.mpr ⟨a,by simp⟩⟩

theorem good_pair (a b : ℕ) : Good {a,b} := by
  rcases lt_trichotomy a b with h | h | h
  · exact ⟨2,by decide,by simpa using Nat.isAPOfLength_pair h⟩
  · subst b
    simpa using good_single a
  · rw [Finset.pair_comm]
    exact ⟨2,by decide,by simpa using Nat.isAPOfLength_pair h⟩

theorem good_small {X : Row} (hne : X.Nonempty) (hx : #X ≤ 2) : Good X := by
  have := card_pos.mpr hne
  rcases (show #X = 1 ∨ #X = 2 by omega) with h|h
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    exact good_single a
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp h
    exact good_pair a b

theorem good_three {a b c : ℕ} (hab : a < b) (h : a+c = 2*b) :
    Good {a,b,c} := by
  have hbc : b < c := by omega
  have hac : a < c := by omega
  refine ⟨3,by decide,a,b-a,?_,?_⟩
  · simp [hab.ne,hbc.ne,hac.ne]
  · ext x
    simp only [SetLike.mem_coe, mem_insert, mem_singleton, Set.mem_ofPred_eq, nsmul_eq_mul]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨2,by decide,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      have hi' : i < 3 := ENat.natCast_lt_natCast.mp hi
      interval_cases i <;> omega

theorem good_four {a b c d : ℕ} (hab : a < b) (h : a+c = 2*b) (j : b+d=2*c) :
    Good {a,b,c,d} := by
  have hbc : b < c := by omega
  have hac : a < c := by omega
  have had : a < d := by omega
  have hbd : b < d := by omega
  have hcd : c < d := by omega
  refine ⟨4,by decide,a,b-a,?_,?_⟩
  · simp [hab.ne,hbc.ne,hac.ne,had.ne,hbd.ne,hcd.ne]
  · ext x
    simp only [SetLike.mem_coe, mem_insert, mem_singleton, Set.mem_ofPred_eq, nsmul_eq_mul]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨2,by decide,by omega⟩
      · exact ⟨3,by decide,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      have hi' : i < 4 := ENat.natCast_lt_natCast.mp hi
      interval_cases i <;> omega
end Erdos272
