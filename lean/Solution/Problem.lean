/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE-FC.

The two definitions of the question are copied from Formal Conjectures,
5f2098d5aa4410777edbbc2d49b5b8671eec7835. This standalone file narrows
the import list, supplies the proposed answer and proves the finite supremum facts.
-/
import Solution.AP
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace Erdos272

def IsArithInterSet (N : ℕ) (A : Finset (Finset ℕ)) : Prop :=
  A ⊆ (Finset.Icc 1 N).powerset ∧
    (SetLike.coe A).Pairwise fun S T ↦ ∃ l > 0, (SetLike.coe (S ∩ T)).IsAPOfLength l

noncomputable def maxArithInterCard (N : ℕ) : ℕ :=
  sSup {#A | (A : _) (_ : IsArithInterSet N A)}

def erdos_272.answer : ℕ → ℕ := fun N ↦ N.choose 2 + (N+3)/4

abbrev Row := Finset ℕ
abbrev Family := Finset Row
abbrev Good (X : Row) : Prop := ∃ l > 0, (SetLike.coe X).IsAPOfLength l
def attainable (N : ℕ) : Set ℕ := {#A | (A : _) (_ : IsArithInterSet N A)}

theorem positive_rounding (N : ℕ) (hN : 1 ≤ N) :
    erdos_272.answer N = 1 + N.choose 2 + (N-1)/4 := by
  unfold erdos_272.answer
  omega

theorem bounded (N : ℕ) : BddAbove (attainable N) := by
  refine ⟨#(Icc 1 N).powerset, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact card_le_card hA.1

theorem attainable_zero (N : ℕ) : 0 ∈ attainable N := by
  refine ⟨∅, ?_, rfl⟩
  exact ⟨empty_subset _, by simp⟩

theorem attained (N : ℕ) : ∃ A, IsArithInterSet N A ∧ #A = maxArithInterCard N := by
  obtain ⟨a, ha, heq⟩ := Nat.sSup_mem ⟨0, attainable_zero N⟩ (bounded N)
  exact ⟨a,ha,heq⟩

theorem le_max {N : ℕ} {A : Family} (h : IsArithInterSet N A) :
    #A ≤ maxArithInterCard N :=
  le_csSup (bounded N) (show #A ∈ attainable N from ⟨A,h,rfl⟩)

theorem max_le_iff (N b : ℕ) :
    maxArithInterCard N ≤ b ↔ ∀ A, IsArithInterSet N A → #A ≤ b := by
  constructor
  · exact fun h _ ha ↦ (le_max ha).trans h
  · intro h
    obtain ⟨a,ha,eq⟩ := attained N
    exact eq ▸ h a ha

theorem maximum_iff (N b : ℕ) :
    maxArithInterCard N = b ↔
    (∃ A, IsArithInterSet N A ∧ #A = b) ∧ (∀ A, IsArithInterSet N A → #A ≤ b) := by
  constructor
  · rintro rfl
    exact ⟨attained N,(max_le_iff _ _).mp le_rfl⟩
  · rintro ⟨⟨a,ha,rfl⟩,h⟩
    exact le_antisymm ((max_le_iff _ _).mpr h) (le_max ha)

end Erdos272
