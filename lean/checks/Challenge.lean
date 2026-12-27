/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE-FC.
-/
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
What the unconditional results say, in one file that a person can read in a few minutes.

The four definitions are those of Formal Conjectures. `lake comparator` checks that the
package proves exactly these statements about exactly these definitions, with the three
usual axioms, and runs two kernels on the proofs. The proofs below are left open on
purpose. This file is not part of the package.
-/

variable {α : Type*} [AddCommMonoid α]

/-- `s = {a, a + d, ..., a + (l - 1)d}` and `s` has `l` elements. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

open Finset

namespace Erdos272

/-- Any two different members meet in a nonempty arithmetic progression. -/
def IsArithInterSet (N : ℕ) (A : Finset (Finset ℕ)) : Prop :=
  A ⊆ (Finset.Icc 1 N).powerset ∧
    (SetLike.coe A).Pairwise fun S T ↦ ∃ l > 0, (SetLike.coe (S ∩ T)).IsAPOfLength l

noncomputable def maxArithInterCard (N : ℕ) : ℕ :=
  sSup {#A | (A : _) (_ : IsArithInterSet N A)}

/-- `N (N - 1) / 2 + ⌈N / 4⌉` -/
def erdos_272.answer : ℕ → ℕ := fun N ↦ N.choose 2 + (N+3)/4

theorem lower_bound (n : ℕ) (hn : 1 ≤ n) : erdos_272.answer n ≤ maxArithInterCard n := by sorry

theorem Summary.small (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 12) :
    maxArithInterCard n = erdos_272.answer n := by sorry

theorem exact_8000 {n : ℕ} (hn : 8000 ≤ n) : maxArithInterCard n = erdos_272.answer n := by sorry

end Erdos272
