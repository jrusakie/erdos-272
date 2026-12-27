import Solution.BillSpot
namespace Erdos272.Balance
open Finset Erdos272.Star
variable {a b i j l k u M : ℕ}

def cell (M i j : ℕ) := (M >>> (16*(21*i+j))) % 65536

def GoodCell (M a b i j : ℕ) : Prop :=
  cell M (i-1) j ≤ cell M i j ∧ cell M i (j-1) ≤ cell M i j ∧
  ∀ u < j, detail a b i j u ≤ cell M i j

instance (M a b i j : ℕ) : Decidable (GoodCell M a b i j) := by
  unfold GoodCell
  infer_instance

def Packed (M a b : ℕ) : Prop := ∀ i < 21, ∀ j < 21, GoodCell M a b i j

instance (M a b : ℕ) : Decidable (Packed M a b) := by
  unfold Packed
  infer_instance

lemma packed_mono (hp : Packed M a b) (hi : i < 21) (hj : j < 21) (hl : l ≤ i) (hk : k ≤ j) :
    cell M l k ≤ cell M i j := by
  apply le_trans (b:=cell M l j)
  · induction j,hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (hp l (by omega) _ hj).2.1
  clear hk
  induction i,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih => exact (ih (by omega)).trans (hp _ hi _ hj).1

lemma packed_control (hp : Packed M a b) (hi : i < 21) (hj : j < 21) :
    Control a b i j (cell M i j) := by
  intro l hl k hk w hw
  rw [← detail_correct a b l hw]
  exact ((hp l (by omega) k (by omega)).2.2 w hw).trans (packed_mono hp hi hj hl hk)

end Erdos272.Balance
