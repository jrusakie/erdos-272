import Solution.Coding
namespace Erdos272.Check
open Finset
variable {n a b x y k d u v z : ℕ} {S T : Row} {F : Family}

/-- Given a bit vector A indexed by row masks, form the vector indexed by
    y whose value is A[x ∩ y], on n bits. Only the forward implication is
    needed for upper bounds. -/
def fan (x : ℕ) : ℕ → ℕ → ℕ
  | 0, A => A &&& 1
  | k+1, A =>
    let bot := fan x k A
    let top := if x.testBit k then fan x k (A >>> (2^k)) else bot
    bot ||| (top <<< (2^k))

lemma bit_add (hz : z < 2^k) (j : ℕ) :
    (2^k+z).testBit j = (z.testBit j || decide (k=j)) := by
  have he := Nat.testBit_two_pow_mul_add 1 hz j
  rw [mul_one] at he
  rw [he]
  by_cases hj : j < k
  · simp [hj,ne_of_gt hj]
  · have hh := Nat.testBit_lt_two_pow (i:=j) (hz.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_of_not_gt hj)))
    rw [ite_eq_right hj,hh,Bool.false_or,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow]
    simp only [decide_eq_decide]
    omega

lemma mask_add (hz : z < 2^k) (x : ℕ) :
    x &&& (2^k+z) = if x.testBit k then 2^k+(x &&& z) else x &&& z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,bit_add hz]
  split
  · rename_i h
    rw [bit_add (Nat.and_lt_two_pow _ hz),Nat.testBit_and]
    by_cases hi : k=i
    · subst i; simp [h]
    · simp [hi]
  · rename_i h
    rw [Nat.testBit_and]
    by_cases hi : k=i
    · subst i;simp [h]
    · simp [hi]

lemma fan_bit (x : ℕ) (hy : y < 2^n) (hA : a.testBit (x &&& y) = true) :
    (fan x n a).testBit y = true := by
  induction n generalizing y a with
  | zero =>
    have hy' : y=0 := by simpa using hy
    subst y
    simpa [fan] using hA
  | succ k ih =>
    rw [fan,Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_ge y (2^k) with hl|hl
    · exact Or.inl (ih hl hA)
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨hl,?_⟩
    rw [pow_succ] at hy
    have hz : y-2^k < 2^k := by omega
    have he := mask_add hz x
    rw [Nat.add_sub_of_le hl] at he
    rw [he] at hA
    split
    · rename_i h
      rw [ite_eq_left h] at hA
      exact ih hz (by rw [Nat.testBit_shiftRight];exact hA)
    · rename_i h
      rw [ite_eq_right h] at hA
      exact ih hz hA

def eraseBit (X v : ℕ) := X ^^^ (X &&& 2^v)
def subBits (X Y : ℕ) := X &&& Y == X

lemma erased_bit : (eraseBit a v).testBit y = true ↔ a.testBit y = true ∧ y≠v := by
  simp only [eraseBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
  by_cases h : v=y
  · subst y;simp
  · simp [h,Ne.symm h]

lemma subBits_spec (h : subBits a b = true) (hv : a.testBit v = true) :
    b.testBit v = true := by
  have he : a &&& b = a := eq_of_beq h
  have ht := congrArg (fun z : ℕ ↦ z.testBit v) he
  simp only [Nat.testBit_and,hv,Bool.true_and] at ht
  exact ht

end Erdos272.Check
