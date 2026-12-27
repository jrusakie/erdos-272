import Solution.Branch

namespace Erdos272.Check
open Finset
variable {m n i x y v : ℕ} {S T : Row}

def atLeast : ℕ → ℕ → ℕ
  | 0, m => if m=0 then 1 else 0
  | n+1, m => atLeast n m ||| (atLeast n (m-1) <<< (2^n))

lemma no_bit (h : 2^n ≤ i) (m : ℕ) : (atLeast n m).testBit i = false := by
  induction n generalizing m i with
  | zero =>
    rw [atLeast]
    have hi : 0 < i := by omega
    split
    · rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow];simp [ne_of_lt hi]
    · simp
  | succ n ih =>
    rw [pow_succ] at h
    rw [atLeast,Nat.testBit_or,Nat.testBit_shiftLeft,ih (by omega),ih (by omega)]
    simp

lemma include_high (hs : S ⊆ Icc 1 (n+1)) (h : n+1 ∈ S) :
    word S = 2^n + word (S.erase (n+1)) := by
  have he : S.erase (n+1) ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have := mem_Icc.mp (hs hx)
    exact mem_Icc.mpr (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [word_bit hs,bit_add (word_lt he),Bool.or_eq_true,word_bit he,
    decide_eq_true_eq,mem_erase]
  by_cases hh : n=i
  · subst i; simp [h]
  · simp [hh,Ne.symm hh]

lemma mask_test (hs : S ⊆ Icc 1 n) (m : ℕ) : (atLeast n m).testBit (word S) = true ↔ m ≤ #S := by
  induction n generalizing m S with
  | zero =>
    have he : S = ∅ := by simpa using hs
    subst S
    by_cases h : m=0 <;> simp [atLeast,h,word,bits]
  | succ n ih =>
    rw [atLeast,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hx : n+1 ∈ S
    · have he : S.erase (n+1) ⊆ Icc 1 n := by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        have := mem_Icc.mp (hs hx)
        exact mem_Icc.mpr (by omega)
      rw [include_high hs hx,no_bit (by omega : 2^n ≤ 2^n + word (S.erase (n+1))),
        Nat.add_sub_cancel_left,ih he]
      have := card_erase_add_one hx
      simp only [Bool.false_eq_true,false_or]
      omega
    · have he : S ⊆ Icc 1 n := by
        intro x h
        have := mem_Icc.mp (hs h)
        have hne : x ≠ n+1 := fun e ↦ hx (e ▸ h)
        exact mem_Icc.mpr (by omega)
      rw [ih he]
      simp [(word_lt he).not_ge]

def smallPool (n : ℕ) := pool n &&& atLeast n 2
def removeSet (X Y : ℕ) := X ^^^ (X &&& Y)
def boundedPool (n : ℕ) := removeSet (smallPool n) (atLeast n 9)

lemma remove_spec (hx : x.testBit i = true) (hy : y.testBit i ≠ true) :
    (removeSet x y).testBit i = true := by
  simp [removeSet,Nat.testBit_xor,Nat.testBit_and,hx,Bool.eq_false_iff.mpr hy]

end Erdos272.Check
