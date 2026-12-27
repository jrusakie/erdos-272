import Solution.Genuine
namespace Erdos272.Check
open Finset
variable {n a b x y k d u v z : ℕ} {S T : Row} {F : Family}

def bits : List ℕ → ℕ
  | [] => 0
  | t::ts => 2^t ||| bits ts

noncomputable def word (S : Row) := bits (S.toList.map (· - 1))

lemma bits_bit (L : List ℕ) (i : ℕ) : (bits L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons a L ih => rw [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
    List.mem_cons,eq_comm (a:=a)]

lemma word_bit (hs : S ⊆ Icc 1 n) (i : ℕ) : (word S).testBit i = true ↔ i+1 ∈ S := by
  rw [word,bits_bit,List.mem_map]
  simp only [mem_toList]
  constructor
  · rintro ⟨x,hx,he⟩
    have := (mem_Icc.mp (hs hx)).1
    rwa [show i+1=x by omega]
  · intro hx
    exact ⟨i+1,hx,by omega⟩

lemma word_inj (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n) (he : word S=word T) : S=T := by
  ext i
  cases i with
  | zero =>
    have h1 : 0 ∉ S := fun h ↦ (by have := (mem_Icc.mp (hs h)).1;omega)
    have h2 : 0 ∉ T := fun h ↦ (by have := (mem_Icc.mp (ht h)).1;omega)
    simp [h1,h2]
  | succ i => rw [← word_bit hs,← word_bit ht,he]

lemma word_inter (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n) :
    word (S ∩ T) = word S &&& word T := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [word_bit (inter_subset_left.trans hs),Nat.testBit_and,Bool.and_eq_true,word_bit hs,
    word_bit ht,mem_inter]

lemma word_lt (hs : S ⊆ Icc 1 n) : word S < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro he
  have hu := (word_bit hs i).mp he
  have := (mem_Icc.mp (hs hu)).2
  omega

lemma word_board (n : ℕ) : word (Icc 1 n) = 2^n-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [word_bit (Subset.rfl : Icc 1 n ⊆ Icc 1 n),Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq,mem_Icc]
  omega

lemma word_proper (hf : IsArithInterSet n F) (hn : 0 < n) (hst : erdos_272.answer n < #F)
    (hs : S ∈ F) : word S < 2^n-1 := by
  have hb := mem_powerset.mp (hf.1 hs)
  have hc := word_lt hb
  by_contra! h
  have he : S=Icc 1 n := word_inj hb Subset.rfl (by rw [word_board];omega)
  subst S
  apply hst.not_ge
  apply genuine_upper hn hf
  intro T ht
  by_cases hu : T=Icc 1 n
  · subst T
    refine ⟨n,by exact_mod_cast hn,1,1,?_,?_⟩
    · simp [Nat.card_Icc]
    · ext i
      simp only [mem_coe,mem_Icc,Set.mem_ofPred_eq,nsmul_eq_mul,mul_one,ENat.natCast_lt_natCast,Nat.cast_id]
      constructor
      · intro hi
        exact ⟨i-1,by omega,by omega⟩
      · rintro ⟨j,hj,he⟩
        omega
  have hg : Good (T ∩ Icc 1 n) := hf.2 ht hs hu
  rwa [inter_eq_left.mpr (mem_powerset.mp (hf.1 ht))] at hg

def runs (a d k : ℕ) : Row := (range k).image fun j ↦ a+d*j

def maskRun (a d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => maskRun a d k ||| 2^(a+d*k-1)

lemma mask_run (ha : 1 ≤ a) (d k : ℕ) : word (runs a d k) = maskRun a d k := by
  induction k with
  | zero => simp [runs,word,bits,maskRun]
  | succ k ih =>
    have hb (m : ℕ) : runs a d m ⊆ Icc 1 (a+d*m) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := Nat.mul_le_mul_left d (mem_range.mp hj).le
      exact mem_Icc.mpr (by omega)
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [maskRun,← ih,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      word_bit (hb (k+1)),word_bit (hb k),runs,range_add_one,image_insert,mem_insert]
    unfold runs
    rw [or_comm,show (i+1=a+d*k) ↔ a+d*k-1=i by omega]

end Erdos272.Check
