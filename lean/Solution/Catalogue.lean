import Solution.SpreadBits
namespace Erdos272.Check
open Finset
variable {n a b x y k d u v z A H : ℕ} {S T : Row} {F : Family}

def each (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => P (m+1) && each P m

lemma each_mem {P : ℕ → Bool} (he : each P n = true) (ha : 1 ≤ a) (hu : a ≤ n) :
    P a = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each,Bool.and_eq_true] at he
    rcases eq_or_lt_of_le hu with h|h
    · exact h.symm ▸ he.1
    · exact ih he.2 (by omega)

def pool (n : ℕ) := 2^(2^n-1)-1

def catalogue (n A H : ℕ) :=
  each (fun a ↦ each (fun d ↦ each (fun k ↦
    if n < a+d*(k-1) then true else
    let x := maskRun a d k
    A.testBit x && (if k=6 then subBits (eraseBit (fan x n (2^x) &&& pool n) x) H else true))
    n) n) n

lemma run_tests (hc : catalogue n A H = true)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hdn : d ≤ n) (hk : 1 ≤ k)
    (hu : a+d*(k-1) ≤ n) :
    A.testBit (word (runs a d k)) = true ∧
    (k=6 → let x := word (runs a d k)
           subBits (eraseBit (fan x n (2^x) &&& pool n) x) H = true) := by
  have hkn : k ≤ n := by
    have := Nat.mul_le_mul_right (k-1) hd
    omega
  unfold catalogue at hc
  have he₁ := each_mem hc ha (by omega)
  have he₂ := each_mem he₁ hd hdn
  have he := each_mem he₂ hk hkn
  rw [ite_eq_right (not_lt.mpr hu),Bool.and_eq_true] at he
  rw [mask_run ha]
  exact ⟨he.1,fun h6 ↦ by simpa [h6] using he.2⟩

lemma run_set (h : 2 ≤ #S) (hg : Good S) :
    ∃ a d, 0 < d ∧ S = runs a d #S := by
  obtain ⟨a,d,hd,ha⟩ := Diagram.extract_run hg h
  have hs : runs a d #S ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ha j (mem_range.mp hj)
  have hi : Function.Injective (fun i ↦ a+d*i) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  exact ⟨a,d,hd,(eq_of_subset_of_card_le hs (by rw [runs,card_image_of_injective _ hi,card_range])).symm⟩

lemma parameters (hb : S ⊆ Icc 1 n) (hg : Good S) :
    ∃ a d, 1 ≤ a ∧ 1 ≤ d ∧ d ≤ n ∧ 1 ≤ #S ∧ a+d*(#S-1) ≤ n ∧ S = runs a d #S := by
  have hp := card_pos.mpr (good_nonempty hg)
  by_cases h : 2 ≤ #S
  · obtain ⟨a,d,hd,he⟩ := run_set h hg
    have ht : ∀ i < #S, a+d*i ∈ Icc 1 n := by
      intro i hi
      apply hb
      exact he.symm ▸ mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    have h1 := (mem_Icc.mp (ht 0 hp)).1
    have h2 := (mem_Icc.mp (ht 1 h)).2
    rw [mul_zero] at h1
    rw [mul_one] at h2
    exact ⟨a,d,by omega,hd,by omega,hp,(mem_Icc.mp (ht (#S-1) (by omega))).2,he⟩
  · obtain ⟨a,hs⟩ := card_eq_one.mp (show #S=1 by omega)
    have hm := mem_Icc.mp (hb (show a ∈ S by rw [hs];simp))
    subst S
    refine ⟨a,1,hm.1,le_rfl,by omega,by simp,by simpa using hm.2,?_⟩
    simp [runs]

lemma valid_word (hc : catalogue n A H = true) (hb : S ⊆ Icc 1 n) (hg : Good S) :
    A.testBit (word S) = true := by
  obtain ⟨a,d,ha,hd,hdn,hk,hu,he⟩ := parameters hb hg
  exact (congrArg (fun S ↦ A.testBit (word S)) he).trans (run_tests hc ha hd hdn hk hu).1

lemma valid_big (hc : catalogue n A H = true) (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hs : S ∈ F)
    (ht : T ⊆ S) (hg : Good T) (hk : 6 ≤ #T) (hl : 7 ≤ #S) :
    H.testBit (word S) = true := by
  have hb := mem_powerset.mp (hf.1 hs)
  obtain ⟨a,d,ha,hd,hdn,_,hu,he⟩ := parameters (ht.trans hb) hg
  have h6 := Nat.mul_le_mul_left d (show 6-1 ≤ #T-1 by omega)
  have hv := (run_tests hc ha hd hdn (k:=6) (by decide) (by omega)).2 rfl
  let P := runs a d 6
  have hp : P ⊆ S := by
    apply Subset.trans _ ht
    have hm : P ⊆ runs a d #T := image_mono _ (range_mono hk)
    exact hm.trans (le_of_eq he.symm)
  have heq : word P &&& word S = word P := by
    rw [← word_inter (hp.trans hb) hb,inter_eq_left.mpr hp]
  have hne : word S ≠ word P := by
    intro h
    have hh := word_inj hb (hp.trans hb) h
    rw [hh] at hl
    have hu : #P ≤ 6 := card_image_le.trans (card_range _).le
    omega
  apply subBits_spec hv
  rw [erased_bit,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨⟨fan_bit _ (word_lt hb) ?_,?_⟩,hne⟩
  · change (2^word P : ℕ).testBit (word P &&& word S) = true
    rw [heq,Nat.testBit_two_pow_self]
  · rw [pool,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact word_proper hf hn hst hs

end Erdos272.Check
