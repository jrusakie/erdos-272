import Explora.RaizPaga
import Explora.RaizReglas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic

/- An interval `[-A,B]` through the root with one or two loose sites. Only computations
   with natural numbers here: `Z` is the loose site and `D` the pitch that could pass through the other one
   (`0` if there is none). Up to `Z = 30` the kernel checks all cases; beyond that there are more than
   enough integers coprime to `Z`. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {A B D Z i j k m : ℕ} {tab : List Prize} {r : Rule} {rs : List Rule}

/-- `f 1 + … + f m`. -/
noncomputable def row (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.rec 0 (fun j r ↦ Nat.add (f (Nat.succ j)) r) m

/-- The site `±j` cannot be linked to `Z`. -/
noncomputable def free (B D Z j : ℕ) : Bool :=
  cnd (Nat.ble Z (Nat.add B (Nat.gcd Z j))) false (cnd (Nat.beq (Nat.mod j D) 0) false true)

noncomputable def pay (tab : List Prize) (B D Z : ℕ) (s : Bool) (j : ℕ) : ℕ :=
  cnd (free B D Z j) (Nat.succ (bonus tab (true,Z) (s,j))) 0

/-- What `Z` pays against `[-A,B]`. -/
noncomputable def total (tab : List Prize) (A B D Z : ℕ) : ℕ :=
  Nat.add (row (pay tab B D Z true) B) (row (pay tab B D Z false) A)

noncomputable def holes (A B D Z : ℕ) : ℕ :=
  Nat.add (row (fun j ↦ cnd (free B D Z j) 1 0) B) (row (fun j ↦ cnd (free B D Z j) 1 0) A)

noncomputable def upto (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun j r ↦ cnd (f j) r false) n

noncomputable def fine1 (rs : List Rule) (Z B : ℕ) : Bool :=
  cnd (Nat.ble 6 (holes (Nat.sub 7 B) B 0 Z)) true
    (every (fun r ↦ Nat.ble r.c (total r.tab (Nat.sub 7 B) B 0 Z)) rs)

noncomputable def fine2 (rs : List Rule) (Z B D : ℕ) : Bool :=
  cnd (Nat.ble 6 (holes (Nat.sub 7 B) B D Z)) true
    (every (fun r ↦ Nat.ble r.t (Nat.add (total r.tab (Nat.sub 7 B) B D Z)
      (total r.tab (Nat.sub 7 B) B 0 (Nat.sub Z D)))) rs)

/-- The whole finite table: `Z ≤ 30`. -/
noncomputable def table (rs : List Rule) : Bool :=
  upto 31 fun Z ↦ upto (Nat.pred Z) fun B ↦ cnd (fine1 rs Z B)
    (upto Z fun D ↦ cnd (Nat.beq (Nat.mod Z D) 0) (cnd (Nat.ble Z (Nat.add B (Nat.mul 2 D)))
      (cnd (Nat.ble (Nat.add (Nat.add B 2) D) Z) (fine2 rs Z B D) true) true) true) false

noncomputable def primes6 : Bool := upto 225 fun u ↦ Nat.ble 6
  (row (fun j ↦ cnd (Nat.beq (Nat.gcd (Nat.add 31 u) j) 1) 1 0) (Nat.div (Nat.add 31 u) 2))

/-! ### Meaning -/

lemma row_eq (f : ℕ → ℕ) (m : ℕ) : row f m = ∑ j ∈ Icc 1 m, f j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change f (m+1)+row f m = _
    rw [sum_Icc_succ_top (by omega),ih,add_comm]

lemma upto_iff {n : ℕ} {f : ℕ → Bool} : upto n f = true ↔ ∀ j < n, f j = true := by
  induction n with
  | zero => exact ⟨fun _ j h ↦ absurd h (Nat.not_lt_zero j),fun _ ↦ rfl⟩
  | succ n ih =>
    change cnd (f n) (upto n f) false = true ↔ _
    rw [cnd_and,ih,Nat.forall_lt_succ_right,and_comm]

lemma free_iff : free B D Z j = true ↔ B+Nat.gcd Z j < Z ∧ ¬ D ∣ j := by
  unfold free
  rw [cnd_ite,cnd_ite]
  change (if Nat.ble Z (B+Nat.gcd Z j) = true then false
    else if Nat.beq (j%D) 0 = true then false else true) = true ↔ _
  rw [← Nat.not_le,Nat.dvd_iff_mod_eq_zero]
  split_ifs with h1 h2 <;> rw [ble_iff] at h1
  · simp [h1]
  · rw [beq_iff] at h2
    simp [h2]
  · rw [beq_iff] at h2
    simp [h1,h2]

lemma total_mono (tab : List Prize) {A' : ℕ} (h : A' ≤ A) :
    total tab A' B D Z ≤ total tab A B D Z := by
  change row _ B+row _ A' ≤ row _ B+row _ A
  rw [row_eq,row_eq,row_eq]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (Icc_subset_Icc_right h)) _

lemma holes_le_total (tab : List Prize) : holes A B D Z ≤ total tab A B D Z := by
  change row _ B+row _ A ≤ row _ B+row _ A
  rw [row_eq,row_eq,row_eq,row_eq]
  refine Nat.add_le_add (sum_le_sum fun j _ ↦ ?_) (sum_le_sum fun j _ ↦ ?_) <;>
  · unfold pay
    rw [cnd_ite,cnd_ite]
    split_ifs
    · omega
    · exact le_rfl

/-- Six integers coprime to `Z` in the first half. -/
lemma six_coprimes (hc : primes6 = true) (hZ : 31 ≤ Z) :
    ∃ S : Finset ℕ, 6 ≤ #S ∧ ∀ j ∈ S, 1 ≤ j ∧ 2*j ≤ Z ∧ Nat.gcd Z j = 1 := by
  rcases Nat.lt_or_ge Z 256 with h|h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hZ
    have h1 := ble_iff.mp (upto_iff.mp hc u (by omega))
    rw [row_eq] at h1
    refine ⟨(Icc 1 ((31+u)/2)).filter fun j ↦ Nat.gcd (31+u) j = 1,?_,fun j hj ↦ ?_⟩
    · rw [card_filter]
      refine h1.trans (sum_le_sum fun j _ ↦ ?_)
      rw [cnd_ite]
      change (if Nat.beq (Nat.gcd (31+u) j) 1 = true then 1 else 0) ≤ _
      split_ifs with h2 h3 h3
      · exact le_rfl
      · exact absurd (beq_iff.mp h2) h3
      · exact Nat.zero_le _
      · exact le_rfl
    · obtain ⟨h2,h3⟩ := mem_filter.mp hj
      have := mem_Icc.mp h2
      exact ⟨this.1,by omega,h3⟩
  -- from 256 on, powers of two
  have make : ∀ f : ℕ → ℕ, (∀ x < 6, ∀ y < 6, f x = f y → 2^x = 2^y) →
      (∀ k < 6, 1 ≤ f k ∧ 2*f k ≤ Z ∧ Nat.gcd Z (f k) = 1) →
      ∃ S : Finset ℕ, 6 ≤ #S ∧ ∀ j ∈ S, 1 ≤ j ∧ 2*j ≤ Z ∧ Nat.gcd Z j = 1 := by
    intro f hf h1
    have h2 : Set.InjOn f (range 6 : Finset ℕ) := fun x hx y hy he ↦
      Nat.pow_right_injective (le_refl 2) (hf x (mem_range.mp hx) y (mem_range.mp hy) he)
    refine ⟨(range 6).image f,by rw [card_image_of_injOn h2,card_range],fun j hj ↦ ?_⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact h1 k (mem_range.mp hk)
  have pow6 : ∀ k < 6, 1 ≤ 2^k ∧ 2^k ≤ 32 := fun k hk ↦
    ⟨Nat.one_le_two_pow,(Nat.pow_le_pow_right (by decide) (by omega : k ≤ 5)).trans (by decide)⟩
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n:=Z) (by omega)
  have hm2 : Nat.Coprime m 2 := hm.coprime_two_right
  have hpow : ∀ k, Nat.Coprime m (2^(k+1)) := fun k ↦ hm2.pow_right _
  have h2pow : ∀ k, 2^(k+1) = 2*2^k := fun k ↦ by rw [pow_succ,Nat.mul_comm]
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · refine make (fun k ↦ 2^k) (fun _ _ _ _ he ↦ he) fun k hk ↦ ?_
    obtain ⟨h1,h2⟩ := pow6 k hk
    exact ⟨h1,by omega,by simpa using hm2.pow_right k⟩
  have hodd : ∀ j, Odd j → Nat.Coprime m j → Nat.gcd (2^a*m) j = 1 := fun j hj h1 ↦
    Nat.Coprime.mul_left (hj.coprime_two_left.pow_left a) h1
  obtain ⟨b,rfl⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · have hm256 : 128 ≤ m := by omega
    refine make (fun k ↦ m-2*2^k) (fun x hx y hy hxy ↦ ?_) fun k hk ↦ ?_
    · have h1 := pow6 x hx
      have h2 := pow6 y hy
      change m-2*2^x = m-2*2^y at hxy
      omega
    · obtain ⟨h1,h2⟩ := pow6 k hk
      refine ⟨by omega,by omega,hodd _ ?_ ?_⟩
      · exact Nat.Odd.sub_even (by omega) hm (even_two_mul _)
      · rw [Nat.coprime_self_sub_right (by omega),← h2pow]
        exact hpow k
  · have h4 : 4*m ≤ 2^(b+1)*m := Nat.mul_le_mul_right m
      ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    refine make (fun k ↦ m+2*2^k) (fun x _ y _ hxy ↦ ?_) fun k hk ↦ ?_
    · change m+2*2^x = m+2*2^y at hxy
      omega
    · obtain ⟨h1,h2⟩ := pow6 k hk
      refine ⟨by omega,by omega,hodd _ (hm.add_even (even_two_mul _)) ?_⟩
      rw [Nat.coprime_self_add_right,← h2pow]
      exact hpow k

lemma count_free (S : Finset ℕ) (m : ℕ) (hS : S ⊆ Icc 1 m) (hf : ∀ j ∈ S, free B D Z j = true) :
    #S ≤ ∑ j ∈ Icc 1 m, cnd (free B D Z j) 1 0 := by
  rw [card_eq_sum_ones]
  refine (sum_le_sum fun j hj ↦ ?_).trans (sum_le_sum_of_subset hS)
  rw [hf j hj]
  exact le_rfl

/-- From `Z = 31` on there are always six unlinked sites. -/
lemma holes_high (hc : primes6 = true) (hZ : 31 ≤ Z) (hB : B+2 ≤ Z) (hA : 7 ≤ A+B)
    (hD : D = 0 ∨ (D ∣ Z ∧ Z ≤ B+2*D ∧ B+2+D ≤ Z)) : 6 ≤ holes A B D Z := by
  change 6 ≤ row _ B+row _ A
  rw [row_eq,row_eq]
  rcases Nat.lt_or_ge (2*B) Z with h|h
  · have hfree : ∀ m, ∀ j ∈ Icc 1 (min m 10), free B D Z j = true := by
      intro m j hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      have hg : Nat.gcd Z j ≤ j := Nat.gcd_le_right _ h1
      refine free_iff.mpr ⟨by omega,fun h3 ↦ ?_⟩
      have h4 := Nat.le_of_dvd h1 h3
      rcases hD with rfl|⟨⟨J,rfl⟩,h5,h6⟩
      · have := Nat.eq_zero_of_zero_dvd h3
        omega
      · have h7 : J < 4 := by
          by_contra h8
          have := Nat.mul_le_mul_left D (Nat.le_of_not_lt h8)
          omega
        have := Nat.mul_le_mul_left D (by omega : J ≤ 3)
        omega
    have h1 := count_free (B:=B) (D:=D) (Z:=Z) (Icc 1 (min B 10)) B
      (Icc_subset_Icc_right (Nat.min_le_left _ _)) (hfree B)
    have h2 := count_free (B:=B) (D:=D) (Z:=Z) (Icc 1 (min A 10)) A
      (Icc_subset_Icc_right (Nat.min_le_left _ _)) (hfree A)
    rw [Nat.card_Icc] at h1 h2
    omega
  · obtain ⟨S,hS,h1⟩ := six_coprimes hc hZ
    refine (hS.trans (count_free S B (fun j hj ↦ ?_) fun j hj ↦ ?_)).trans (Nat.le_add_right _ _)
    · obtain ⟨h2,h3,_⟩ := h1 j hj
      exact mem_Icc.mpr ⟨h2,by omega⟩
    · obtain ⟨h2,h3,h4⟩ := h1 j hj
      refine free_iff.mpr ⟨by omega,fun h5 ↦ ?_⟩
      rcases hD with rfl|⟨h6,h7,h8⟩
      · have := Nat.eq_zero_of_zero_dvd h5
        omega
      · have h9 := Nat.dvd_gcd h6 h5
        rw [h4] at h9
        have := Nat.dvd_one.mp h9
        omega

/-- One loose site pays `c` against an interval of at least eight sites. -/
theorem single_num (ht : table rs = true) (hc : primes6 = true) (hm : r ∈ rs) (h6 : r.c ≤ 6)
    (hA : 7 ≤ A+B) (hB : B+2 ≤ Z) : r.c ≤ total r.tab A B 0 Z := by
  rcases Nat.lt_or_ge Z 31 with h|h
  · have h1 := (cnd_and.mp (upto_iff.mp (upto_iff.mp ht Z h) B
      (by rw [Nat.pred_eq_sub_one]; omega))).1
    refine le_trans ?_ (total_mono r.tab (A':=7-B) (by omega))
    rcases cnd_or.mp h1 with h2|h2
    · exact h6.trans ((ble_iff.mp h2).trans (holes_le_total _))
    · exact ble_iff.mp (every_iff.mp h2 r hm)
  · exact h6.trans ((holes_high hc h hB hA (Or.inl rfl)).trans (holes_le_total _))

/-- Two loose sites `Z-D` and `Z`, with links that may pass through the first, pay `t`. -/
theorem double_num (ht : table rs = true) (hc : primes6 = true) (hm : r ∈ rs) (h6 : r.c ≤ 6)
    (h12 : r.t ≤ 6+r.c) (hA : 7 ≤ A+B) (hD : D ∣ Z) (h1 : Z ≤ B+2*D) (h2 : B+2+D ≤ Z) :
    r.t ≤ total r.tab A B D Z+total r.tab A B 0 (Z-D) := by
  have h3 := single_num (A:=A) (B:=B) (Z:=Z-D) ht hc hm h6 hA (by omega)
  have big : ∀ {A'}, A' ≤ A → 6 ≤ holes A' B D Z →
      r.t ≤ total r.tab A B D Z+total r.tab A B 0 (Z-D) := by
    intro A' h4 h5
    have := h5.trans ((holes_le_total r.tab).trans (total_mono r.tab h4))
    omega
  rcases Nat.lt_or_ge Z 31 with h|h
  · have h4 := (cnd_and.mp (upto_iff.mp (upto_iff.mp ht Z h) B
      (by rw [Nat.pred_eq_sub_one]; omega))).2
    have h5 := cnd_imp.mp (upto_iff.mp h4 D (by omega)) (beq_iff.mpr (Nat.mod_eq_zero_of_dvd hD))
    have h6 := cnd_imp.mp (cnd_imp.mp h5 (ble_iff.mpr h1)) (ble_iff.mpr h2)
    have h7 : 7-B ≤ A := by omega
    rcases cnd_or.mp h6 with h8|h8
    · exact big h7 (ble_iff.mp h8)
    · exact (ble_iff.mp (every_iff.mp h8 r hm)).trans
        (Nat.add_le_add (total_mono r.tab h7) (total_mono r.tab h7))
  · exact big le_rfl (holes_high hc h (by omega) hA (Or.inr ⟨hD,h1,h2⟩))

end Erdos272.Plano.Raiz
