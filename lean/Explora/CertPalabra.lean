import Solution.Catalogue
import Solution.MeetRun
import Solution.Reflect
import Explora.CertCampos

/-! Rows of `[n]` as words of `n` bits. The element `i` of `[1,n]` is the bit `i-1`. -/
namespace Cert
open Finset Erdos272 Erdos272.Check

variable {n x y i : ℕ} {S : Row} {F : Family}

def fila (n x : ℕ) : Row := (Icc 1 n).filter fun i => x.testBit (i-1) = true

lemma mem_fila : i ∈ fila n x ↔ (1 ≤ i ∧ i ≤ n) ∧ x.testBit (i-1) = true := by
  rw [fila, mem_filter, mem_Icc]

lemma fila_sub : fila n x ⊆ Icc 1 n := filter_subset _ _

lemma fila_bit (hx : x < 2^n) (i : ℕ) : i+1 ∈ fila n x ↔ x.testBit i = true := by
  rw [mem_fila, Nat.add_sub_cancel]
  refine ⟨fun h => h.2, fun h => ⟨⟨by omega, ?_⟩, h⟩⟩
  by_contra! hc
  rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at h
  exact Bool.noConfusion h

lemma word_fila (hx : x < 2^n) : word (fila n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [word_bit fila_sub, fila_bit hx]

lemma fila_word (hs : S ⊆ Icc 1 n) : fila n (word S) = S :=
  word_inj fila_sub hs (word_fila (word_lt hs))

lemma fila_and : fila n (x &&& y) = fila n x ∩ fila n y := by
  ext i
  rw [mem_inter, mem_fila, mem_fila, mem_fila, Nat.testBit_and, Bool.and_eq_true]
  tauto

lemma pa_of_good (hs : S ⊆ Icc 1 n) (hg : Good S) : PA (word S) := by
  obtain ⟨a,d,ha,hd,_,hk,_,he⟩ := parameters hs hg
  refine ⟨a-1,d,#S,hd,hk,fun i => ?_⟩
  rw [word_bit hs]
  constructor
  · intro hi
    rw [he] at hi
    obtain ⟨j,hj,h⟩ := mem_image.mp hi
    exact ⟨j,mem_range.mp hj,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    rw [he]
    exact mem_image.mpr ⟨j,mem_range.mpr hj,by omega⟩

lemma good_of_pa (hx : x < 2^n) (h : PA x) : Good (fila n x) := by
  obtain ⟨a,d,m,hd,hm,h⟩ := h
  have he : fila n x = runs (a+1) d m := by
    ext i
    constructor
    · intro hi
      obtain ⟨hb,hi⟩ := mem_fila.mp hi
      obtain ⟨j,hj,he⟩ := (h _).mp hi
      exact mem_image.mpr ⟨j,mem_range.mpr hj,by omega⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [show a+1+d*j = (a+d*j)+1 by ring, fila_bit hx]
      exact (h _).mpr ⟨j,mem_range.mp hj,rfl⟩
  have hc : #(runs (a+1) d m) = m := by
    rw [runs, card_image_of_injective, card_range]
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  rw [he]
  refine ⟨m,by exact_mod_cast hm,a+1,d,by simp [hc],?_⟩
  ext i
  simp only [runs, coe_image, coe_range, Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, nsmul_eq_mul,
    ENat.natCast_lt_natCast, exists_prop, Nat.cast_id]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,hj,by ring⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,hj,by ring⟩

/-- The nonempty intersection of two progressions is a progression. -/
lemma pa_and (hx : x < 2^n) (hy : y < 2^n) (h1 : PA x) (h2 : PA y) (h0 : x &&& y ≠ 0) :
    PA (x &&& y) := by
  have hb : x &&& y < 2^n := Nat.and_lt_two_pow _ hy
  have hn : (fila n x ∩ fila n y).Nonempty := by
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h0
    exact ⟨i+1,by rw [← fila_and, fila_bit hb]; exact hi⟩
  have := meet_good (good_of_pa hx h1) (good_of_pa hy h2) hn
  rw [← fila_and] at this
  simpa only [word_fila hb] using pa_of_good fila_sub this

/-- Legal family of words of `n` bits. -/
def Legal (n : ℕ) (M : Finset ℕ) : Prop :=
  (∀ A ∈ M, A < 2^n) ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → PA (A &&& B)

noncomputable def palabras (F : Family) : Finset ℕ := F.image word

lemma legal_palabras (hf : IsArithInterSet n F) : Legal n (palabras F) := by
  have hb : ∀ {S}, S ∈ F → S ⊆ Icc 1 n := fun hs => mem_powerset.mp (hf.1 hs)
  constructor
  · intro A ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    exact word_lt (hb hs)
  · intro A ha B hb' hne
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hb'
    rw [← word_inter (hb hs) (hb ht)]
    exact pa_of_good (Subset.trans inter_subset_left (hb hs)) (hf.2 hs ht fun h => hne (h ▸ rfl))

lemma palabras_card (hf : IsArithInterSet n F) : #(palabras F) = #F := by
  apply card_image_iff.mpr
  intro S hs T ht he
  exact word_inj (mem_powerset.mp (hf.1 hs)) (mem_powerset.mp (hf.1 ht)) he

end Cert
