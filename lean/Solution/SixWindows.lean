import Solution.LeftSlots
import Solution.Catalogue

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
variable {S T P Q : Row} {a d k p x y : ℕ}

noncomputable def windows (S : Row) : Family :=
  (S.powersetCard 6).filter Good

lemma mem_windows : P ∈ windows S ↔ P ⊆ S ∧ #P = 6 ∧ Good P := by
  simp only [windows,mem_filter,mem_powersetCard,and_assoc]

lemma windows_mono (h : S ⊆ T) : windows S ⊆ windows T := by
  intro P hp
  obtain ⟨hp,hq⟩ := mem_windows.mp hp
  exact mem_windows.mpr ⟨hp.trans h,hq⟩

lemma run_card (a : ℕ) (hd : 0 < d) (k : ℕ) : #(runs a d k) = k := by
  have hi : Function.Injective (fun i ↦ a+d*i) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  rw [runs,card_image_of_injective _ hi,card_range]

lemma run_good (a : ℕ) (hd : 0 < d) (hk : 0 < k) : Good (runs a d k) := by
  refine ⟨k,by exact_mod_cast hk,a,d,?_,?_⟩
  · simp [run_card _ hd]
  · ext i
    simp only [mem_coe,runs,mem_image,mem_range,Set.mem_ofPred_eq,nsmul_eq_mul,
      ENat.natCast_lt_natCast,Nat.cast_id]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j,hj,by ring⟩
    · rintro ⟨j,hj,he⟩
      exact ⟨j,hj,by rw [mul_comm];omega⟩

lemma windows_of_seven (hd : 0 < d) (h : ∀ i < 7, a+d*i ∈ S) :
    2 ≤ #(windows S) := by
  have hw (b : ℕ) (hb : ∀ i < 6, b+d*i ∈ S) : runs b d 6 ∈ windows S := by
    refine mem_windows.mpr ⟨?_,run_card _ hd _,run_good _ hd (by decide)⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact hb i (mem_range.mp hi)
  have he : runs a d 6 ≠ runs (a+d) d 6 := by
    intro he
    have hm : a ∈ runs (a+d) d 6 := by
      rw [← he]
      exact mem_image.mpr ⟨0,mem_range.mpr (by decide),by simp⟩
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    omega
  exact one_lt_card.mpr ⟨_,hw a (fun i hi ↦ h i (by omega)),_,hw (a+d) (fun i hi ↦ by
    simpa [mul_add,mul_one,add_assoc,add_comm,add_left_comm] using h (i+1) (by omega)),he⟩

lemma good_short (hg : Good S) (hc : #(windows S) ≤ 1) : #S ≤ 6 := by
  by_contra! h
  obtain ⟨a,d,hd,hu⟩ := extract_run hg (by omega)
  exact (not_lt.mpr hc) (windows_of_seven (a:=a) hd (fun i hi ↦ hu i (by omega)))

end Erdos272.Diagram
