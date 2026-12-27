import Solution.Phi
import Solution.SharedLine

namespace Erdos272.Scale
open Finset

def tri (k : ℕ) := (range k ×ˢ range k).filter (fun p ↦ p.1 + p.2 < k)
def box (a b t : ℕ) :=
  (range (a+1) ×ˢ range (b+1)).filter (fun p ↦ t+2 ≤ p.1 + p.2)

variable {a b k i j t : ℕ}

lemma mem_tri : (i,j) ∈ tri k ↔ i+j < k := by
  simp only [tri,mem_filter,mem_product,mem_range]
  omega

lemma mem_box : (i,j) ∈ box a b t ↔ i ≤ a ∧ j ≤ b ∧ t+2 ≤ i+j := by
  simp only [box,mem_filter,mem_product,mem_range]
  omega

lemma tri_count (k : ℕ) : 2*#(tri k)=k*(k+1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1+1,p.2)
    let g : ℕ → ℕ × ℕ := fun i ↦ (0,i)
    have h : tri (k+1) = (tri k).image f ∪ (range (k+1)).image g := by
      ext ⟨i,j⟩
      rw [mem_tri,mem_union]
      constructor
      · intro hh
        cases i with
        | zero => exact Or.inr (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
        | succ i => exact Or.inl (mem_image.mpr ⟨(i,j),mem_tri.mpr (by omega),rfl⟩)
      · rintro (hh|hh)
        · obtain ⟨⟨l,r⟩,hp,he⟩ := mem_image.mp hh
          simp only [f,Prod.mk.injEq] at he
          rw [mem_tri] at hp
          omega
        · obtain ⟨l,hp,he⟩ := mem_image.mp hh
          simp only [g,Prod.mk.injEq] at he
          rw [mem_range] at hp
          omega
    have hd : Disjoint ((tri k).image f) ((range (k+1)).image g) := by
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      obtain ⟨y,_,he⟩ := mem_image.mp hq
      simp [g,f] at he
    have hf : Function.Injective f := by
      rintro ⟨l,r⟩ ⟨i,j⟩ he
      simpa [f] using he
    have hg : Function.Injective g := fun _ _ he ↦ congrArg Prod.snd he
    rw [h,card_union_of_disjoint hd,card_image_of_injective _ hf,
      card_image_of_injective _ hg,card_range]
    linarith only [ih]

lemma tri_outside (a b t : ℕ) :
    #(box a b t) + #(tri (b-t-2)) + #(tri (a-t-2)) ≤ #(tri (a+b-t-1)) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (a-p.1,b-p.2)
  let g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (a+1+p.1,p.2)
  let u : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1,b+1+p.2)
  let B := (box a b t).image f
  let D := (tri (b-t-2)).image g
  let E := (tri (a-t-2)).image u
  have hb : ∀ i j, (i,j) ∈ B → i ≤ a ∧ j ≤ b ∧ i+j < a+b-t-1 := by
    intro i j hh
    obtain ⟨⟨l,r⟩,hp,he⟩ := mem_image.mp hh
    simp only [f,Prod.mk.injEq] at he
    rw [mem_box] at hp
    omega
  have hd : ∀ i j, (i,j) ∈ D → a < i ∧ j ≤ b ∧ i+j < a+b-t-1 := by
    intro i j hh
    obtain ⟨⟨l,r⟩,hp,he⟩ := mem_image.mp hh
    simp only [g,Prod.mk.injEq] at he
    rw [mem_tri] at hp
    omega
  have he : ∀ i j, (i,j) ∈ E → b < j ∧ i+j < a+b-t-1 := by
    intro i j hh
    obtain ⟨⟨l,r⟩,hp,he⟩ := mem_image.mp hh
    simp only [u,Prod.mk.injEq] at he
    rw [mem_tri] at hp
    omega
  have hsub : B ∪ D ∪ E ⊆ tri (a+b-t-1) := by
    rintro ⟨i,j⟩ hh
    rw [mem_tri]
    simp only [mem_union] at hh
    rcases hh with (hh|hh)|hh
    · exact (hb i j hh).2.2
    · exact (hd i j hh).2.2
    · exact (he i j hh).2
  have h1 : Disjoint B D := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h l
    exact (hd i j l).1.not_ge (hb i j h).1
  have h2 : Disjoint (B ∪ D) E := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h l
    apply (he i j l).1.not_ge
    rcases mem_union.mp h with h|h
    · exact (hb i j h).2.1
    · exact (hd i j h).2.1
  have hf : Set.InjOn f (↑(box a b t)) := by
    rintro ⟨i,j⟩ hi ⟨l,r⟩ hl hh
    simp only [mem_coe,mem_box] at hi hl
    simp only [f,Prod.mk.injEq] at hh ⊢
    omega
  have hg : Function.Injective g := by
    rintro ⟨l,r⟩ ⟨i,j⟩ hh
    simpa [g] using hh
  have hu : Function.Injective u := by
    rintro ⟨l,r⟩ ⟨i,j⟩ hh
    simpa [u] using hh
  have h := card_le_card hsub
  rw [card_union_of_disjoint h2,card_union_of_disjoint h1] at h
  unfold B D E at h
  rw [card_image_of_injOn hf,card_image_of_injective _ hg,card_image_of_injective _ hu] at h
  exact h

end Erdos272.Scale
