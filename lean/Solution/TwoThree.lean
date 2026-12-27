import Solution.RightTest

namespace Erdos272.Density
open Finset Erdos272.Star
open scoped Classical

variable {a b d i j : ℕ}

def productCount (a b d : ℕ) := (a/d)*(b/d)
def multiples (a b d : ℕ) := (segment a ×ˢ segment b).filter fun p ↦ d ∣ p.1 ∧ d ∣ p.2
def rejected (a b : ℕ) := multiples a b 2 ∪ multiples a b 3
def allowed23 (a b : ℕ) := (segment a ×ˢ segment b) \ rejected a b

lemma multiple_mem : (i,j) ∈ multiples a b d ↔
    i ∈ segment a ∧ j ∈ segment b ∧ d ∣ i ∧ d ∣ j := by
  simp only [multiples,mem_filter,mem_product,and_assoc]

lemma factor_in (hi : d*i ∈ segment a) (hd : 0 < d) : i ∈ segment (a/d) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
    (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];exact hu)⟩

lemma multiple_count (a b : ℕ) (hd : 0 < d) :
    #(multiples a b d) = productCount a b d := by
  let f : Pair → Pair := fun p ↦ (d*p.1,d*p.2)
  have he : multiples a b d = (segment (a/d) ×ˢ segment (b/d)).image f := by
    ext ⟨x,y⟩
    rw [multiple_mem]
    constructor
    · rintro ⟨hx,hy,⟨i,rfl⟩,⟨j,rfl⟩⟩
      exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨factor_in hx hd,factor_in hy hd⟩,rfl⟩
    · intro h
      obtain ⟨⟨i,j⟩,hp,he⟩ := mem_image.mp h
      simp only [f,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hi1,(Nat.mul_le_mul_left d hi2).trans (Nat.mul_div_le _ _)⟩,
        mem_Icc.mpr ⟨Nat.mul_pos hd hj1,(Nat.mul_le_mul_left d hj2).trans (Nat.mul_div_le _ _)⟩,
        dvd_mul_right _ _,dvd_mul_right _ _⟩
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨l,r⟩ h
    simp only [f,Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd h.1) (Nat.eq_of_mul_eq_mul_left hd h.2)
  rw [he,card_image_of_injective _ hf,card_product,segment_card,segment_card,productCount]

lemma reject_count (a b : ℕ) :
    #(rejected a b) + productCount a b 6 = productCount a b 2 + productCount a b 3 := by
  have h : multiples a b 2 ∩ multiples a b 3 = multiples a b 6 := by
    ext ⟨x,y⟩
    have he : ∀ z : ℕ, 6 ∣ z ↔ 2 ∣ z ∧ 3 ∣ z := by
      intro z
      constructor
      · intro hz
        exact ⟨dvd_trans (by decide : 2 ∣ (6:ℕ)) hz,dvd_trans (by decide : 3 ∣ (6:ℕ)) hz⟩
      · rintro ⟨h2,h3⟩
        exact Nat.lcm_dvd h2 h3
    simp only [mem_inter,multiple_mem,he]
    tauto
  have he := card_union_add_card_inter (multiples a b 2) (multiples a b 3)
  rwa [h,multiple_count _ _ (by decide : 0 < 6),multiple_count _ _ (by decide : 0 < 2),
    multiple_count _ _ (by decide : 0 < 3)] at he

lemma count_le (a b d : ℕ) : d^2 * productCount a b d ≤ a*b := by
  have hu := Nat.mul_le_mul (Nat.mul_div_le a d) (Nat.mul_div_le b d)
  unfold productCount
  linarith only [hu]

lemma count_ge (a b : ℕ) (hd : 0 < d) :
    a*b ≤ d^2 * productCount a b d + d*(a+b) := by
  have ha := Nat.mod_add_div a d
  have hb := Nat.mod_add_div b d
  have hl := Nat.mod_lt a hd
  have hr := Nat.mod_lt b hd
  have h1 := Nat.mul_le_mul_right b (show a ≤ d*(a/d)+d by omega)
  have h2 := Nat.mul_le_mul_left (d*(a/d)) (show b ≤ d*(b/d)+d by omega)
  unfold productCount
  linarith only [h1,h2,Nat.mul_le_mul_right d (Nat.mul_div_le a d)]

lemma reject_le (a b : ℕ) : 3*#(rejected a b) ≤ a*b + a+b := by
  linarith only [reject_count a b,count_le a b 2,count_le a b 3,count_ge a b (by decide : 0 < 6),
    Nat.zero_le a,Nat.zero_le b]

lemma allowed_le (a b : ℕ) : 3*#(allowed23 a b) ≤ 2*(a*b) + 3*(a+b) := by
  have hs : rejected a b ⊆ segment a ×ˢ segment b :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have he := card_sdiff_add_card_eq_card hs
  rw [card_product,segment_card,segment_card] at he
  unfold allowed23
  linarith only [he,reject_count a b,count_le a b 6,count_ge a b (by decide : 0 < 2),
    count_ge a b (by decide : 0 < 3),Nat.zero_le a,Nat.zero_le b]

end Erdos272.Density
