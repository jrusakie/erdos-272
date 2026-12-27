import Solution.PrimitivePrice
namespace Erdos272.Balance
open Finset Erdos272.Star
variable {a b d i j l u v : ℕ}

lemma plot_size (i u v : ℕ) (hv : 1 ≤ v) :
    #(plot i (u+v) u 2) + (if u=0 then 1 else 0) = (i+1)*v := by
  let X := range (i+1) ×ˢ Icc (u+1) (u+v)
  have hc : #X = (i+1)*v := by simp [X,Nat.card_Icc]
  by_cases hu : u=0
  · have hh : X = insert (0,1) (plot i (u+v) u 2) := by
      ext ⟨x,y⟩
      simp only [X,mem_product,mem_range,mem_Icc,mem_insert,Prod.mk.injEq,plot_mem]
      omega
    rw [hh,card_insert_of_notMem (by rw [plot_mem];omega)] at hc
    rwa [ite_eq_left hu]
  have hh : X = plot i (u+v) u 2 := by
    ext ⟨x,y⟩
    simp only [X,mem_product,mem_range,mem_Icc,plot_mem]
    omega
  rw [← hh,ite_eq_right hu,add_zero,hc]

lemma plot_high (i u v : ℕ) :
    #(plot i (u+v) u 3) + (if u=0 ∧ 0 < i ∧ 0 < v then 1 else 0) +
      (if u≤1 ∧ 2≤u+v then 1 else 0) = #(plot i (u+v) u 2) := by
  let A := if u=0 ∧ 0 < i ∧ 0 < v then ({(1,1)} : Finset Pair) else ∅
  let B := if u≤1 ∧ 2≤u+v then ({(0,2)} : Finset Pair) else ∅
  have ha (x y : ℕ) : (x,y) ∈ A ↔ u=0 ∧ 0 < i ∧ 0 < v ∧ x=1 ∧ y=1 := by
    unfold A
    split <;> simp <;> omega
  have hb (x y : ℕ) : (x,y) ∈ B ↔ u≤1 ∧ 2≤u+v ∧ x=0 ∧ y=2 := by
    unfold B
    split <;> simp <;> omega
  have hs : plot i (u+v) u 2 = plot i (u+v) u 3 ∪ A ∪ B := by
    ext ⟨x,y⟩
    simp only [plot_mem,mem_union,ha,hb]
    omega
  have h1 : Disjoint (plot i (u+v) u 3) A := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    rw [plot_mem] at h1
    rw [ha] at h2
    omega
  have h2 : Disjoint (plot i (u+v) u 3 ∪ A) B := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    rw [mem_union,plot_mem,ha] at h1
    rw [hb] at h2
    omega
  rw [hs,card_union_of_disjoint h2,card_union_of_disjoint h1]
  unfold A B
  split_ifs <;> simp

lemma plot_sub (i u v : ℕ) : plot i (u+v) u 3 ⊆ plot i (u+v) u 2 :=
  fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1, le_trans (by decide : 2 ≤ 3) (mem_filter.mp h).2⟩

lemma crude (a b i u v : ℕ) (hv : 1 ≤ v) :
    10*((a+b)*#(plot i (u+v) u 2)+a*#(plot i (u+v) u 3))
      + 3*(a+b)*(i+(u+v))^2 ≤
    10*(a+b)*output i (u+v) u + 10*((2*a+b)*(i+1)+(a+b)*u)*v := by
  have he := Nat.mul_le_mul_left (a+b) (primitive_output i u v hv)
  have hp := congrArg (fun z ↦ (2*a+b)*z) (plot_size i u v hv)
  have hs := Nat.mul_le_mul_left a (card_le_card (plot_sub i u v))
  linarith only [he,hp,hs,Nat.zero_le (a*(if u=0 then 1 else 0))]

end Erdos272.Balance
