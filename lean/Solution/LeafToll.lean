import Solution.LeafBoard
namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance Erdos272.Star Claims
open scoped Classical
variable {F : Family} {h n x y g m k s d w : ℕ} {S T : Row}

lemma size_column (hh : h ∈ Icc 1 n) (hd : 0 < d) :
    (h-1)/d + (n-h)/d ≤ #(Scale.aligned h d (outside n h)) := by
  let f := fun i ↦ h-d*i
  let g := fun i ↦ h+d*i
  let A := segment ((h-1)/d)
  let B := segment ((n-h)/d)
  let C := Scale.aligned h d (outside n h)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  have ha (i : ℕ) (hi : i ∈ A) : 0 < d*i ∧ d*i ≤ h-1 := by
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    exact ⟨Nat.mul_pos hd hi,(Nat.mul_le_mul_left d hi').trans (Nat.mul_div_le _ _)⟩
  have hb (i : ℕ) (hi : i ∈ B) : 0 < d*i ∧ d*i ≤ n-h := by
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    exact ⟨Nat.mul_pos hd hi,(Nat.mul_le_mul_left d hi').trans (Nat.mul_div_le _ _)⟩
  have h1 : A.image f ⊆ C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := ha i hi
    unfold f
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩,?_⟩
    exact (Nat.add_mul_mod_self_left (h-d*i) d i).symm.trans (congrArg (·%d) (by omega))
  have h2 : B.image g ⊆ C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := hb i hi
    unfold g
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩,Nat.add_mul_mod_self_left _ _ _⟩
  have he : Disjoint (A.image f) (B.image g) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hij⟩ := mem_image.mp hy
    have := hb j hj
    unfold f g at hij
    omega
  have h3 : Set.InjOn f (↑A) := by
    intro i hi j hj hij
    have := ha i hi
    have := ha j hj
    unfold f at hij
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  have h4 : Function.Injective g := fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  have hh' := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint he,card_image_of_injOn h3,card_image_of_injective _ h4] at hh'
  rwa [show #A = (h-1)/d from segment_card _,show #B = (n-h)/d from segment_card _] at hh'

lemma back (hx : h < x) (hd : x%d=h%d) : h+d*((x-h)/d)=x := by
  have hv := (Nat.modEq_iff_dvd' hx.le).mp hd.symm
  rw [Nat.mul_div_cancel' hv,Nat.add_sub_of_le hx.le]

lemma right_order (_hd : 0 < d) (hx : h < x) (he : x%d=h%d) (hy : y < x) :
    (y-h)/d < (x-h)/d := by
  have hh := back hx he
  have hu := Nat.mul_div_le (y-h) d
  exact lt_of_not_ge (fun hle ↦ by have := Nat.mul_le_mul_left d hle;omega)

lemma Dual.exclude (c : Dual n h x y F) (hx : h < x) (hd : 0 < d) :
    #(exclusions F h d) ≤ ((n-h)/d-(y-x)/d)^2/4 := by
  let A := segment ((x-h)/d)
  let B := Icc ((y-h)/d+1) ((n-h)/d)
  let f := fun i ↦ h+d*i
  have hh : exclusions F h d ⊆ A.image f ×ˢ B.image f := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hr,he⟩ := mem_filter.mp hp
    obtain ⟨S,hs,hij⟩ := mem_image.mp hr
    obtain ⟨hs,T,ht,ho,_,hl,hu⟩ := mem_filter.mp hs
    have hi := (site_bounds (all_leaves c.meet ht c.left)).1
    have hj := (site_bounds (all_leaves c.meet ht c.right)).2
    have hn := (mem_Icc.mp (board_sub c.legal _ (omit_sub _ _ hs) (last_mem (unit_band.mpr ho).1))).2
    have h1 := c.aligned_right hx (unit_band.mpr ho) (by omega) hs _ (first_mem (unit_band.mpr ho).1)
    have h2 := c.order
    change i%d=h%d ∧ j%d=h%d at he
    change (first S,last S)=(i,j) at hij
    simp only [Prod.mk.injEq] at hij
    refine mem_product.mpr ⟨mem_image.mpr ⟨(i-h)/d,?_,back (by omega) he.1⟩,
      mem_image.mpr ⟨(j-h)/d,?_,back (by omega) he.2⟩⟩
    · have hp := right_order hd (show h < i by omega) he.1 (show h < i by omega)
      rw [Nat.sub_self,Nat.zero_div] at hp
      exact mem_Icc.mpr ⟨hp,Nat.div_le_div_right (by omega)⟩
    · exact mem_Icc.mpr ⟨right_order hd (by omega) he.2 (by omega),Nat.div_le_div_right (by omega)⟩
  have hl : #(exclusions F h d) ≤ #A * #B := (card_le_card hh).trans (by rw [card_product];exact Nat.mul_le_mul card_image_le card_image_le)
  have hx' := c.ends
  have hy := c.order
  have hb : (x-h)/d + (y-x)/d ≤ (y-h)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,mul_add]
    have := Nat.mul_div_le (x-h) d
    have := Nat.mul_div_le (y-x) d
    omega
  have hu := Nat.div_le_div_right (c:=d) (show y-h ≤ n-h by omega)
  have hg : #A+#B ≤ (n-h)/d-(y-x)/d := by
    unfold A B
    rw [segment_card,Nat.card_Icc]
    omega
  have hv := (product_sq #A #B).trans (Nat.pow_le_pow_left hg 2)
  omega

end Erdos272.Cross
