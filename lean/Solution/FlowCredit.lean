import Solution.FlowTip
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

lemma square_col (L R : ℕ) (hd : 2 ≤ e) :
    2*(L+R)^2 ≤ 4*e^2*(L/e+R/e).choose 2 + 5*e^2*(L+R) := by
  let k := L/e+R/e
  have hp : 0 < e := by omega
  have hk : e*k ≤ L+R := by
    unfold k
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
  have hb : L+R ≤ e*k + 2*e := by
    unfold k
    rw [mul_add]
    have h1 := Nat.lt_mul_div_succ L hp
    have h2 := Nat.lt_mul_div_succ R hp
    rw [mul_add,mul_one] at h1 h2
    omega
  show 2*(L+R)^2 ≤ 4*e^2*k.choose 2 + 5*e^2*(L+R)
  have hq : 2*e ≤ e^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ hd
  linarith only [diff_sq hb hk,congrArg (e^2*·) (twice_pairs k),
      Nat.mul_le_mul_left e hk,Nat.mul_le_mul_right (L+R) hq]

lemma cut_price (hw : Wings F n h c z) (hd : 0 < d) :
    4*d^2*#(exclusions F h d) ≤ (n-h)^2 := by
  let A := segment ((c-h)/d)
  let B := Icc ((c-h)/d+1) ((n-h)/d)
  let f := fun i ↦ h+d*i
  have hc := hw.left
  have hz := hw.mid
  have hn := hw.right
  have hh : exclusions F h d ⊆ A.image f ×ˢ B.image f := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hr,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp (hw.contains hr)
    obtain ⟨hi,hi'⟩ := mem_Icc.mp h1
    obtain ⟨hj,hj'⟩ := mem_Icc.mp h2
    change i%d=h%d ∧ j%d=h%d at he
    refine mem_product.mpr ⟨mem_image.mpr ⟨(i-h)/d,?_,back (by omega) he.1⟩,
      mem_image.mpr ⟨(j-h)/d,?_,back (by omega) he.2⟩⟩
    · have hp := right_order hd (show h < i by omega) he.1 (show h < i by omega)
      rw [Nat.sub_self,Nat.zero_div] at hp
      exact mem_Icc.mpr ⟨hp,Nat.div_le_div_right (by omega)⟩
    · exact mem_Icc.mpr ⟨right_order hd (by omega) he.2 (by omega),Nat.div_le_div_right (by omega)⟩
  have hl : #(exclusions F h d) ≤ #A * #B := (card_le_card hh).trans (by
    rw [card_product];exact Nat.mul_le_mul card_image_le card_image_le)
  have hg : #A+#B ≤ (n-h)/d := by
    have := Nat.div_le_div_right (c:=d) (show c-h ≤ n-h by omega)
    unfold A B
    rw [segment_card,Nat.card_Icc]
    omega
  have hv := (product_sq #A #B).trans (Nat.pow_le_pow_left hg 2)
  have hv' : 4*#(exclusions F h d) ≤ ((n-h)/d)^2 := by omega
  rw [mul_comm 4,mul_assoc]
  apply (Nat.mul_le_mul_left _ hv').trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_div_le _ _) _

namespace Root
variable (p : Root N h F)
include p

lemma credit (hf : Side N h L F) (he : Branch F h e) :
    Scale.rate e*(2*N^2) ≤ 4*M*#(held (N+1) h F (mask e) (mask e)) +
      Scale.rate e*(N-L)^2 + 5*M*N := by
  by_cases h0 : e=0
  · rw [h0,show Scale.rate 0 = 0 by decide,zero_mul]
    exact Nat.zero_le _
  have hem := he.1
  unfold Scale.Mode at hem
  have hp : 0 < e := by omega
  have h1 := column_blocked (he.2.1 h0) p.meet (N+1)
  have h2 := Nat.choose_le_choose 2 (size_column p.board hp)
  have h3 : 4*e^2*#(exclusions F h e) ≤ (N-L)^2 := by
    rcases hf.2 with rfl|⟨_,ha⟩
    · rcases faced hf.1 with hR|hu
      · obtain ⟨c,z,hw⟩ := wing_exists p.legal p.meet hR
        have := mem_Icc.mp p.board
        rw [show N-(h-1)=N+1-h by omega]
        exact cut_price hw hp
      simp [exclusions,no_reserve hu]
    simp [exclusions,free hf.1 ha]
  have h4 : barred (N+1) h e F ⊆ held (N+1) h F (mask e) (mask e) := by
    rintro ⟨i,j⟩ ht
    obtain ⟨hu,hi,hj⟩ := mem_filter.mp ht
    have hu' := (mem_sdiff.mp hu).1
    refine mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hu',fun hg ↦ hg.1.resolve_left h0 ?_⟩⟩
    exact Nat.dvd_gcd (residue_iff.mp hi) (residue_iff.mp hj)
  have h5 := square_col (h-1) (N+1-h) (e:=e) (by omega)
  rw [show h-1+(N+1-h)=N by have := mem_Icc.mp p.board;omega] at h5
  have h6 := (h2.trans h1).trans (Nat.add_le_add_right (card_le_card h4) _)
  have ht := Nat.mul_le_mul_left (Scale.rate e) (show 2*N^2 ≤
      4*e^2*#(held (N+1) h F (mask e) (mask e))+(N-L)^2+5*e^2*N by
    linarith only [h5,h3,Nat.mul_le_mul_left (4*e^2) h6])
  rw [← exact_rate (by omega : 1 ≤ e) (by omega)]
  linarith only [ht]

end Root
end Erdos272.Flow
