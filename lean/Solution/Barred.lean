import Solution.Residues

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F : Family} {n a b h t x y i j E e : ℕ}

lemma exclusions_bound (hn : 12 ≤ n) (hf : IsArithInterSet n F)
    (hm : Meets F) (ho : Oriented F h)
    (he : 0 < e) (heu : e ≤ 3) (hx : x=shortSide n h) :
    4*e^2*#(exclusions F h e) ≤ (n-x)^2+36*n := by
  rcases ho with hR|h0
  · obtain ⟨c,v,hw⟩ := wing_exists hf hm hR
    let L := aligned h e (Icc (h+1) (c-1))
    let R := aligned h e (Icc (v+1) n)
    have hu : exclusions F h e ⊆ L ×ˢ R := by
      rintro ⟨u,y⟩ hp
      obtain ⟨hq,h1,h2⟩ := mem_filter.mp hp
      obtain ⟨hu,hy⟩ := mem_product.mp (hw.contains hq)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hu,h1⟩,mem_filter.mpr ⟨hy,h2⟩⟩
    have hc := card_le_card hu
    rw [card_product] at hc
    have hl : e*#L ≤ c-1+1-(h+1)+2*e := aligned_upper _ _ _ he
    have hr : e*#R ≤ n+1-(v+1)+2*e := aligned_upper _ _ _ he
    have h1 := hw.left
    have h2 := hw.mid
    have h3 := hw.right
    unfold shortSide at hx
    have hs : e*#L+e*#R ≤ n-x+12 := by omega
    have hsq := (product_sq (e*#L) (e*#R)).trans (Nat.pow_le_pow_left hs 2)
    linarith only [hsq,Nat.mul_le_mul_left (e^2) hc,hn,Nat.sub_le n x]
  · simp [exclusions,no_reserve h0]

lemma aligned_sq (hn : 12 ≤ n) (hh : h ∈ Icc 1 n) (he : 0 < e) (heu : e ≤ 3) :
    2*n^2 ≤ 4*e^2*(#(aligned h e (outside n h))).choose 2 + 96*n := by
  let k := #(aligned h e (outside n h))
  have hk : k ≤ n := (card_le_card (show aligned h e (outside n h) ⊆ outside n h
      from filter_subset _ _)).trans ((outside_card hh).le.trans (Nat.sub_le _ _))
  have hu : e*k ≤ 3*n := Nat.mul_le_mul heu hk
  have hh' : e^2*k ≤ 9*n := Nat.mul_le_mul (Nat.pow_le_pow_left heu 2) hk
  have hl := aligned_lower hh he
  have hsq := Nat.pow_le_pow_left (show n ≤ e*k+6 by unfold k;omega) 2
  change _ ≤ 4*e^2*k.choose 2 + _
  linarith only [hsq,hu,hh',hn,congrArg (e^2*·) (twice_pairs k)]

lemma barred_bound (hn : 12 ≤ n) (hf : IsArithInterSet n F)
    (hm : Meets F) (hh : h ∈ Icc 1 n) (ho : Oriented F h)
    (he : Branch F h e) (hx : x=shortSide n h) :
    rate e*(2*n^2-(n-x)^2) ≤ 4*M*#(barred n h e F)+132*M*n := by
  by_cases h0 : e=0
  · simp [h0,rate]
  have h1 : 0 < e := by omega
  have h2 : e ≤ 3 := by have := he.1; unfold Mode at this;omega
  have h3 := exclusions_bound hn hf hm ho h1 h2 hx
  have h4 := aligned_sq hn hh h1 h2
  have h5 := column_blocked (he.2.1 h0) hm n
  have h6 : 2*n^2-(n-x)^2 ≤ 4*e^2*#(barred n h e F)+132*n := by
    have h7 : 2*n^2 ≤ 4*e^2*#(barred n h e F)+132*n+(n-x)^2 := by
      linarith only [h3,h4,Nat.mul_le_mul_left (e^2) h5]
    omega
  have hh' : rate e ≤ M := Nat.div_le_self _ _
  linarith only [Nat.mul_le_mul_left (rate e) h6,Nat.mul_le_mul_right n hh',
    congrArg (· * #(barred n h e F)) (exact_rate h1 (by omega))]

theorem saving_bound (hn : 12 ≤ n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (ho : Oriented F h) (he : Branch F h e)
    (ht : t+4 ≤ n) (hx : x=shortSide n h) (hl : ∃ S ∈ Omits F h, #S=t+3) :
    saving e n x t ≤ 4*M*(#(unused n h F) + 4*#(barred n h e F)) + 546*M*n := by
  have h1 := unused_bound hf hm hh ho ht hx hl
  have h2 := barred_bound hn hf hm hh ho he hx
  unfold saving
  linarith only [Nat.mul_le_mul_left M h1,h2]

end Erdos272.Scale
