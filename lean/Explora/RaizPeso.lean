import Explora.PlanoEnunciados

/- Payments at the root (D. O'Keefe, `roots.tex`, §6; `five/tariff.tex`; lem:six:root).
   Common framework for lem:rates and lem:six:root. A row through `h` is viewed as the rational set
   `X = {s-h}`; scaling and reflection then become multiplication by a nonzero rational. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X U : Finset ℚ} {T : Primas} {c d x y z : ℚ} {k m : ℤ}

/-- The multiples of `d` from `0` to `k·d` are in `X`. -/
def Reach (X : Finset ℚ) (d : ℚ) (k : ℤ) : Prop :=
  ∀ j : ℤ, (0 ≤ j ∧ j ≤ k) ∨ (k ≤ j ∧ j ≤ 0) → (j:ℚ)*d ∈ X

/-- `x`, `y` and the root lie in a progression contained in `X`. -/
def Link (X : Finset ℚ) (x y : ℚ) : Prop :=
  ∃ d : ℚ, ∃ k m : ℤ, x = k*d ∧ y = m*d ∧ Reach X d k ∧ Reach X d m

/-- `X` is a progression through the root. -/
def Line (X : Finset ℚ) : Prop := ∃ d : ℚ, ∀ x ∈ X, ∃ k : ℤ, x = k*d ∧ Reach X d k

/-- Removing one site other than the root suffices to leave a progression. -/
def Near (X : Finset ℚ) : Prop := ∃ y ∈ X, y ≠ 0 ∧ Line (X.erase y)

noncomputable def prem (T : Primas) (x y : ℚ) : ℕ :=
  (T.map fun e ↦ if x*e.2.1 = y*e.1 ∨ x*e.1 = y*e.2.1 then e.2.2 else 0).sum

noncomputable def gain (T : Primas) (X : Finset ℚ) (x y : ℚ) : ℕ :=
  if Link X x y then 0 else 1+prem T x y

/-- Twice the weight at the root: each unlinked pair counts in both orders. -/
noncomputable def weight (T : Primas) (X : Finset ℚ) : ℕ := ∑ x ∈ X, ∑ y ∈ X, gain T X x y

noncomputable def pull (T : Primas) (X : Finset ℚ) (z : ℚ) : ℕ := ∑ y ∈ X, gain T X z y

lemma Reach.sub (h : Reach X d k) (hm : (0 ≤ m ∧ m ≤ k) ∨ (k ≤ m ∧ m ≤ 0)) : Reach X d m :=
  fun j hj ↦ h j (by omega)

lemma Reach.last (h : Reach X d k) : (k:ℚ)*d ∈ X := h k (by omega)

lemma reach_zero (h0 : (0:ℚ) ∈ X) (d : ℚ) : Reach X d 0 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa using h0

lemma reach_one (h0 : (0:ℚ) ∈ X) (hy : y ∈ X) : Reach X y 1 := by
  intro j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa using h0
  · simpa using hy

lemma Reach.neg (h : Reach X d k) : Reach X (-d) (-k) := by
  intro j hj
  have h1 := h (-j) (by omega)
  have h2 : ((-j : ℤ):ℚ)*d = (j:ℚ)*(-d) := by push_cast; ring
  rwa [h2] at h1

lemma Link.symm (h : Link X x y) : Link X y x := by
  obtain ⟨d,k,m,h1,h2,h3,h4⟩ := h
  exact ⟨d,m,k,h2,h1,h4,h3⟩

lemma link_comm : Link X x y ↔ Link X y x := ⟨Link.symm,Link.symm⟩

lemma link_zero (h0 : (0:ℚ) ∈ X) (hy : y ∈ X) : Link X 0 y :=
  ⟨y,0,1,by simp,by simp,reach_zero h0 y,reach_one h0 hy⟩

lemma link_self (h0 : (0:ℚ) ∈ X) (hy : y ∈ X) : Link X y y :=
  ⟨y,1,1,by simp,by simp,reach_one h0 hy,reach_one h0 hy⟩

lemma prem_comm (T : Primas) (x y : ℚ) : prem T x y = prem T y x := by
  unfold prem
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ if_congr ?_ rfl rfl)
  constructor <;> rintro (h|h)
  exacts [Or.inr h.symm,Or.inl h.symm,Or.inr h.symm,Or.inl h.symm]

lemma gain_comm (T : Primas) (X : Finset ℚ) (x y : ℚ) : gain T X x y = gain T X y x := by
  unfold gain
  rw [prem_comm T x y]
  exact if_congr link_comm rfl rfl

lemma gain_of_link (h : Link X x y) : gain T X x y = 0 := ite_eq_left h

lemma gain_of_not (h : ¬ Link X x y) : gain T X x y = 1+prem T x y := ite_eq_right h

/-! ### Scaling -/

noncomputable def stretch (c : ℚ) (X : Finset ℚ) : Finset ℚ := X.image fun x ↦ c*x

lemma mul_inj_on (hc : c ≠ 0) : Function.Injective fun x : ℚ ↦ c*x :=
  fun _ _ h ↦ mul_left_cancel₀ hc h

lemma mem_stretch (hc : c ≠ 0) : c*x ∈ stretch c X ↔ x ∈ X := by
  unfold stretch
  rw [(mul_inj_on hc).mem_finset_image]

lemma mem_stretch' (hc : c ≠ 0) : x ∈ stretch c X ↔ c⁻¹*x ∈ X := by
  rw [← mem_stretch hc (x:=c⁻¹*x) (X:=X),mul_inv_cancel_left₀ hc]

lemma card_stretch (hc : c ≠ 0) : #(stretch c X) = #X := card_image_of_injective _ (mul_inj_on hc)

lemma stretch_stretch (a b : ℚ) : stretch a (stretch b X) = stretch (a*b) X := by
  unfold stretch
  rw [image_image]
  exact image_congr fun x _ ↦ by simp only [Function.comp_apply,mul_assoc]

lemma stretch_one : stretch 1 X = X := by
  unfold stretch
  simp

lemma zero_stretch (hc : c ≠ 0) : (0:ℚ) ∈ stretch c X ↔ (0:ℚ) ∈ X := by
  simpa using mem_stretch (x:=0) (X:=X) hc

lemma reach_stretch (hc : c ≠ 0) : Reach (stretch c X) (c*d) k ↔ Reach X d k := by
  refine forall₂_congr fun j _ ↦ ?_
  rw [← mem_stretch hc (X:=X)]
  exact Iff.of_eq (congrArg (· ∈ stretch c X) (by ring))

lemma link_stretch (hc : c ≠ 0) : Link (stretch c X) (c*x) (c*y) ↔ Link X x y := by
  constructor
  · rintro ⟨e,k,m,h1,h2,h3,h4⟩
    obtain ⟨d,rfl⟩ : ∃ d, e = c*d := ⟨c⁻¹*e,(mul_inv_cancel_left₀ hc e).symm⟩
    exact ⟨d,k,m,mul_left_cancel₀ hc (by rw [h1]; ring),mul_left_cancel₀ hc (by rw [h2]; ring),
      (reach_stretch hc).mp h3,(reach_stretch hc).mp h4⟩
  · rintro ⟨d,k,m,h1,h2,h3,h4⟩
    exact ⟨c*d,k,m,by rw [h1]; ring,by rw [h2]; ring,(reach_stretch hc).mpr h3,
      (reach_stretch hc).mpr h4⟩

lemma prem_stretch (hc : c ≠ 0) : prem T (c*x) (c*y) = prem T x y := by
  unfold prem
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ if_congr ?_ rfl rfl)
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc,mul_right_inj' hc,mul_right_inj' hc]

lemma gain_stretch (hc : c ≠ 0) : gain T (stretch c X) (c*x) (c*y) = gain T X x y := by
  unfold gain
  rw [prem_stretch hc]
  exact if_congr (link_stretch hc) rfl rfl

lemma pull_stretch (hc : c ≠ 0) : pull T (stretch c X) (c*z) = pull T X z := by
  unfold pull
  conv_lhs => rw [stretch,sum_image fun _ _ _ _ h ↦ mul_inj_on hc h]
  exact sum_congr rfl fun y _ ↦ gain_stretch hc

lemma weight_stretch (hc : c ≠ 0) : weight T (stretch c X) = weight T X := by
  change ∑ z ∈ stretch c X, pull T (stretch c X) z = ∑ z ∈ X, pull T X z
  conv_lhs => rw [stretch,sum_image fun _ _ _ _ h ↦ mul_inj_on hc h]
  exact sum_congr rfl fun z _ ↦ pull_stretch hc

lemma Line.stretch (h : Line X) (hc : c ≠ 0) : Line (stretch c X) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨c*d,fun x hx ↦ ?_⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨k,h1,h2⟩ := hd y hy
  exact ⟨k,by rw [h1]; ring,(reach_stretch hc).mpr h2⟩

lemma line_stretch (hc : c ≠ 0) : Line (stretch c X) ↔ Line X := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.stretch hc⟩
  have := h.stretch (inv_ne_zero hc)
  rwa [stretch_stretch,inv_mul_cancel₀ hc,stretch_one] at this

lemma stretch_erase (hc : c ≠ 0) : (stretch c X).erase (c*y) = stretch c (X.erase y) :=
  (image_erase (mul_inj_on hc) X y).symm

lemma near_stretch (hc : c ≠ 0) : Near (stretch c X) ↔ Near X := by
  constructor
  · rintro ⟨z,hz,h0,h1⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    refine ⟨y,hy,fun h ↦ h0 (by rw [h,mul_zero]),?_⟩
    rwa [stretch_erase hc,line_stretch hc] at h1
  · rintro ⟨y,hy,h0,h1⟩
    refine ⟨c*y,(mem_stretch hc).mpr hy,mul_ne_zero hc h0,?_⟩
    rwa [stretch_erase hc,line_stretch hc]

/-! ### Removing sites -/

/-- If the links between the remaining sites do not use the removed ones, the weight splits. -/
lemma weight_split (hU : U ⊆ X)
    (hp : ∀ x ∈ X \ U, ∀ y ∈ X \ U, Link X x y → Link (X \ U) x y) :
    weight T (X \ U) + 2*∑ x ∈ U, ∑ y ∈ X \ U, gain T X x y ≤ weight T X := by
  have h1 : weight T X = (∑ x ∈ X \ U, (∑ y ∈ X \ U, gain T X x y + ∑ y ∈ U, gain T X x y)) +
      ∑ x ∈ U, (∑ y ∈ X \ U, gain T X x y + ∑ y ∈ U, gain T X x y) := by
    unfold weight
    rw [sum_sdiff hU]
    exact sum_congr rfl fun x _ ↦ (sum_sdiff hU).symm
  have h2 : weight T (X \ U) ≤ ∑ x ∈ X \ U, ∑ y ∈ X \ U, gain T X x y := by
    refine sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ ?_
    by_cases h : Link X x y
    · rw [gain_of_link (hp x hx y hy h)]
      exact Nat.zero_le _
    · rw [gain_of_not h]
      unfold gain
      split_ifs <;> omega
  have h3 : ∑ x ∈ X \ U, ∑ y ∈ U, gain T X x y = ∑ x ∈ U, ∑ y ∈ X \ U, gain T X x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ gain_comm T X y x
  rw [h1,sum_add_distrib,sum_add_distrib,h3]
  omega

/-- A block without links to the rest pays all the cross pairs. -/
lemma weight_cut (hU : U ⊆ X) (h0 : (0:ℚ) ∈ X) (hz : (0:ℚ) ∉ U)
    (hn : ∀ x ∈ U, ∀ y ∈ X, y ∉ U → y ≠ 0 → ¬ Link X x y) :
    weight T (X \ U) + 2*(#U*(#X-1-#U)) ≤ weight T X := by
  have h0' : (0:ℚ) ∈ X \ U := mem_sdiff.mpr ⟨h0,hz⟩
  have hside : ∀ x ∈ X \ U, x ≠ 0 → ∀ (d : ℚ) (k : ℤ), x = k*d → Reach X d k →
      Reach (X \ U) d k := by
    intro x hx hx0 d k he hr j hj
    refine mem_sdiff.mpr ⟨hr j hj,fun hu ↦ ?_⟩
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact hn _ hu x h1 h2 hx0 ⟨d,j,k,rfl,he,hr.sub hj,hr⟩
  refine le_trans ?_ (weight_split hU ?_)
  · refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx ↦ ?_
    calc #X-1-#U = #((X \ U).erase 0) := by rw [card_erase_of_mem h0',card_sdiff_of_subset hU]; omega
      _ = ∑ _y ∈ (X \ U).erase 0, 1 := by rw [card_eq_sum_ones]
      _ ≤ ∑ y ∈ (X \ U).erase 0, gain T X x y := by
        refine sum_le_sum fun y hy ↦ ?_
        obtain ⟨h1,h2⟩ := mem_erase.mp hy
        obtain ⟨h3,h4⟩ := mem_sdiff.mp h2
        rw [gain_of_not (hn x hx y h3 h4 h1)]
        omega
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  · rintro x hx y hy ⟨d,k,m,h1,h2,h3,h4⟩
    by_cases hx0 : x = 0
    · exact hx0 ▸ link_zero h0' hy
    by_cases hy0 : y = 0
    · exact hy0 ▸ (link_zero h0' hx).symm
    · exact ⟨d,k,m,h1,h2,hside x hx hx0 d k h1 h3,hside y hy hy0 d m h2 h4⟩

/-- The farthest site takes no part in the links of the others. -/
lemma weight_top (h0 : (0:ℚ) ∈ X) (hz : z ∈ X) (hz0 : z ≠ 0) (hm : ∀ x ∈ X, |x| ≤ |z|) :
    weight T (X.erase z) + 2*pull T X z ≤ weight T X := by
  have hside : ∀ x ∈ X \ {z}, ∀ (d : ℚ) (k : ℤ), x = k*d → Reach X d k →
      Reach (X \ {z}) d k := by
    intro x hx d k he hr j hj
    refine mem_sdiff.mpr ⟨hr j hj,fun hu ↦ ?_⟩
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    have h3 := mem_singleton.mp hu
    have hd : d ≠ 0 := by
      rintro rfl
      exact hz0 (by rw [← h3,mul_zero])
    have h4 := hm x h1
    rw [he,← h3,abs_mul,abs_mul] at h4
    have h5 : |(k:ℚ)| ≤ |(j:ℚ)| := le_of_mul_le_mul_right h4 (abs_pos.mpr hd)
    have h6 : |k| ≤ |j| := by exact_mod_cast h5
    have h7 : j = k := by
      rcases hj with hj|hj
      · rw [abs_of_nonneg hj.1,abs_of_nonneg (hj.1.trans hj.2)] at h6
        omega
      · rw [abs_of_nonpos hj.2,abs_of_nonpos (hj.1.trans hj.2)] at h6
        omega
    exact h2 (mem_singleton.mpr (by rw [he,← h3,h7]))
  have h1 : pull T X z = ∑ x ∈ ({z} : Finset ℚ), ∑ y ∈ X \ {z}, gain T X x y := by
    rw [sum_singleton]
    unfold pull
    rw [← sum_sdiff (singleton_subset_iff.mpr hz),sum_singleton,gain_of_link (link_self h0 hz),
      add_zero]
  rw [h1,← sdiff_singleton_eq_erase]
  refine weight_split (singleton_subset_iff.mpr hz) ?_
  rintro x hx y hy ⟨d,k,m,h1,h2,h3,h4⟩
  exact ⟨d,k,m,h1,h2,hside x hx d k h1 h3,hside y hy d m h2 h4⟩

/-- Lower bound from a subset of unlinked sites. -/
lemma card_le_pull {V : Finset ℚ} (hV : V ⊆ X) (hn : ∀ y ∈ V, ¬ Link X z y) : #V ≤ pull T X z := by
  rw [card_eq_sum_ones]
  refine (sum_le_sum fun y hy ↦ ?_).trans (sum_le_sum_of_subset hV)
  rw [gain_of_not (hn y hy)]
  omega

end Erdos272.Plano.Raiz
