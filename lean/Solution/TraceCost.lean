import Solution.SeptTraces
namespace Erdos272.Diagram
open Finset Check Intervals
open scoped Classical
variable {F G : Family} {S T P Q U : Row} {n a d : ℕ} {w : Row → ℚ}

def merged (F : Family) (P T : Row) : Prop := ∀ S ∈ F, T ⊆ S → P ⊆ S

def twoOfFour (x y l r : Prop) : Prop :=
  (x ∧ y) ∨ (x ∧ l) ∨ (x ∧ r) ∨ (y ∧ l) ∨ (y ∧ r) ∨ (l ∧ r)

def saved (F : Family) (P : Row) := twoOfFour
  (merged F P (three (xCode P))) (merged F P (four (yCode P)))
  (merged F P (prefix6 P)) (merged F P (suffix6 P))

noncomputable def critical (F : Family) := (reserve F).filter fun P ↦ ¬ saved F P

lemma merged_weight (hu : T ⊆ P) (h : merged F P T) (w : Row → ℚ) :
    weight F w T = weight F w P := by
  apply sum_congr rfl
  intro S hs
  have he : T ⊆ S ↔ P ⊆ S := ⟨h S hs,hu.trans⟩
  simp only [inc,he]

lemma first_bounds (hp : P ∈ windows (Icc 1 n)) :
    0 < (first P : ℚ) ∧ (first P : ℚ) < n+1 := by
  obtain ⟨hu,hc,_⟩ := mem_windows.mp hp
  have := mem_Icc.mp (hu (first_mem (card_pos.mp (by omega))))
  exact_mod_cast (show 0 < first P ∧ first P < n+1 by omega)

def price (n : ℕ) (F : Family) (w : Row → ℚ) (P : Row) : ℚ :=
  (n+1 : ℚ) * weight F w (three (xCode P))^2 +
  (n+1 : ℚ) * weight F w (four (yCode P))^2 +
  ((n+1 : ℚ) - first (prefix6 P)) * weight F w (prefix6 P)^2 +
  (first (suffix6 P) : ℚ) * weight F w (suffix6 P)^2

lemma strict_price {m l r x y u v t : ℚ}
    (hm : 0 < m) (hl : l < m) (hr : 0 < r) (ho : l < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t)
    (h : twoOfFour (x=t) (y=t) (u=t) (v=t)) :
    m*t < m*x + m*y + (m-l)*u + r*v := by
  have h1 := mul_nonneg hm.le hx
  have h2 := mul_nonneg hm.le hy
  have h3 := mul_nonneg (sub_nonneg.mpr hl.le) hu
  have h4 := mul_nonneg hr.le hv
  have h5 := mul_pos hm ht
  have h6 := mul_pos (sub_pos.mpr hl) ht
  have h7 := mul_pos hr ht
  have h8 := mul_pos (sub_pos.mpr ho) ht
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith

lemma debit (hu : F ⊆ (Icc 1 n).powerset) (hp : P ∈ reserve F)
    (hz : ∀ R ∈ critical F, weight F w R = 0) :
    (n+1 : ℚ) * weight F w P^2 < price n F w P ∨
      weight F w P = 0 ∧ 0 ≤ price n F w P := by
  obtain ⟨_,_,hl,hr,ho⟩ := code_bounds hu hp
  have hm : 0 < (n+1 : ℚ) := by positivity
  have hl' := (first_bounds hl).2
  have hr' := (first_bounds hr).1
  by_cases hh : weight F w P = 0
  · exact .inr ⟨hh,add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hm.le (sq_nonneg _)) (mul_nonneg hm.le (sq_nonneg _)))
      (mul_nonneg (sub_nonneg.mpr hl'.le) (sq_nonneg _))) (mul_nonneg hr'.le (sq_nonneg _))⟩
  left
  refine strict_price hm hl' hr' (by exact_mod_cast ho) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (sq_nonneg _) (sq_pos_of_ne_zero hh) ?_
  have h : saved F P := of_not_not fun h ↦ hh (hz P (mem_filter.mpr ⟨hp,h⟩))
  obtain ⟨h1,h2,h3,h4⟩ := trace_sub hp
  have he (A : Row) (ha : A ⊆ P) (hb : merged F P A) :
      weight F w A ^ 2 = weight F w P ^ 2 := by rw [merged_weight ha hb]
  rcases h with ⟨x,y⟩|⟨x,l⟩|⟨x,r⟩|⟨y,l⟩|⟨y,r⟩|⟨l,r⟩
  · exact Or.inl ⟨he _ h1 x,he _ h2 y⟩
  · exact Or.inr (.inl ⟨he _ h1 x,he _ h3 l⟩)
  · exact Or.inr (.inr (.inl ⟨he _ h1 x,he _ h4 r⟩))
  · exact Or.inr (.inr (.inr (.inl ⟨he _ h2 y,he _ h3 l⟩)))
  · exact Or.inr (.inr (.inr (.inr (.inl ⟨he _ h2 y,he _ h4 r⟩))))
  · exact Or.inr (.inr (.inr (.inr (.inr ⟨he _ h3 l,he _ h4 r⟩))))

end Erdos272.Diagram
