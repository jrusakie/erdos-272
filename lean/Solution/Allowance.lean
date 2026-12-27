import Solution.RectSieve

namespace Erdos272.Star
open Finset

/-- Count a wing without the edge through the root. -/
def outer (a : ℕ) := (wing a).filter fun p ↦ 0 < p.1

@[simp]
lemma mem_outer {a i j : ℕ} : (i,j) ∈ outer a ↔ (i,j) ∈ wing a ∧ 0 < i :=
  mem_filter

lemma outer_size (a : ℕ) : #(wing a) ≤ #(outer a) + if a=0 then 0 else 1 := by
  by_cases ha : a=0
  · subst a
    have : wing 0 = ∅ := by ext ⟨i,j⟩; simp [mem_wing]; omega
    rw [this,card_empty]; exact Nat.zero_le _
  rw [ite_eq_right ha]
  have sub : wing a ⊆ insert (0,1) (outer a) := by
    rintro ⟨i,j⟩ h
    obtain ⟨_,_,hc⟩ := mem_wing.mp h
    by_cases h0 : i=0
    · subst i
      have : j=1 := by simpa [Nat.Coprime] using hc
      exact mem_insert.mpr (.inl (by rw [this]))
    · exact mem_insert.mpr (.inr (mem_outer.mpr ⟨h,Nat.pos_of_ne_zero h0⟩))
  exact (card_le_card sub).trans (card_insert_le _ _)

lemma broad_wing (a : ℕ) : a*a + 2*a ≤ 4 * #(wing a) := by
  by_cases ha : 1 ≤ a
  · have h := rectangular_sieve a a ha ha

    have sub : segment a ×ˢ segment a ⊆
        bad a a ∪ (wing a ∪ (wing a).image Prod.swap) ∪ {(1,1)} := by
      rintro ⟨i,j⟩ hs
      simp only [mem_product,segment,mem_Icc] at hs
      simp only [mem_union]
      by_cases hco : i.Coprime j
      · rcases lt_trichotomy i j with hij|hij|hij
        · exact .inl (.inr (.inl (mem_wing.mpr ⟨hij,hs.2.2,hco⟩)))
        · subst j
          have h1 := (Nat.coprime_self _).mp hco
          exact .inr (by simp [h1])
        · exact .inl (.inr (.inr (mem_image.mpr
            ⟨(j,i),mem_wing.mpr ⟨hij,hs.1.2,hco.symm⟩,rfl⟩)))
      · exact .inl (.inl (mem_bad.mpr ⟨hs.1,hs.2,hco⟩))
    -- Two directed boundary edges share a single diagonal exception.
    have h01 : (0,1) ∈ wing a := mem_wing.mpr ⟨by decide,ha,Nat.coprime_one_right 0⟩
    have hx : (0,1) ∉ segment a ×ˢ segment a := by simp [segment]
    have hy : (1,0) ∉ insert (0,1) (segment a ×ˢ segment a) := by simp [segment]
    have hh := insert_subset (show (0,1) ∈ bad a a ∪ (wing a ∪ (wing a).image Prod.swap) ∪
        {(1,1)} from mem_union.mpr (.inl (mem_union.mpr (.inr (mem_union.mpr (.inl h01)))))) sub
    have h10 : (1,0) ∈ bad a a ∪ (wing a ∪ (wing a).image Prod.swap) ∪ {(1,1)} :=
      mem_union.mpr (.inl (mem_union.mpr (.inr (mem_union.mpr
        (.inr (mem_image.mpr ⟨(0,1),h01,rfl⟩))))))
    have he := (card_le_card (insert_subset h10 hh)).trans (card_union_le _ _)
    rw [card_insert_of_notMem hy,card_insert_of_notMem hx,card_product,segment_card,
      card_singleton] at he
    have h1 := card_union_le (bad a a) (wing a ∪ (wing a).image Prod.swap)
    have h2 := card_union_le (wing a) ((wing a).image Prod.swap)
    have h3 : #((wing a).image Prod.swap) ≤ #(wing a) := card_image_le
    omega
  · rw [show a=0 by omega]
    simp

lemma wing_linear (a : ℕ) : a ≤ #(wing a) := by
  have := square_bound a
  omega

/-- The gap at the cut costs u*v pairs. The consecutive pair and the
    missing one-step axis cell together save one additional unit. -/
lemma balance (a u v : ℕ) (hv : 1 ≤ v) :
    v + #(bad a (u+v)) + u*v + (if a=0 then 0 else 1) ≤
      #(wing a) + #(wing (u+v)) + a*u := by
  have hb : 1 ≤ u+v := by omega
  have h1 := broad_wing a
  have h2 := broad_wing (u+v)
  split
  · next ha =>
    subst a
    have he : bad 0 (u+v) = ∅ := by simp [bad,segment]
    rw [he,card_empty]
    nlinarith [sq_nonneg ((u:ℤ)+1-v)]
  · next ha =>
    by_cases h : 2 ≤ a+u
    · have h3 := rectangular_sieve a (u+v) (by omega) hb
      nlinarith [sq_nonneg ((a:ℤ)+u-v)]
    · rw [show a=1 by omega,show u=0 by omega]
      have he : bad 1 v = ∅ := by
        ext ⟨i,j⟩
        simp [mem_bad]
        intro hi hi' _ _
        rw [show i=1 by omega]
        exact Nat.coprime_one_left _
      rw [zero_add,he,card_empty]
      have := wing_linear 1
      have := wing_linear v
      omega

def safe (u b : ℕ) := (outer b).filter fun p ↦ u < p.1 ∨ p.2 ≤ u ∨ p.2 = p.1+1

lemma safe_size (u v : ℕ) (hv : 1 ≤ v) :
    #(outer (u+v)) + (if u=0 then 0 else 1) ≤ #(safe u (u+v)) + u*v := by
  let R := segment u ×ˢ Icc (u+1) (u+v)
  let J := (outer (u+v)) \ (safe u (u+v))
  have sub : J ⊆ R := by
    rintro ⟨i,j⟩ hp
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hw,hi⟩ := mem_outer.mp ho
    have hj := (mem_wing.mp hw).2.1
    have hh := not_and.mp (mt mem_filter.mpr hn) ho
    simp only [not_or] at hh
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,mem_Icc.mpr ⟨by omega,hj⟩⟩
  have hc : #R = u*v := by simp [R,Nat.card_Icc]
  have hcard : #J + #(safe u (u+v)) = #(outer (u+v)) :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  split
  · have := card_le_card sub
    omega
  · next hu =>
    have h1 : (u,u+1) ∈ R := mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
    have h2 : (u,u+1) ∉ J := by
      intro hp
      obtain ⟨ho,hn⟩ := mem_sdiff.mp hp
      exact hn (mem_filter.mpr ⟨ho,.inr (.inr rfl)⟩)
    have h := card_le_card (insert_subset h1 sub)
    rw [card_insert_of_notMem h2] at h
    omega

lemma allowance (a u v : ℕ) (hv : 1 ≤ v) :
    v + #(bad a (u+v)) ≤
      #(outer a) + #(safe u (u+v)) + a*u + if u=0 then 1 else 0 := by
  have he := balance a u v hv
  have hl := outer_size a
  have hr := outer_size (u+v)
  have hc := safe_size u v hv
  rw [ite_eq_right (show u+v ≠ 0 by omega)] at hr
  by_cases hu : u=0
  · rw [ite_eq_left hu] at hc ⊢
    omega
  · rw [ite_eq_right hu] at hc ⊢
    omega

end Erdos272.Star
