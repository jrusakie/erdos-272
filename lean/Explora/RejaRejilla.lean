import Explora.RejaGrid

/- `Rejilla`, the literal statement of lem:grid (D. O'Keefe, grids.tex), from the version with
   weights: `ω` is `0` at the marks and `1` at the other sites. -/
namespace Erdos272.Reja
open Finset Erdos272.Star Erdos272.Plano
open scoped Classical

variable {n x g k q u : ℕ} {C : Family} {S A K E : Row}

/-- The span fits on the board. -/
lemma span_board (hA : Check.runs x g (k+1) ⊆ E) (hE : E ⊆ Icc 1 n) :
    1 ≤ x ∧ x+k*g ≤ n := by
  have h1 := mem_Icc.mp (hE (hA (runs_zero (k:=k))))
  have h2 := mem_Icc.mp (hE (hA (runs_last (k:=k))))
  rw [Nat.mul_comm g k] at h2
  exact ⟨h1.1,h2.2⟩

/-- With weights at most one, the load is at most `w_u`. -/
lemma load_room {ω : ℕ → ℕ} (hω : ∀ z, ω z ≤ 1) (hg : 0 < g) (hE : E ⊆ Icc 1 n) (hx : 1 ≤ x)
    (hk : x+k*g ≤ n) (hu : u ∣ g) : load x g k q E ω u ≤ room n g k q u := by
  refine min_le_min_left _ (le_trans ?_ (outer_card hg hE hx hk hu))
  rw [card_eq_sum_ones]
  exact sum_le_sum fun z _ ↦ hω z

/-- The smallest loss is attained in one of the two forms. -/
lemma loss_spec (n g k q : ℕ) (D : Finset ℕ) : loss n g k q D = coverLoss n g k q D 0 ∨
    ∃ π ∈ D, π.Prime ∧ loss n g k q D = primeLoss n g k q D π :=
  Nat.sInf_mem (s:={l | l = coverLoss n g k q D 0 ∨ ∃ π ∈ D, π.Prime ∧ l = primeLoss n g k q D π})
    ⟨_,Or.inl rfl⟩

lemma loss_prime {D : Finset ℕ} {π : ℕ} (h : π ∈ D) (hp : π.Prime) :
    loss n g k q D ≤ primeLoss n g k q D π := Nat.sInf_le (Or.inr ⟨π,h,hp,rfl⟩)

lemma loss_cover (n g k q : ℕ) (D : Finset ℕ) : loss n g k q D ≤ coverLoss n g k q D 0 :=
  Nat.sInf_le (Or.inl rfl)

/-- `δ⁰_A(S)` is a lower bound for the unmarked sites left over from any progression containing `A`. -/
lemma farMark_le {P : Row} (hP : P ⊆ S) (hA : A ⊆ P) (hG : Good P) :
    farMark S A K ≤ #((S \ P) \ K) := Nat.sInf_le ⟨P,hP,hA,hG,le_refl _⟩

lemma sum_marks (E K : Row) : ∑ z ∈ E, (if z ∈ K then 0 else 1) = #(E \ K) := by
  rw [← filter_notMem_eq_sdiff,card_filter]
  exact sum_congr rfl fun z _ ↦ by by_cases h : z ∈ K <;> simp [h]

/-- **lem:grid.** -/
theorem rejilla : Rejilla := by
  intro n x g k q s M C K Z c hg hk hf hAK hKZ hs hC hpriv hc hD
  set A := Check.runs x g (k+1) with hAdef
  let ω : ℕ → ℕ := fun z ↦ if z ∈ K then 0 else 1
  have hω1 : ∀ z, ω z ≤ 1 := fun z ↦ by simp only [ω]; split_ifs <;> omega
  have hωE : ∀ E : Row, ∑ z ∈ E, ω z = #(E \ K) := fun E ↦ sum_marks E K
  have hall : C.biUnion id \ K ⊆ Z := fun z hz ↦ by
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    exact (mem_union.mp ((hC S hS).2 hz)).resolve_left hn
  have hUZ : ∑ z ∈ C.biUnion id \ A, ω z ≤ #Z := by
    rw [hωE]
    exact card_le_card ((sdiff_subset_sdiff sdiff_subset (Subset.refl K)).trans hall)
  have hSZ : ∀ S ∈ C, ∑ z ∈ (C.biUnion id \ S) \ A, ω z + #(S \ K) ≤ #Z := by
    intro S hS
    rw [hωE,← card_union_of_disjoint]
    · refine card_le_card (union_subset ((sdiff_subset_sdiff ?_ (Subset.refl K)).trans hall)
        ((sdiff_subset_sdiff ?_ (Subset.refl K)).trans hall))
      · exact sdiff_subset.trans sdiff_subset
      · exact fun z hz ↦ mem_biUnion.mpr ⟨S,hS,hz⟩
    · exact disjoint_left.mpr fun z h h' ↦
        (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).2 (mem_sdiff.mp h').1
  have hres : ∀ S₀ ∈ C, ∀ m : ℕ, ∑ S ∈ C.erase S₀, c S ≤ ∑ z ∈ (C.biUnion id \ S₀) \ A, ω z+m →
      ∑ S ∈ C, c S+s ≤ #Z+m := by
    intro S₀ hS₀ m h1
    have h2 := (hc S₀ hS₀).2.2
    have h3 := hSZ S₀ hS₀
    have h4 := add_sum_erase C c hS₀
    omega
  have hcost : ∀ S ∈ C, ∀ P ⊆ S, A ⊆ P → Good P → c S ≤ ∑ z ∈ S \ P, ω z := by
    intro S hS P hP hAP hG
    rw [hωE]
    exact (hc S hS).2.1.trans (farMark_le hP hAP hG)
  have hin : ∀ z, x < z → z < x+k*g → z ∉ A → ∀ S ∈ C, ∀ U ∈ C, S ≠ U → z ∈ S → z ∈ U → 1 ≤ ω z := by
    intro z h1 h2 h3 S hS U hU hn h4 h5
    by_cases h6 : z ∈ K
    · exact (hn (hpriv z h6 h1 h2 h3 S hS U hU h4 h5)).elim
    · simp [ω,h6]
  rcases grid (q:=q) hf hg hk (fun S hS ↦ (hC S hS).1) (fun S hS ↦ (hc S hS).1) hcost hin
    with h0|⟨S₀,hS₀,h1⟩|⟨D,hB⟩
  · subst h0
    simp only [sum_empty]
    omega
  · have := hres S₀ hS₀ 0 (by omega)
    omega
  · -- Bound the loads by the rooms `w_u`.
    obtain ⟨S₀,hS₀⟩ : C.Nonempty := by
      obtain ⟨p,hp,_⟩ := hB.closed.two
      obtain ⟨S,hS,_⟩ := hB.full p hp
      exact ⟨S,hS⟩
    have hEn : C.biUnion id ⊆ Icc 1 n := biUnion_subset.mpr fun S hS ↦ mem_powerset.mp (hf.1 hS)
    obtain ⟨hx,hxn⟩ := span_board (fun z hz ↦ mem_biUnion.mpr ⟨S₀,hS₀,(hC S₀ hS₀).1 hz⟩) hEn
    have hw : ∀ u ∈ D, load x g k q (C.biUnion id) ω u ≤ room n g k q u := fun u hu ↦
      load_room hω1 hg hEn hx hxn (Nat.dvd_of_mem_divisors (hB.closed.sub hu))
    have hallow : Allowed x g k D Z := by
      intro b hb z hz
      obtain ⟨i,hi,rfl⟩ := mem_runs.mp hz
      obtain ⟨S,hS,U,hU,hn,hl⟩ := hB.full b hb
      obtain ⟨h1,h2⟩ := mem_inter.mp (hl i (Nat.lt_succ_iff.mp hi))
      by_cases h3 : x+g/b*i ∈ A
      · exact mem_union_left _ h3
      refine mem_union_right _ ((mem_union.mp ((hC S hS).2 h1)).resolve_left fun h4 ↦ hn ?_)
      have hbg := Nat.dvd_of_mem_divisors (hB.closed.sub hb)
      have h5 := Nat.mul_le_mul_left (g/b) (Nat.lt_succ_iff.mp hi)
      rw [Nat.mul_left_comm,Nat.div_mul_cancel hbg] at h5
      refine hpriv _ h4 (Nat.lt_of_le_of_ne (Nat.le_add_right _ _) fun h6 ↦ h3 ?_)
        (Nat.lt_of_le_of_ne (Nat.add_le_add_left h5 x) fun h6 ↦ h3 ?_) h3 S hS U hU h1 h2
      · rw [← h6]; exact runs_zero
      · rw [h6,Nat.mul_comm k g]; exact runs_last
    rcases hD D hB.closed hallow with hM|⟨v,hv,hmax,hM⟩
    · -- Without a reservation.
      have h1 : ∑ S ∈ C, c S + k*∑ b ∈ D.erase 1, b.totient ≤ #Z + q*#(rim D) + loss n g k q D := by
        rcases loss_spec n g k q D with h2|⟨π,_,_,h2⟩
        · rw [h2]
          exact hB.plain.trans (Nat.add_le_add (Nat.add_le_add_right hUZ _)
            (sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hw u hu)))
        · rw [h2]
          exact (hB.prime π).trans (Nat.add_le_add (Nat.add_le_add_right hUZ _)
            (sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hw u hu)))
      unfold base at hM
      rw [← Nat.cast_sum] at hM
      omega
    · -- With a reservation at the maximal layer `v`.
      have h1 : ∀ S ∈ C, ∀ y, Saved x g k q C ω c D S y → held n g k q D y ≤ M →
          ∑ S ∈ C, c S+s ≤ #Z+M := by
        intro S hS y h2 h3
        have h4 : ∑ U ∈ C.erase S, c U + k*∑ b ∈ D.filter (¬ · ∣ y), b.totient ≤
            ∑ z ∈ (C.biUnion id \ S) \ A, ω z + q*#((rim D).filter (¬ · ∣ y)) + coverLoss n g k q D y :=
          h2.trans (Nat.add_le_add_left (sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ (hw u hu)) _)
        refine hres S hS M ?_
        unfold held at h3
        rw [← Nat.cast_sum] at h3
        omega
      obtain ⟨S,hS,U,hU,y,hy,t,ht,hgcd,h2,h3⟩ := hB.kept v hv hmax
      rcases min_le_iff.mp (hM y hy t ht hgcd) with h4|h4
      · exact h1 S hS y h2 h4
      · exact h1 U hU t h3 h4

end Erdos272.Reja
