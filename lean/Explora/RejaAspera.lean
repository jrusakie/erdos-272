import Explora.RejaRejilla

/- eq:rough of D. O'Keefe (grids.tex): the correction that does not depend on the length of the board. The
   missing divisors and the discards are charged to layers that are present; at weight one Wu's bound suffices. -/
namespace Erdos272.Reja
open Finset Erdos272.Star Erdos272.Plano
open scoped Classical

variable {n x g q b : ℕ} {D : Finset ℕ} {C : Family} {S : Row}

/-- Each label `(u,p)` is charged to the layer `up`. -/
lemma prime_count (hpos : ∀ b ∈ D, 0 < b) (π : ℕ) :
    ∑ u ∈ D, #(D.filter fun p ↦ p.Prime ∧ p ≠ π ∧ u*p ∈ D) ≤
      ∑ b ∈ D.erase 1, #(b.primeFactors.erase π) := by
  rw [← card_sigma,← card_sigma]
  refine card_le_card_of_injOn (fun a ↦ ⟨a.1*a.2,a.2⟩) ?_ ?_
  · rintro ⟨u,p⟩ h
    obtain ⟨hu,h⟩ := mem_sigma.mp h
    obtain ⟨_,hp,hn,hup⟩ := mem_filter.mp h
    have h0 := hpos _ hu
    have h1 := Nat.mul_le_mul h0 hp.two_le
    exact mem_sigma.mpr ⟨mem_erase.mpr ⟨by simp only at h1 ⊢; omega,hup⟩,mem_erase.mpr
      ⟨hn,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,(hpos _ hup).ne'⟩⟩⟩
  · rintro ⟨u,p⟩ h ⟨v,r⟩ h' he
    have hp := (mem_filter.mp (mem_sigma.mp h).2).2.1.pos
    simp only [Sigma.mk.injEq,heq_eq_eq] at he
    obtain ⟨h1,rfl⟩ := he
    rw [Nat.eq_of_mul_eq_mul_right hp h1]

/-- Each missing divisor is charged to the layer left after removing its smallest prime entirely. -/
lemma rim_count (hD : Closed g D) (hg : 0 < g) : #(rim D) ≤ ∑ b ∈ D.erase 1, rho g b := by
  have hpos : ∀ b ∈ D, 0 < b := fun b hb ↦ Nat.pos_of_mem_divisors (hD.sub hb)
  have hlcm : D.lcm id ∣ g := Finset.lcm_dvd fun b hb ↦ Nat.dvd_of_mem_divisors (hD.sub hb)
  have h1D : 1 ∈ D := by
    obtain ⟨p,hp,_⟩ := hD.two
    exact hD.down p hp 1 (one_dvd p)
  have hsplit : ∀ d : ℕ, d.minFac^d.factorization d.minFac*(d/d.minFac^d.factorization d.minFac) = d :=
    fun d ↦ Nat.ordProj_mul_ordCompl_eq_self d _
  unfold rho
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun d ↦ ⟨d/d.minFac^d.factorization d.minFac,d.minFac⟩) ?_ ?_
  · intro d hd
    obtain ⟨hd,hn,ha⟩ := mem_filter.mp hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdl := Nat.dvd_of_mem_divisors hd
    have hd1 : d ≠ 1 := fun h ↦ hn (h ▸ h1D)
    have hp := Nat.minFac_prime hd1
    have hj := hp.factorization_pos_of_dvd hd0.ne' (Nat.minFac_dvd d)
    have hnd := Nat.not_dvd_ordCompl hp hd0.ne'
    have hb1 : d/d.minFac^d.factorization d.minFac ≠ 1 := fun h ↦ by
      have h2 := hsplit d
      rw [h,Nat.mul_one] at h2
      obtain ⟨c,hc,h3⟩ := pow_lcm hp hj hpos (h2.symm ▸ hdl)
      exact hn (hD.down c hc d (h2 ▸ h3))
    have hbd := Nat.ordCompl_dvd d d.minFac
    have hbD := ha _ (Nat.mem_properDivisors.mpr ⟨hbd,lt_of_le_of_ne (Nat.le_of_dvd hd0 hbd)
      fun h ↦ hnd (by rw [h]; exact Nat.minFac_dvd d)⟩)
    refine mem_sigma.mpr ⟨mem_erase.mpr ⟨hb1,hbD⟩,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.minFac_dvd d).trans (hdl.trans hlcm),hg.ne'⟩,?_⟩⟩
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd (Nat.minFac_prime hb1).two_le
      ((Nat.minFac_dvd _).trans hbd)) fun h ↦ hnd ((dvd_of_eq h).trans (Nat.minFac_dvd _))
  · intro d hd e he h
    simp only [Sigma.mk.injEq,heq_eq_eq] at h
    obtain ⟨h1,h2⟩ := h
    have h3 := hsplit d
    have h4 := hsplit e
    have key : ∀ a ∈ rim D, ∀ c ∈ rim D, a ∣ c → a = c := fun a ha c hc hac ↦ by
      by_contra hne
      exact (mem_filter.mp ha).2.1 ((mem_filter.mp hc).2.2 a (Nat.mem_properDivisors.mpr
        ⟨hac,lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_mem_divisors (mem_filter.mp hc).1) hac) hne⟩))
    rcases le_total (d.factorization d.minFac) (e.factorization e.minFac) with hl|hl
    · refine key d hd e he ?_
      rw [← h3,← h4,h1,h2]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow _ (h2 ▸ hl)) _
    · refine (key e he d hd ?_).symm
      rw [← h3,← h4,h1,h2]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow _ (h2 ▸ hl)) _

lemma pair_runs (x g : ℕ) : Check.runs x g (1+1) = {x,x+g} := by
  ext z
  rw [mem_runs,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,hj,rfl⟩
    interval_cases j <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨1,by omega,by simp⟩

lemma farKeep_le {P A : Row} (hP : P ⊆ S) (hA : A ⊆ P) (hG : Good P) : farKeep S A ≤ #(S \ P) :=
  Nat.sInf_le ⟨P,hP,hA,hG,le_refl _⟩

/-- Sum over layers: what does not fit in `φ` is `H_q(g)`. -/
lemma rough_sum (hq : q ≠ 1) (hD : D ⊆ g.divisors) :
    q*∑ b ∈ D.erase 1, rho g b + 2*q*∑ b ∈ D.erase 1, eta g b ≤
      ∑ b ∈ D.erase 1, b.totient + rough q g := by
  rw [rough,ite_eq_right hq,mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans ?_ (Nat.add_le_add_left (sum_le_sum_of_subset (erase_subset_erase 1 hD)) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ ↦ ?_
  have : q*(rho g b+2*eta g b) = q*rho g b+2*q*eta g b := by ring
  omega

/-- **eq:rough.** -/
theorem aspera : Aspera := by
  intro n x y q C hxy hf hne hr
  obtain ⟨g,rfl⟩ : ∃ g, y = x+g := ⟨y-x,by omega⟩
  have hg : 0 < g := by omega
  rw [Nat.add_sub_cancel_left]
  have hA : ∀ S ∈ C, ({x,x+g} : Row) ⊆ S := fun S hS ↦
    insert_subset (hr S hS).1 (singleton_subset_iff.mpr (hr S hS).2)
  have hc2 : #({x,x+g} : Row) = 2 := card_pair (by omega)
  obtain ⟨S₁,hS₁⟩ := hne
  have hU2 : #(C.biUnion id \ {x,x+g}) + 2 = #(C.biUnion id) := by
    rw [← hc2]
    exact card_sdiff_add_card_eq_card fun z hz ↦ mem_biUnion.mpr ⟨S₁,hS₁,hA S₁ hS₁ hz⟩
  by_cases hq : q = 1
  · -- At weight one, Wu's bound.
    subst hq
    have h1 : ∑ S ∈ C, min 1 (farKeep S {x,x+g}) ≤ #(C.filter (¬ Good ·)) := by
      rw [card_filter]
      refine sum_le_sum fun S hS ↦ ?_
      split_ifs with h
      · have := farKeep_le (Subset.refl S) (hA S hS) h
        rw [sdiff_self,bot_eq_empty,card_empty] at this
        omega
      · exact Nat.min_le_left _ _
    have h2 := Wu.sparse (A:={x,x+g}) (legal_sub hf (filter_subset (¬ Good ·) C)) hc2.ge
      (fun S hS ↦ hA S (mem_filter.mp hS).1) (fun S hS he ↦ (mem_filter.mp hS).2 (by
        rw [he,← pair_runs]; exact Diagram.run_good _ hg (by omega))) (fun S hS ↦ (mem_filter.mp hS).2)
    have h3 := card_le_card (sdiff_subset_sdiff (biUnion_subset_biUnion_of_subset_left id
      (filter_subset (¬ Good ·) C)) (Subset.refl ({x,x+g} : Row)))
    omega
  have hcost : ∀ S ∈ C, ∀ P ⊆ S, Check.runs x g (1+1) ⊆ P → Good P →
      min q (farKeep S {x,x+g}) ≤ ∑ z ∈ S \ P, 1 := fun S _ P hP hAP hG ↦ by
    rw [← card_eq_sum_ones]
    exact (Nat.min_le_right _ _).trans (farKeep_le hP (pair_runs x g ▸ hAP) hG)
  rcases grid (ω:=fun _ ↦ 1) (c:=fun S ↦ min q (farKeep S {x,x+g})) (q:=q) hf hg (le_refl 1)
      (fun S hS ↦ pair_runs x g ▸ hA S hS) (fun S _ ↦ Nat.min_le_left _ _) hcost
      (fun _ _ _ _ _ _ _ _ _ _ _ ↦ le_refl 1) with h0|⟨S₀,hS₀,h1⟩|⟨D,hB⟩
  · simp [h0] at hS₁
  · have h2 := hcost S₀ hS₀ _ (pair_runs x g ▸ hA S₀ hS₀) (Subset.refl _)
      (Diagram.run_good _ hg (by omega))
    have h3 := add_sum_erase C (fun S ↦ min q (farKeep S {x,x+g})) hS₀
    rw [← card_eq_sum_ones,pair_runs] at h1 h2
    have h4 : #((C.biUnion id \ S₀) \ {x,x+g}) + #(S₀ \ {x,x+g}) ≤ #(C.biUnion id \ {x,x+g}) := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun z h h' ↦
        (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_sdiff.mp h').1)]
      exact card_le_card (union_subset (sdiff_subset_sdiff sdiff_subset (Subset.refl _))
        (sdiff_subset_sdiff (fun z hz ↦ mem_biUnion.mpr ⟨S₀,hS₀,hz⟩) (Subset.refl _)))
    omega
  · have h1 := hB.prime g.minFac
    have hpos : ∀ b ∈ D, 0 < b := fun b hb ↦ Nat.pos_of_mem_divisors (hB.closed.sub hb)
    have h2 : ∑ u ∈ D, load x g 1 q (C.biUnion id) (fun _ ↦ 1) u*
        #(D.filter fun p ↦ p.Prime ∧ p ≠ g.minFac ∧ u*p ∈ D) ≤ 2*q*∑ b ∈ D.erase 1, eta g b := by
      refine le_trans ?_ (Nat.mul_le_mul_left (2*q) (prime_count hpos g.minFac))
      rw [mul_sum]
      exact sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    have h3 := Nat.mul_le_mul_left q (rim_count hB.closed hg)
    have h4 := rough_sum hq hB.closed.sub
    rw [← card_eq_sum_ones,pair_runs,Nat.one_mul] at h1
    omega

/-- The constant of lem:support is at most `g-1+H_q(g)`. -/
theorem Rq_rough (n q : ℕ) (hg : 0 < g) : Rq n q g+1 ≤ g+rough q g := by
  have h0 := Nat.sum_totient g
  have h1 : 1 ∈ g.divisors := Nat.mem_divisors.mpr ⟨one_dvd g,hg.ne'⟩
  rw [← add_sum_erase _ _ h1,Nat.totient_one] at h0
  have hpos : ∀ b ∈ g.divisors, 0 < b := fun b hb ↦ Nat.pos_of_mem_divisors hb
  by_cases hg1 : g = 1
  · subst hg1
    have h2 : Rq n q 1 ≤ 0 := by
      refine (loss_cover n 1 1 q _).trans (le_of_eq (sum_eq_zero fun u hu ↦ ?_))
      have h3 : cover (Nat.divisors 1) u 0 ≤ 0 := Nat.sInf_le ⟨∅,⟨fun r hr _ _ hn _ _ ↦ ?_,fun r hr hn _ ↦ ?_⟩,rfl⟩
      · rw [Nat.le_zero.mp h3,Nat.mul_zero]
      all_goals
        simp only [Nat.divisors_one,mem_singleton] at hu hr
        exact (hn (hr.trans hu.symm)).elim
    omega
  have hp := Nat.minFac_prime hg1
  have h2 : Rq n q g ≤ 2*q*∑ b ∈ g.divisors.erase 1, eta g b := by
    refine (loss_prime (Nat.mem_divisors.mpr ⟨Nat.minFac_dvd g,hg.ne'⟩) hp).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left (2*q) (prime_count hpos g.minFac))
    rw [mul_sum]
    exact sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  by_cases hq : q = 1
  · subst hq
    have h3 : 2*∑ b ∈ g.divisors.erase 1, eta g b ≤ ∑ b ∈ g.divisors.erase 1, b.totient := by
      rw [mul_sum]
      refine sum_le_sum fun b hb ↦ ?_
      obtain ⟨hb1,hb⟩ := mem_erase.mp hb
      have hb0 := hpos b hb
      have h4 := Wu.capacity (show 1 < b by omega)
      have h5 : eta g b ≤ #(Wu.oddDivisors b) := by
        refine card_le_card fun p hp' ↦ ?_
        obtain ⟨h6,h7⟩ := mem_erase.mp hp'
        refine mem_erase.mpr ⟨fun h8 ↦ h6 ?_,h7⟩
        subst h8
        exact ((Nat.minFac_eq_two_iff g).mpr ((Nat.dvd_of_mem_primeFactors h7).trans
          (Nat.dvd_of_mem_divisors hb))).symm
      omega
    omega
  · have := rough_sum hq (Subset.refl g.divisors)
    omega

end Erdos272.Reja
