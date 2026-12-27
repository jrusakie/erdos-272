import Explora.PlanoBase
import Mathlib.Data.Nat.ChineseRemainder

/- Occupancy inequality and rules used by all the certificates of O'Keefe's
   article (§12 and §17.1, lem:five:occupancy). Only the part about families is here:
   which inequalities the actual rows satisfy. Checking a particular certificate is
   separate arithmetic. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F G K L : Family} {n m b u i j k q d h x y a : ℕ} {R S T A P H : Row}
  {w p : Row → ℕ}

/-- Weighted `f(R)`: the weight of the intrinsic triples of the row. -/
noncomputable def load (w : Row → ℕ) (S : Row) : ℕ := ∑ A ∈ intrinsic S, w A

/-- `u_H`: the weight of the crooked triples of the board whose hull is `H`. -/
noncomputable def hullLoad (n : ℕ) (w : Row → ℕ) (H : Row) : ℕ :=
  ∑ A ∈ (badTriples n).filter fun A ↦ hull A = H, w A

/-- `y_H = 1`: some row contains `H`. -/
def Active (F : Family) (H : Row) : Prop := ∃ S ∈ F, H ⊆ S

lemma load_one (S : Row) : load (fun _ ↦ 1) S = price S := by simp [load,price]

lemma intrinsic_disjoint (hf : IsArithInterSet n F) : (F : Set Row).PairwiseDisjoint intrinsic := by
  intro S hs T ht hne
  apply disjoint_left.mpr
  intro A ha ha'
  obtain ⟨⟨h1,hc⟩,hn⟩ := mem_intrinsic.mp ha
  exact hne (hull_private hf hs ht (card_pos.mp (by omega)) h1
    (mem_intrinsic.mp ha').1.1 hn).symm

/-- The hull of an intrinsic triple is not contained in any row of the family. -/
lemma intrinsic_idle (hf : IsArithInterSet n F) (hs : S ∈ F) (ha : A ∈ intrinsic S) :
    ¬ Active F (hull A) := by
  rintro ⟨T,ht,hu⟩
  obtain ⟨⟨h1,hc⟩,hn⟩ := mem_intrinsic.mp ha
  have he := hull_private hf hs ht (card_pos.mp (by omega)) h1 ((sub_hull A).trans hu) hn
  exact hn (he ▸ hu)

/-- Occupancy: private triples and occupied hulls fit together in the budget. -/
theorem occupancy (hf : IsArithInterSet n F) (w : Row → ℕ) (L : Family) :
    ∑ S ∈ F, load w S + ∑ H ∈ L.filter (Active F), hullLoad n w H ≤ ∑ A ∈ badTriples n, w A := by
  let U := F.biUnion intrinsic
  let V := (badTriples n).filter fun A ↦ hull A ∈ L.filter (Active F)
  have h1 : ∑ S ∈ F, load w S = ∑ A ∈ U, w A := (sum_biUnion (intrinsic_disjoint hf)).symm
  have h2 : ∑ H ∈ L.filter (Active F), hullLoad n w H = ∑ A ∈ V, w A := by
    rw [← sum_fiberwise_of_maps_to (g:=hull) (t:=L.filter (Active F))
      (fun A hA ↦ (mem_filter.mp hA).2)]
    apply sum_congr rfl
    intro H hH
    unfold hullLoad
    congr 1
    ext A
    simp only [mem_filter]
    constructor
    · rintro ⟨h3,rfl⟩
      exact ⟨⟨h3,mem_filter.mp hH⟩,rfl⟩
    · rintro ⟨⟨h3,_⟩,h4⟩
      exact ⟨h3,h4⟩
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨S,hs,hA⟩ := mem_biUnion.mp ha
    exact intrinsic_idle hf hs hA (mem_filter.mp (mem_filter.mp hb).2).2
  rw [h1,h2,← sum_union hd]
  apply sum_le_sum_of_subset
  apply union_subset _ (filter_subset _ _)
  intro A ha
  obtain ⟨S,hs,hA⟩ := mem_biUnion.mp ha
  obtain ⟨⟨h1,hc⟩,_⟩ := mem_intrinsic.mp hA
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h1.trans (board_sub hf _ hs),hc⟩,intrinsic_bad hA⟩

/-- lem:five:occupancy, and with it eq:activation: price of a subfamily against the
    budget of triples, the positive gains and the occupied hulls. -/
theorem activation (hf : IsArithInterSet n F) (hG : G ⊆ F) (w p : Row → ℕ) (L : Family) :
    ∑ S ∈ G, p S + ∑ S ∈ F \ G, load w S + ∑ H ∈ L.filter (Active F), hullLoad n w H ≤
      ∑ A ∈ badTriples n, w A + ∑ S ∈ G, (p S - load w S) := by
  have h1 := occupancy hf w L
  have h2 : ∑ S ∈ F, load w S = ∑ S ∈ F \ G, load w S + ∑ S ∈ G, load w S :=
    (sum_sdiff hG).symm
  have h3 : ∑ S ∈ G, p S ≤ ∑ S ∈ G, load w S + ∑ S ∈ G, (p S - load w S) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun S _ ↦ by omega
  omega

/-! ### Incompatibility rules -/

/-- Of a set of pairwise incompatible candidates at most one enters. -/
theorem clique_one (hf : IsArithInterSet n F)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ≠ T → ¬ Good (S ∩ T)) : #(F ∩ K) ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨h1,h2⟩ := mem_inter.mp hs
  obtain ⟨h3,h4⟩ := mem_inter.mp ht
  by_contra hne
  exact hK S h2 T h4 hne (hf.2 h1 h3 hne)

/-- If moreover all of them contain `H`, the entry of any of them forces `H` to be occupied. -/
theorem clique_below (hf : IsArithInterSet n F)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ≠ T → ¬ Good (S ∩ T)) (hH : ∀ S ∈ K, H ⊆ S) :
    #(F ∩ K) ≤ if Active F H then 1 else 0 := by
  split_ifs with ha
  · exact clique_one hf hK
  · rw [Nat.le_zero,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨h1,h2⟩ := mem_inter.mp hs
    exact ha ⟨S,h1,hH S h2⟩

/-- The hull enters the conflict only if the trace of each candidate on it is
    nonempty and crooked. With an empty trace the rule is false. -/
theorem clique_against (hf : IsArithInterSet n F)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ≠ T → ¬ Good (S ∩ T)) (hH : Good H)
    (hc : ∀ S ∈ K, (S ∩ H).Nonempty ∧ ¬ Good (S ∩ H)) :
    #(F ∩ K) + (if Active F H then 1 else 0) ≤ 1 := by
  split_ifs with ha
  · obtain ⟨T,ht,hu⟩ := ha
    have he : F ∩ K = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨h1,h2⟩ := mem_inter.mp hs
      obtain ⟨h3,h4⟩ := hc S h2
      have hne : S ≠ T := by
        rintro rfl
        rw [inter_eq_right.mpr hu] at h4
        exact h4 hH
      have hi : S ∩ H = S ∩ T ∩ H := by
        rw [inter_assoc,inter_eq_right.mpr hu]
      rw [hi] at h3 h4
      exact h4 (Check.meet_good (hf.2 h1 ht hne) hH h3)
    rw [he]
    simp
  · exact clique_one hf hK

/-! ### Choice of a residue -/

lemma gcd_lcm_dvd (a b c : ℕ) : (Nat.lcm a b).gcd c ∣ Nat.lcm (a.gcd c) (b.gcd c) := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simpa using Nat.dvd_lcm_left c (b.gcd c)
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simpa using Nat.dvd_lcm_right (a.gcd c) c
  rcases Nat.eq_zero_or_pos c with rfl|hc
  · simp
  have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  have h1 : a.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_left _ ha).ne'
  have h2 : b.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_left _ hb).ne'
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right _ hc).ne'
    (Nat.lcm_ne_zero h1 h2)).mp
  rw [Nat.factorization_gcd hl hc.ne',Nat.factorization_lcm ha.ne' hb.ne',
    Nat.factorization_lcm h1 h2,Nat.factorization_gcd ha.ne' hc.ne',
    Nat.factorization_gcd hb.ne' hc.ne']
  intro p
  simp only [Finsupp.sup_apply,Finsupp.inf_apply]
  omega

/-- Pairwise compatible congruences have a common solution, without coprime moduli. -/
theorem residues (s : Finset ℕ) (r e : ℕ → ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, r i ≡ r j [MOD (e i).gcd (e j)]) :
    ∃ c, ∀ i ∈ s, c ≡ r i [MOD e i] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert k s hk ih =>
    obtain ⟨c,hc'⟩ := ih fun i hi j hj ↦ hc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hg : c ≡ r k [MOD (s.lcm e).gcd (e k)] := by
      rw [Nat.modEq_iff_dvd]
      have hd : ∀ i ∈ s, (((e i).gcd (e k) : ℕ) : ℤ) ∣ (r k : ℤ)-c := by
        intro i hi
        rw [← Nat.modEq_iff_dvd]
        exact ((hc' i hi).of_dvd (Nat.gcd_dvd_left _ _)).trans
          (hc i (mem_insert_of_mem hi) k (mem_insert_self _ _))
      have hl : (s.lcm e).gcd (e k) ∣ s.lcm fun i ↦ (e i).gcd (e k) := by
        clear hc hc' hd ih
        induction s using Finset.induction_on with
        | empty => simp
        | insert t s ht ih =>
          rw [Finset.lcm_insert,Finset.lcm_insert]
          exact (gcd_lcm_dvd (e t) (s.lcm e) (e k)).trans
            (lcm_dvd_lcm dvd_rfl (ih (fun h ↦ hk (mem_insert_of_mem h))))
      apply (Int.natCast_dvd_natCast.mpr hl).trans
      rw [Int.natCast_dvd]
      apply Finset.lcm_dvd
      intro i hi
      exact Int.natCast_dvd.mp (hd i hi)
    let z := Nat.chineseRemainder' hg
    refine ⟨z.1,fun i hi ↦ ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact z.2.2
    · exact (z.2.1.of_dvd (Finset.dvd_lcm hi)).trans (hc' i hi)

end Erdos272.Plano
