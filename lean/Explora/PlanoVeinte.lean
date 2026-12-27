import Explora.PlanoBase
import Solution.Rooted

/- Assembly of the orders 21–27 (D. O'Keefe, §§14, 15, 18 and 19). `Veinte` collects the
   lemmas with the hypotheses actually used by each proof in the article, and the
   theorem `veinte` verifies that they suffice for the three leaves of this range. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F G H : Family} {n m b u i j k q d h x y a t : ℕ} {R S T A K P : Row}

/-- Rows of size exactly `k`. -/
noncomputable def ofSize (F : Family) (k : ℕ) : Family := F.filter fun S ↦ #S = k

/-- Rows of size `k` that omit `x`: `a_x` for `k=4` and `b_x` for `k=5`. -/
noncomputable def missing (F : Family) (k x : ℕ) : Family := F.filter fun S ↦ #S = k ∧ x ∉ S

lemma mem_ofSize : S ∈ ofSize F k ↔ S ∈ F ∧ #S = k := mem_filter

lemma mem_missing : S ∈ missing F k x ↔ S ∈ F ∧ #S = k ∧ x ∉ S := mem_filter

/-- lem:bridge at order `n`: rows of four or more sites, and some site `h` that is omitted by
    some row and all of whose omitters have size at least `t`. Then `a` places are saved. -/
def Puente (n t a : ℕ) : Prop := ∀ (F : Family) (h : ℕ), IsArithInterSet n F →
  (∀ S ∈ F, 4 ≤ #S) → h ∈ Icc 1 n → (Omits F h).Nonempty → (∀ S ∈ Omits F h, t ≤ #S) →
  #F + a ≤ erdos_272.answer n

/-! ### Lemmas for this range -/

/-- Constants of eq:twenties:root. -/
def rootFloor : ℕ → ℕ
  | 23 => 240
  | 24 => 166
  | 25 => 12
  | 26 => 17
  | _ => 30

/-- The lemmas for 21 ≤ n ≤ 27. In those with minimum size four only legality is required:
    they are applied to the family without its triples, which is no longer strict. -/
structure Veinte : Prop where
  /-- pairs:triangle. -/
  triangulo : ∀ n F h x, 21 ≤ n → n ≤ 27 → PairCase n F h x → Common n F 3 = ∅ → False
  /-- lem:three:shortpair. It requires families with two pairs to be excluded beforehand. -/
  par_uno : ∀ n F h x, 21 ≤ n → n ≤ 27 → PairCase n F h x → Common n F 3 = {h} → False
  /-- pairs:both for 21–27. -/
  par_dos : ∀ n F h x, 21 ≤ n → n ≤ 27 → PairCase n F h x → Common n F 3 = {h,x} → False
  /-- lem:teen:centre, only the part on three triples. -/
  centro : ∀ n F, 21 ≤ n → n ≤ 27 → TripleCase n F → ∀ S ∈ ofSize F 3, ∀ T ∈ ofSize F 3,
    ∀ U ∈ ofSize F 3, S ≠ T → S ≠ U → T ≠ U → S ∩ T ∩ U = ∅ → False
  /-- lem:three:shortlinks. It requires case U to be closed at the same order (included in `TripleCase`). -/
  enlaces : ∀ n F h, 21 ≤ n → n ≤ 27 → TripleCase n F → 5 ≤ #(ofSize F 3) →
    Common n F 3 = {h} →
    (n ≤ 23 → ∃ S ∈ ofSize F 3, ∃ T ∈ ofSize F 3, S ≠ T ∧ 2 ≤ #(S ∩ T)) → False
  /-- lem:three:shortstar. -/
  estrella : ∀ n F h x, 21 ≤ n → n ≤ 27 → TripleCase n F → 5 ≤ #(ofSize F 3) → h ≠ x →
    h ∈ Common n F 3 → x ∈ Common n F 3 →
    (n ≤ 22 → (∃ S ∈ Omits F h, #S ≤ 5) ∧ ∃ S ∈ Omits F x, #S ≤ 5) → False
  /-- eq:twenties:light, with minimum size three. -/
  ligera : ∀ n F h D, (n = 21 ∧ D = 2774) ∨ (n = 22 ∧ D = 3149) → IsArithInterSet n F →
    (∀ S ∈ F, 3 ≤ #S) → h ∈ Icc 1 n →
    15*#F ≤ D + 10*#((ofSize F 3).filter fun S ↦ h ∈ S) +
      ∑ S ∈ F with #S ≤ 5 ∧ h ∉ S, (15 - price S)
  /-- eq:twenties:root for 23–26. -/
  raiz : ∀ n F x, 23 ≤ n → n ≤ 26 → IsArithInterSet n F → (∀ S ∈ F, 4 ≤ #S) → x ∈ Icc 1 n →
    rootFloor n + 14*#F ≤ 11*#(missing F 4 x) + 8*#(missing F 5 x) + 14*(erdos_272.answer n+1)
  /-- eq:twenties:root at 27. -/
  raiz_fin : ∀ F x, IsArithInterSet 27 F → (∀ S ∈ F, 4 ≤ #S) → x ∈ Icc 1 27 →
    30 + 14*#F ≤ 14*(#(missing F 4 x) + #(missing F 5 x)) + 14*(erdos_272.answer 27+1)
  /-- lem:repeat:words: rows of five sites, one from each of five disjoint pairs. -/
  palabras : ∀ n F (E : Family), IsArithInterSet n F → #E = 5 → (∀ e ∈ E, #e = 2) →
    (E : Set Row).PairwiseDisjoint id →
    #(F.filter fun S ↦ #S = 5 ∧ ∀ e ∈ E, (S ∩ e).Nonempty) ≤ 10
  /-- lem:twenties:reserve. -/
  reserva : ∀ n F, 21 ≤ n → n ≤ 23 → IsArithInterSet n F → (∀ S ∈ F, 4 ≤ #S) →
    #F + 4 ≤ erdos_272.answer n
  /-- eq:bridge:triple. -/
  puente : Puente 24 8 4 ∧ Puente 25 9 4 ∧ Puente 26 9 4 ∧ Puente 27 9 4
  /-- lem:four:lower (i): `r = 4`, `s ≤ 5`. -/
  menor_i : ∀ n F, 24 ≤ n → n ≤ 27 → IsArithInterSet n F → (∀ S ∈ F, 4 ≤ #S) →
    #(Common n F 4) ≤ 1 → Common n F 5 = ∅ → (n < 27 → 14 ≤ #(ofSize F 4)) →
    #F ≤ erdos_272.answer n
  /-- lem:four:lower (ii) with the first extension of §18.4: without the two upper bounds. -/
  menor_ii : ∀ F, IsArithInterSet 27 F → (∀ S ∈ F, 4 ≤ #S) →
    2 ≤ #(Common 27 F 4) → Common 27 F 5 = ∅ → 2 ≤ #(ofSize F 4) →
    (∀ A, #A = 3 → (∀ S ∈ ofSize F 4, A ⊆ S) →
      ∃ S ∈ ofSize F 5, (S ∩ A).Nonempty ∧ ¬ A ⊆ S) → #F ≤ erdos_272.answer 27
  /-- lem:four:lower (iii) with the second extension of §18.4. The thresholds `r`, `s` are those of
      the family with the triple `T` added; the bound is for the other rows. -/
  menor_iii : ∀ n H T, 24 ≤ n → n ≤ 27 → (∀ S ∈ H, 4 ≤ #S) → #T = 3 →
    IsArithInterSet n (insert T H) → Common n (insert T H) (if n = 24 then 7 else 8) = ∅ →
    (#(Common n (insert T H) 4) ≤ 1 ∨
      25 ≤ n ∧ (15 ≤ #(ofSize H 4) ∨ n = 27) ∧ #(Common n (insert T H) 5) ≤ 1) →
    #H + 4 ≤ erdos_272.answer n
  /-- lem:twenties:commonpair. The pair may be common vacuously (no rows of four sites). -/
  par_comun : ∀ n H K, 24 ≤ n → n ≤ 27 → IsArithInterSet n H → (∀ S ∈ H, 4 ≤ #S) →
    erdos_272.answer n ≤ #H + 3 → K ⊆ Icc 1 n → #K = 2 → (∀ S ∈ ofSize H 4, K ⊆ S) →
    25 ≤ n ∧ (n ≤ 26 → 15 ≤ #(ofSize H 4)) ∧
    (∀ P ⊆ Icc 1 n, #P = 2 → ¬ ∀ S ∈ H, #S ≤ 5 → P ⊆ S) ∧
    (∀ A, #A = 3 → 2 ≤ #(ofSize H 4) → (∀ S ∈ ofSize H 4, A ⊆ S) →
      ∃ S ∈ ofSize H 5, (S ∩ A).Nonempty ∧ ¬ A ⊆ S)
  /-- lem:five:pair for 24–26. -/
  par : ∀ n F, 24 ≤ n → n ≤ 26 → IsArithInterSet n F → (∀ S ∈ F, 4 ≤ #S) →
    #(ofSize F 4) ≤ (if n = 24 then 22 else 19) ∨
      (∃ K ⊆ Icc 1 n, #K = 2 ∧ ∀ S ∈ ofSize F 4, K ⊆ S) → #F ≤ erdos_272.answer n
  /-- prop:five:bound (1), which is also the case `q = 0` of lem:five:pair. -/
  cinco : ∀ n F, 24 ≤ n → n ≤ 27 → IsArithInterSet n F → (∀ S ∈ F, 5 ≤ #S) →
    #F + 1 ≤ erdos_272.answer n

/-! ### Combinatorics of the assembly -/

/-- A centered family of rows with three or more sites leaves `n` places free. -/
lemma centered_long (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hc : ∀ S ∈ F, h ∈ S)
    (h3 : ∀ S ∈ F, 3 ≤ #S) : #F + n ≤ erdos_272.answer n := by
  have hn : 1 ≤ n := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have he : longRows F h = F := filter_true_of_mem fun S hs ↦ ⟨hc S hs,h3 S hs⟩
  have h1 := root_cost hh hf
  have h2 := Star.bonus_count n h (core (longRows F h ∪ spokes (outside n h) h))
  rw [he] at h1 h2
  rw [positive_rounding n hn]
  omega

lemma inter_three {W : Row} {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #(W ∩ {a,b,c}) = (if a ∈ W then 1 else 0) + ((if b ∈ W then 1 else 0) +
      (if c ∈ W then 1 else 0)) := by
  rw [inter_comm,← filter_mem_eq_inter,card_filter,sum_insert (by simp [hab,hac]),
    sum_insert (by simp [hbc]),sum_singleton]

lemma two_inter {K : Family} (h3 : ∀ S ∈ K, #S = 3) (hx : ∀ x, ∃ S ∈ K, x ∉ S)
    (hi : ∀ S ∈ K, ∀ T ∈ K, ∀ U ∈ K, (S ∩ T ∩ U).Nonempty)
    (hs : S ∈ K) (ht : T ∈ K) (hne : S ≠ T) : #(S ∩ T) = 2 := by
  have h0 : #(S ∩ T) ≠ 0 := by
    intro h0
    obtain ⟨z,hz⟩ := hi S hs T ht T ht
    rw [card_eq_zero.mp h0] at hz
    simp at hz
  have h1 : #(S ∩ T) ≠ 1 := by
    intro h1
    obtain ⟨p,hp⟩ := card_eq_one.mp h1
    obtain ⟨U,hU,hn⟩ := hx p
    obtain ⟨z,hz⟩ := hi S hs T ht U hU
    rw [hp] at hz
    obtain ⟨h2,h4⟩ := mem_inter.mp hz
    exact hn (mem_singleton.mp h2 ▸ h4)
  have h2 : #(S ∩ T) ≠ 3 := by
    intro h2
    have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁:=S) (s₂:=T)) (by rw [h2,h3 S hs])
    have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁:=S) (s₂:=T)) (by rw [h2,h3 T ht])
    exact hne (e1.symm.trans e2)
  have := card_le_card (inter_subset_left (s₁:=S) (s₂:=T))
  rw [h3 S hs] at this
  omega

/-- Five triples any three of which have a common site all share a site. For four this is false:
    take the four triples of a set of four sites. -/
lemma five_share {K : Family} (h3 : ∀ S ∈ K, #S = 3) (hc : 5 ≤ #K)
    (hi : ∀ S ∈ K, ∀ T ∈ K, ∀ U ∈ K, (S ∩ T ∩ U).Nonempty) : ∃ x, ∀ S ∈ K, x ∈ S := by
  by_contra! hx
  obtain ⟨S,hs,T,ht,hne⟩ := one_lt_card.mp (show 1 < #K by omega)
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (two_inter h3 hx hi hs ht hne)
  have haS := mem_inter.mp (he ▸ mem_insert_self a {b} : a ∈ S ∩ T)
  have hbS := mem_inter.mp (he ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ S ∩ T)
  have third : ∀ W ∈ K, a ∈ W → b ∈ W → ∃ c, c ≠ a ∧ c ≠ b ∧ W = {a,b,c} := by
    intro W hW h1 h2
    have hd : #(W \ {a,b}) = 1 := by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff,h1,h2]),h3 W hW,card_pair hab]
    obtain ⟨c,hc'⟩ := card_eq_one.mp hd
    have hm := mem_sdiff.mp (hc' ▸ mem_singleton_self c : c ∈ W \ {a,b})
    simp only [mem_insert,mem_singleton,not_or] at hm
    refine ⟨c,hm.2.1,hm.2.2,?_⟩
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨h1,h2,hm.1⟩
    · rw [h3 W hW,card_insert_of_notMem (by simp [hab,Ne.symm hm.2.1]),
        card_pair (Ne.symm hm.2.2)]
  obtain ⟨c,hca,hcb,rfl⟩ := third S hs haS.1 hbS.1
  obtain ⟨d,hda,hdb,rfl⟩ := third T ht haS.2 hbS.2
  have hcd : c ≠ d := fun hh ↦ hne (by rw [hh])
  obtain ⟨U,hU,haU⟩ := hx a
  obtain ⟨V,hV,hbV⟩ := hx b
  have key : ∀ W ∈ K, W ≠ {a,b,c} → W ≠ {a,b,d} →
      (if a ∈ W then 1 else 0) + ((if b ∈ W then 1 else 0) + (if c ∈ W then 1 else 0)) = 2 ∧
      (if a ∈ W then 1 else 0) + ((if b ∈ W then 1 else 0) + (if d ∈ W then 1 else 0)) = 2 := by
    intro W hW h1 h2
    refine ⟨?_,?_⟩
    · rw [← inter_three hab hca.symm hcb.symm]
      exact two_inter h3 hx hi hW hs h1
    · rw [← inter_three hab hda.symm hdb.symm]
      exact two_inter h3 hx hi hW ht h2
  have full : ∀ W ∈ K, ∀ p q r, p ≠ q → p ≠ r → q ≠ r → p ∈ W → q ∈ W → r ∈ W →
      W = {p,q,r} := by
    intro W hW p q r h1 h2 h4 h5 h6 h7
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨h5,h6,h7⟩
    · rw [h3 W hW,card_insert_of_notMem (by simp [h1,h2]),card_pair h4]
  have hU' : U = {b,c,d} := by
    have h1 := key U hU (fun hh ↦ haU (by rw [hh]; simp)) (fun hh ↦ haU (by rw [hh]; simp))
    rw [ite_eq_right haU] at h1
    apply full U hU b c d hcb.symm hdb.symm hcd <;> by_contra hh <;> simp only [hh,ite_false] at h1 <;>
      split_ifs at h1 <;> omega
  have hV' : V = {a,c,d} := by
    have h1 := key V hV (fun hh ↦ hbV (by rw [hh]; simp)) (fun hh ↦ hbV (by rw [hh]; simp))
    rw [ite_eq_right hbV] at h1
    apply full V hV a c d hca.symm hda.symm hcd <;> by_contra hh <;> simp only [hh,ite_false] at h1 <;>
      split_ifs at h1 <;> omega
  have hsub : K ⊆ {{a,b,c},{a,b,d},{b,c,d},{a,c,d}} := by
    intro W hW
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    obtain ⟨h1,h2⟩ := key W hW hn.1 hn.2.1
    have h4 := two_inter h3 hx hi hW hU (by rw [hU']; exact hn.2.2.1)
    have h5 := two_inter h3 hx hi hW hV (by rw [hV']; exact hn.2.2.2)
    rw [hU',inter_three hcb.symm hdb.symm hcd] at h4
    rw [hV',inter_three hca.symm hda.symm hcd] at h5
    omega
  have h4 := (card_le_card hsub).trans card_le_four
  omega

/-- If there are at least two common sites, there is a common pair. -/
lemma pair_below {C : Row} (h : 1 < #C) : ∃ K ⊆ C, #K = 2 :=
  exists_subset_card_eq (Nat.succ_le_of_lt h)

lemma PairCase.symm (c : PairCase n F h x) : PairCase n F x h where
  strict := c.strict
  hh := c.hx
  hx := c.hh
  ne := c.ne.symm
  mem := by rw [pair_comm]; exact c.mem
  rest := by rw [pair_comm]; exact c.rest
  skip := by rw [pair_comm]; exact c.skip

/-- Leaf U for 21–27. -/
theorem Veinte.u_corto (V : Veinte) (h1 : 21 ≤ n) (h2 : n ≤ 27) (c : PairCase n F h x) :
    False := by
  have hc := c.common
  by_cases hh : h ∈ Common n F 3 <;> by_cases hx : x ∈ Common n F 3
  · refine V.par_dos n F h x h1 h2 c (Subset.antisymm hc ?_)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hh,hx⟩
  · refine V.par_uno n F h x h1 h2 c (Subset.antisymm ?_ (singleton_subset_iff.mpr hh))
    intro z hz
    rcases mem_insert.mp (hc hz) with rfl|he
    · simp
    · exact (hx (mem_singleton.mp he ▸ hz)).elim
  · refine V.par_uno n F x h h1 h2 c.symm (Subset.antisymm ?_ (singleton_subset_iff.mpr hx))
    intro z hz
    rcases mem_insert.mp (hc hz) with rfl|he
    · exact (hh hz).elim
    · exact he
  · refine V.triangulo n F h x h1 h2 c (eq_empty_of_forall_notMem fun z hz ↦ ?_)
    rcases mem_insert.mp (hc hz) with rfl|he
    · exact hh hz
    · exact hx (mem_singleton.mp he ▸ hz)

/-- Leaf L for 21–27. -/
theorem Veinte.l_corto (V : Veinte) (h1 : 21 ≤ n) (h2 : n ≤ 27) (c : LargeCase n F) :
    False := by
  have hf := c.strict.legal
  have hs := c.strict.size
  by_cases h23 : n ≤ 23
  · have := V.reserva n F h1 h23 hf c.four
    omega
  have h24 : 24 ≤ n := by omega
  have h5 : Common n F 5 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hb,hz⟩ := mem_common.mp hz
    have e4 : missing F 4 z = ∅ := eq_empty_of_forall_notMem fun S hS ↦ by
      obtain ⟨h3,h4,h5⟩ := mem_missing.mp hS
      exact h5 (hz S h3 (by omega))
    have e5 : missing F 5 z = ∅ := eq_empty_of_forall_notMem fun S hS ↦ by
      obtain ⟨h3,h4,h5⟩ := mem_missing.mp hS
      exact h5 (hz S h3 (by omega))
    by_cases h27 : n = 27
    · subst h27
      have := V.raiz_fin F z hf c.four hb
      rw [e4,e5,hs] at this
      simp only [card_empty] at this
      omega
    · have := V.raiz n F z (by omega) (by omega) hf c.four hb
      rw [e4,e5,hs] at this
      have hr : 0 < rootFloor n := by
        have : n = 24 ∨ n = 25 ∨ n = 26 := by omega
        rcases this with rfl|rfl|rfl <;> decide
      simp only [card_empty] at this
      omega
  have rest : ∀ S ∈ F.filter (fun S ↦ #S ≠ 4), 5 ≤ #S := by
    intro S hS
    obtain ⟨h3,h4⟩ := mem_filter.mp hS
    have := c.four S h3
    omega
  have hsplit : #(ofSize F 4) + #(F.filter fun S ↦ #S ≠ 4) = #F := card_filter_add_card_filter_not _
  have hq : 2 ≤ #(ofSize F 4) := by
    have := V.cinco n _ h24 h2 (legal_sub hf (filter_subset (fun S ↦ #S ≠ 4) F)) rest
    omega
  by_cases h4 : #(Common n F 4) ≤ 1
  · have := V.menor_i n F h24 h2 hf c.four h4 h5 (by
      intro hu
      by_contra! hl
      have := V.par n F h24 (by omega) hf c.four (.inl (by split_ifs <;> omega))
      omega)
    omega
  obtain ⟨K,hK,hK2⟩ := pair_below (not_le.mp h4)
  have hKq : ∀ S ∈ ofSize F 4, K ⊆ S := by
    intro S hS z hz
    obtain ⟨h3,h6⟩ := mem_ofSize.mp hS
    exact (mem_common.mp (hK hz)).2 S h3 h6.le
  have hKb : K ⊆ Icc 1 n := fun z hz ↦ (mem_common.mp (hK hz)).1
  by_cases h27 : n = 27
  · subst h27
    obtain ⟨_,_,_,hd⟩ := V.par_comun 27 F K h24 h2 hf c.four (by omega) hKb hK2 hKq
    have := V.menor_ii F hf c.four (by omega) h5 hq (fun A hA hu ↦ hd A hA hq hu)
    omega
  · have := V.par n F h24 (by omega) hf c.four (.inr ⟨K,hKb,hK2,hKq⟩)
    omega

/-- A strict family of minimum size three has at least five triples. -/
theorem Veinte.five_triples (V : Veinte) (h1 : 21 ≤ n) (h2 : n ≤ 27) (c : TripleCase n F) :
    5 ≤ #(ofSize F 3) := by
  have hf := c.strict.legal
  have hs := c.strict.size
  let H := F.filter fun S ↦ #S ≠ 3
  have hH : H ⊆ F := filter_subset _ _
  have hsplit : #(ofSize F 3) + #H = #F := card_filter_add_card_filter_not _
  have hH4 : ∀ S ∈ H, 4 ≤ #S := by
    intro S hS
    obtain ⟨h3,h4⟩ := mem_filter.mp hS
    have := c.three S h3
    omega
  have hl : IsArithInterSet n H := legal_sub hf hH
  by_contra! ht
  by_cases h23 : n ≤ 23
  · have := V.reserva n H h1 h23 hl hH4
    omega
  have h24 : 24 ≤ n := by omega
  obtain ⟨T,hT,hT3⟩ := c.short
  have homit : ∀ z ∈ Icc 1 n, ∃ S ∈ Omits H z, #S ≤ if n = 24 then 7 else 8 := by
    intro z hz
    have hne : (Omits H z).Nonempty := by
      by_contra! he
      have hc : ∀ S ∈ H, z ∈ S := by
        intro S hS
        by_contra hn
        exact notMem_empty S (he ▸ mem_filter.mpr ⟨hS,hn⟩)
      have := centered_long hz hl hc (fun S hS ↦ (by decide : 3 ≤ 4).trans (hH4 S hS))
      omega
    by_contra! hu
    have hp : #H + 4 ≤ erdos_272.answer n := by
      have : n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · exact V.puente.1 H z hl hH4 hz hne (fun S hS ↦ hu S hS)
      · exact V.puente.2.1 H z hl hH4 hz hne (fun S hS ↦ hu S hS)
      · exact V.puente.2.2.1 H z hl hH4 hz hne (fun S hS ↦ hu S hS)
      · exact V.puente.2.2.2 H z hl hH4 hz hne (fun S hS ↦ hu S hS)
    omega
  have hE : IsArithInterSet n (insert T H) := legal_sub hf (insert_subset hT hH)
  have hsE : Common n (insert T H) (if n = 24 then 7 else 8) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hb,hz⟩ := mem_common.mp hz
    obtain ⟨S,hS,hc⟩ := homit z hb
    obtain ⟨h3,h4⟩ := mem_filter.mp hS
    exact h4 (hz S (mem_insert_of_mem h3) hc)
  have hfin : #H + 4 ≤ erdos_272.answer n := by
    apply V.menor_iii n H T h24 h2 hH4 hT3 hE hsE
    by_cases h4 : #(Common n (insert T H) 4) ≤ 1
    · exact .inl h4
    right
    obtain ⟨K,hK,hK2⟩ := pair_below (not_le.mp h4)
    have hKq : ∀ S ∈ ofSize H 4, K ⊆ S := by
      intro S hS z hz
      obtain ⟨h3,h6⟩ := mem_ofSize.mp hS
      exact (mem_common.mp (hK hz)).2 S (mem_insert_of_mem h3) h6.le
    have hKb : K ⊆ Icc 1 n := fun z hz ↦ (mem_common.mp (hK hz)).1
    obtain ⟨h25,h15,hno,_⟩ := V.par_comun n H K h24 h2 hl hH4 (by omega) hKb hK2 hKq
    refine ⟨h25,?_,?_⟩
    · by_cases h27 : n = 27
      · exact .inr h27
      · exact .inl (h15 (by omega))
    · by_contra! h5
      obtain ⟨P,hP,hP2⟩ := pair_below h5
      refine hno P (fun z hz ↦ (mem_common.mp (hP hz)).1) hP2 (fun S hS hc z hz ↦ ?_)
      exact (mem_common.mp (hP hz)).2 S (mem_insert_of_mem hS) hc
  omega

/-- Triples through a fixed pair. -/
lemma triples_pair (hf : IsArithInterSet n F) (hne : h ≠ x) (hh : h ∈ Icc 1 n) (hx : x ∈ Icc 1 n)
    (hc : ∀ S ∈ ofSize F 3, h ∈ S ∧ x ∈ S) : #(ofSize F 3) ≤ n-2 := by
  have hp : ({h,x} : Row) ⊆ Icc 1 n := by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hh,hx⟩
  have hsub : ∀ S ∈ ofSize F 3, ({h,x} : Row) ⊆ S := by
    intro S hS
    simp only [insert_subset_iff,singleton_subset_iff]
    exact hc S hS
  have hm : ∀ S ∈ ofSize F 3, S \ {h,x} ∈ ((Icc 1 n) \ {h,x}).powersetCard 1 := by
    intro S hS
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (board_sub hf _ (mem_ofSize.mp hS).1) le_rfl,?_⟩
    rw [card_sdiff_of_subset (hsub S hS),(mem_ofSize.mp hS).2,card_pair hne]
  have hcard := card_le_card_of_injOn (fun S : Row ↦ S \ ({h,x} : Row)) hm (by
    intro S hS T hT he
    change S \ ({h,x} : Row) = T \ ({h,x} : Row) at he
    rw [← sdiff_union_of_subset (hsub S hS),he,sdiff_union_of_subset (hsub T hT)])
  rwa [card_powersetCard,Nat.choose_one_right,card_sdiff_of_subset hp,card_pair hne,Nat.card_Icc,
    Nat.add_sub_cancel] at hcard

/-- Leaf T for 21–27. -/
theorem Veinte.t_corto (V : Veinte) (h1 : 21 ≤ n) (h2 : n ≤ 27) (c : TripleCase n F) :
    False := by
  have hf := c.strict.legal
  have hs := c.strict.size
  have hn : 1 ≤ n := by omega
  have ht := V.five_triples h1 h2 c
  have hmeet := c.strict.meets hn
  -- all triples share a site
  obtain ⟨h,hh⟩ : ∃ h, ∀ S ∈ ofSize F 3, h ∈ S := by
    apply five_share (fun S hS ↦ (mem_ofSize.mp hS).2) ht
    intro S hS T hT U hU
    by_contra he
    have he := not_nonempty_iff_eq_empty.mp he
    have m1 := fun X (hX : X ∈ ofSize F 3) Y (hY : Y ∈ ofSize F 3) ↦
      hmeet X (mem_ofSize.mp hX).1 Y (mem_ofSize.mp hY).1
    by_cases e1 : S = T
    · subst e1
      rw [inter_self] at he
      exact (m1 S hS U hU).ne_empty he
    by_cases e2 : S = U
    · subst e2
      rw [inter_right_comm,inter_self] at he
      exact (m1 S hS T hT).ne_empty he
    by_cases e3 : T = U
    · subst e3
      rw [inter_assoc,inter_self] at he
      exact (m1 S hS T hT).ne_empty he
    exact V.centro n F h1 h2 c S hS T hT U hU e1 e2 e3 he
  have hsmall : ∀ S ∈ F, #S ≤ 3 → S ∈ ofSize F 3 := fun S hS hc ↦
    mem_ofSize.mpr ⟨hS,le_antisymm hc (c.three S hS)⟩
  obtain ⟨S₀,hS₀⟩ := card_pos.mp (show 0 < #(ofSize F 3) by omega)
  have hhb : h ∈ Icc 1 n := board_sub hf _ (mem_ofSize.mp hS₀).1 (hh S₀ hS₀)
  have hhC : h ∈ Common n F 3 := mem_common.mpr ⟨hhb,fun S hS hc ↦ hh S (hsmall S hS hc)⟩
  -- values at the two orders that use `ligera`
  have hvals : n ≤ 22 → (n = 21 ∧ erdos_272.answer n = 216) ∨ (n = 22 ∧ erdos_272.answer n = 237) := by
    intro hu
    have : n = 21 ∨ n = 22 := by omega
    rcases this with rfl|rfl
    · exact .inl ⟨rfl,by decide⟩
    · exact .inr ⟨rfl,by decide⟩
  by_cases h2C : ∃ x ∈ Common n F 3, x ≠ h
  · -- a common pair
    obtain ⟨x,hxC,hxh⟩ := h2C
    have hxx : ∀ S ∈ ofSize F 3, x ∈ S := fun S hS ↦
      (mem_common.mp hxC).2 S (mem_ofSize.mp hS).1 (mem_ofSize.mp hS).2.le
    have hxb := (mem_common.mp hxC).1
    have hcount := triples_pair hf hxh.symm hhb hxb (fun S hS ↦ ⟨hh S hS,hxx S hS⟩)
    refine V.estrella n F h x h1 h2 c ht hxh.symm hhC hxC (fun hu ↦ ?_)
    have hom : ∀ z ∈ Icc 1 n, ∃ S ∈ Omits F z, #S ≤ 5 := by
      intro z hz
      by_contra! hno
      have he : (F.filter fun S ↦ #S ≤ 5 ∧ z ∉ S) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro S hS
        obtain ⟨h3,h4,h5⟩ := mem_filter.mp hS
        exact (hno S (mem_filter.mpr ⟨h3,h5⟩)).not_ge h4
      have hle : #((ofSize F 3).filter fun S ↦ z ∈ S) ≤ n-2 :=
        (card_filter_le _ _).trans hcount
      rcases hvals hu with ⟨rfl,hv⟩|⟨rfl,hv⟩
      · have := V.ligera 21 F z 2774 (.inl ⟨rfl,rfl⟩) hf c.three hz
        rw [he,sum_empty] at this
        omega
      · have := V.ligera 22 F z 3149 (.inr ⟨rfl,rfl⟩) hf c.three hz
        rw [he,sum_empty] at this
        omega
    exact ⟨hom h hhb,hom x hxb⟩
  -- only `h` is common
  have hC : Common n F 3 = {h} := by
    refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hhC)
    by_contra hzh
    exact h2C ⟨z,hz,fun he ↦ hzh (mem_singleton.mpr he)⟩
  refine V.enlaces n F h h1 h2 c ht hC (fun hu ↦ ?_)
  by_contra! hmat
  -- matching: disjoint edges
  let e : Row → Row := fun S ↦ S.erase h
  have he2 : ∀ S ∈ ofSize F 3, #(e S) = 2 := by
    intro S hS
    change #(S.erase h) = 2
    rw [card_erase_of_mem (hh S hS),(mem_ofSize.mp hS).2]
  have hinj : Set.InjOn e (ofSize F 3 : Set Row) := by
    intro S hS T hT hE
    change S.erase h = T.erase h at hE
    rw [← insert_erase (hh S hS),hE,insert_erase (hh T hT)]
  have hdis : ∀ S ∈ ofSize F 3, ∀ T ∈ ofSize F 3, S ≠ T → Disjoint (e S) (e T) := by
    intro S hS T hT hne
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨hzh,hzS⟩ := mem_erase.mp hz
    obtain ⟨_,hzT⟩ := mem_erase.mp hz'
    have h3 := hmat S hS T hT hne
    have h4 : ({h,z} : Row) ⊆ S ∩ T := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_inter]
      exact ⟨⟨hh S hS,hh T hT⟩,hzS,hzT⟩
    have := card_le_card h4
    rw [card_pair hzh.symm] at this
    omega
  let E := (ofSize F 3).image e
  have hEcard : #E = #(ofSize F 3) := card_image_of_injOn hinj
  have hEdis : (E : Set Row).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨S,hS,rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨T,hT,rfl⟩ := mem_image.mp (mem_coe.mp hB)
    exact hdis S hS T hT (fun hE ↦ hne (by rw [hE]))
  have hE2 : ∀ A ∈ E, #A = 2 := by
    intro A hA
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
    exact he2 S hS
  have hhalf : 2*#(ofSize F 3) ≤ n-1 := by
    have h3 : #(E.biUnion id) = ∑ A ∈ E, #A := card_biUnion hEdis
    rw [sum_congr rfl hE2,sum_const,smul_eq_mul,hEcard] at h3
    have h4 : E.biUnion id ⊆ (Icc 1 n).erase h := by
      intro z hz
      obtain ⟨A,hA,hzA⟩ := mem_biUnion.mp hz
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
      obtain ⟨h5,h6⟩ := mem_erase.mp hzA
      exact mem_erase.mpr ⟨h5,board_sub hf _ (mem_ofSize.mp hS).1 h6⟩
    have h5 := card_le_card h4
    rw [card_erase_of_mem hhb,Nat.card_Icc] at h5
    omega
  -- a short row omitting `h` meets every edge
  have hit : ∀ R ∈ F, h ∉ R → ∀ A ∈ E, (R ∩ A).Nonempty := by
    intro R hR hn' A hA
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
    obtain ⟨z,hz⟩ := hmeet R hR S (mem_ofSize.mp hS).1
    obtain ⟨h3,h4⟩ := mem_inter.mp hz
    exact ⟨z,mem_inter.mpr ⟨h3,mem_erase.mpr ⟨fun he ↦ hn' (he ▸ h3),h4⟩⟩⟩
  have long : ∀ R ∈ F, h ∉ R → #(ofSize F 3) ≤ #R := by
    intro R hR hn'
    have h3 : #(E.biUnion fun A ↦ R ∩ A) = ∑ A ∈ E, #(R ∩ A) := by
      apply card_biUnion
      intro A hA B hB hne
      exact (hEdis hA hB hne).mono inter_subset_right inter_subset_right
    have h4 : #E ≤ ∑ A ∈ E, #(R ∩ A) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun A hA ↦ card_pos.mpr (hit R hR hn' A hA)
    have h5 : #(E.biUnion fun A ↦ R ∩ A) ≤ #R := by
      apply card_le_card
      intro z hz
      obtain ⟨A,_,hz⟩ := mem_biUnion.mp hz
      exact (mem_inter.mp hz).1
    omega
  have ten : #(F.filter fun S ↦ #S ≤ 5 ∧ h ∉ S) ≤ 10 := by
    by_cases h5 : #(ofSize F 3) = 5
    · refine (card_le_card ?_).trans (V.palabras n F E hf (hEcard.trans h5) hE2 hEdis)
      intro S hS
      obtain ⟨h3,h4,h6⟩ := mem_filter.mp hS
      have := long S h3 h6
      exact mem_filter.mpr ⟨h3,by omega,hit S h3 h6⟩
    · rw [card_eq_zero.mpr]
      · omega
      apply eq_empty_of_forall_notMem
      intro S hS
      obtain ⟨h3,h4,h6⟩ := mem_filter.mp hS
      have := long S h3 h6
      omega
  by_cases h22 : n ≤ 22
  · have hsum : ∑ S ∈ F with #S ≤ 5 ∧ h ∉ S, (15 - price S) ≤ 150 := by
      calc _ ≤ ∑ S ∈ F with #S ≤ 5 ∧ h ∉ S, 15 := sum_le_sum fun S _ ↦ Nat.sub_le _ _
        _ = #(F.filter fun S ↦ #S ≤ 5 ∧ h ∉ S)*15 := by rw [sum_const,smul_eq_mul]
        _ ≤ 150 := by omega
    have hle : #((ofSize F 3).filter fun S ↦ h ∈ S) ≤ #(ofSize F 3) := card_filter_le _ _
    rcases hvals h22 with ⟨rfl,hv⟩|⟨rfl,hv⟩
    · have := V.ligera 21 F h 2774 (.inl ⟨rfl,rfl⟩) hf c.three hhb
      omega
    · have := V.ligera 22 F h 3149 (.inr ⟨rfl,rfl⟩) hf c.three hhb
      omega
  · have h23 : n = 23 := by omega
    subst h23
    let H := F.filter fun S ↦ #S ≠ 3
    have hH : H ⊆ F := filter_subset _ _
    have hsplit : #(ofSize F 3) + #H = #F := card_filter_add_card_filter_not _
    have hH4 : ∀ S ∈ H, 4 ≤ #S := by
      intro S hS
      obtain ⟨h3,h4⟩ := mem_filter.mp hS
      have := c.three S h3
      omega
    have := V.raiz 23 H h (by decide) (by decide) (legal_sub hf hH) hH4 hhb
    have e4 : #(missing H 4 h) = 0 := by
      rw [card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro S hS
      obtain ⟨h3,h4,h6⟩ := mem_missing.mp hS
      have := long S (hH h3) h6
      omega
    have e5 : #(missing H 5 h) ≤ 10 := by
      refine (card_le_card ?_).trans ten
      intro S hS
      obtain ⟨h3,h4,h6⟩ := mem_missing.mp hS
      exact mem_filter.mpr ⟨hH h3,by omega,h6⟩
    have hr : rootFloor 23 = 240 := rfl
    omega

/-- The lemmas for 21–27 suffice for the three short leaves of `Hojas`. -/
theorem veinte (V : Veinte) (h1 : 21 ≤ n) (h2 : n ≤ 27) : Upper n :=
  upper_of_cases (by omega) (fun _ _ _ c ↦ V.u_corto h1 h2 c) (fun _ c ↦ V.t_corto h1 h2 c)
    (fun _ c ↦ V.l_corto h1 h2 c)

end Erdos272.Plano
