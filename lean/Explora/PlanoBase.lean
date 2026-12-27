import Solution.TwoCovers
import Solution.TollAll
import Solution.BillShape
import Solution.BracketBare

/- Common definitions of the case tree for the Lean treatment of O'Keefe's proof in 21 ≤ n ≤ 299.
   The statements follow D. O'Keefe, A sharp bound for families with arithmetic progression
   intersections, v1 ("the article"), §§2, 3, 4 and 9. Everything that already
   exists in `Solution` is reused under its name: `Omits`, `Through`, `Covers`, `Meets`,
   `Centered`, `crooked`, `Ordinary`, `Stock.lines`, `Intervals.first`, `Intervals.last`,
   `Core.Almost`, `Integral.toll`, `Star.witnessed`, `Scale.faults`, `Scale.unused`.
   The board is `Icc 1 n`; that of the article is `{0,…,n-1}`, shifted by one. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F G : Family} {n m b u i j k q d h x y a : ℕ} {R S T A P : Row}

/-! ### Strict families -/

/-- A counterexample cut down to exactly `B(n)+1` rows. All parameters are
    computed on this family, never on the original one. -/
structure Strict (n : ℕ) (F : Family) : Prop where
  legal : IsArithInterSet n F
  size : #F = erdos_272.answer n + 1

/-- The upper bound at order `n`. -/
def Upper (n : ℕ) : Prop := ∀ F, IsArithInterSet n F → #F ≤ erdos_272.answer n

lemma Strict.lt (h : Strict n F) : erdos_272.answer n < #F := by
  rw [h.size]; exact Nat.lt_succ_self _

lemma Strict.meets (h : Strict n F) (hn : 1 ≤ n) : Meets F := strict_meets hn h.legal h.lt

theorem upper_of_strict (h : ∀ F, ¬ Strict n F) : Upper n := by
  intro F hf
  by_contra! hst
  obtain ⟨G,hg,hc⟩ := exists_subset_card_eq (show erdos_272.answer n + 1 ≤ #F from hst)
  exact h G ⟨legal_sub hf hg,hc⟩

lemma Upper.exact (hn : 1 ≤ n) (h : Upper n) : maxArithInterCard n = erdos_272.answer n :=
  le_antisymm ((max_le_iff _ _).mpr h) (lower_bound n hn)

/-! ### Rows omitting a set, and intersections of short rows -/

/-- Rows disjoint from `A`: the "omitters" of `A` in the article. Note that `r` is defined through
    "not containing the pair", which is a different condition (see `Common`). -/
noncomputable def Skips (F : Family) (A : Row) : Family := F.filter fun S ↦ Disjoint S A

/-- `H_j`: sites common to all rows of size at most `j`; the whole board if there are none. -/
noncomputable def Common (n : ℕ) (F : Family) (j : ℕ) : Row :=
  (Icc 1 n).filter fun x ↦ ∀ S ∈ F, #S ≤ j → x ∈ S

/-- `r`: the first `j` with `|H_j| ≤ 1`. -/
noncomputable def rr (n : ℕ) (F : Family) : ℕ := sInf {j | #(Common n F j) ≤ 1}

/-- `s`: the first `j` with `H_j = ∅`. -/
noncomputable def ss (n : ℕ) (F : Family) : ℕ := sInf {j | Common n F j = ∅}

lemma mem_skips : S ∈ Skips F A ↔ S ∈ F ∧ Disjoint S A := mem_filter

lemma skips_one (F : Family) (h : ℕ) : Skips F {h} = Omits F h := by
  ext S
  simp [Skips,Omits]

lemma covers_iff : Covers F A ↔ Skips F A = ∅ := by
  simp only [Covers,Skips,filter_eq_empty_iff,disjoint_iff_inter_eq_empty,nonempty_iff_ne_empty,ne_eq]

lemma mem_common : x ∈ Common n F j ↔ x ∈ Icc 1 n ∧ ∀ S ∈ F, #S ≤ j → x ∈ S := mem_filter

lemma common_anti (h : i ≤ j) : Common n F j ⊆ Common n F i := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_common.mp hx
  exact mem_common.mpr ⟨h1,fun S hs hc ↦ h2 S hs (hc.trans h)⟩

lemma Strict.none (h : Strict n F) (hn : 1 ≤ n) : Common n F n = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨_,h2⟩ := mem_common.mp hx
  refine h.lt.not_ge (centered_upper hn h.legal (fun S hs ↦ h2 S hs ?_))
  simpa using card_le_card (board_sub h.legal _ hs)

lemma Strict.ss_none (h : Strict n F) (hn : 1 ≤ n) : Common n F (ss n F) = ∅ :=
  Nat.sInf_mem (s:={j | Common n F j = ∅}) ⟨n,h.none hn⟩

lemma Strict.rr_one (h : Strict n F) (hn : 1 ≤ n) : #(Common n F (rr n F)) ≤ 1 :=
  Nat.sInf_mem (s:={j | #(Common n F j) ≤ 1})
    ⟨n,by change #(Common n F n) ≤ 1; rw [h.none hn]; simp⟩

lemma Strict.ss_le (h : Strict n F) (hn : 1 ≤ n) : ss n F ≤ u ↔ Common n F u = ∅ := by
  constructor
  · intro hu
    exact subset_empty.mp ((common_anti hu).trans (h.ss_none hn).subset)
  · exact fun hu ↦ Nat.sInf_le hu

lemma Strict.rr_le (h : Strict n F) (hn : 1 ≤ n) : rr n F ≤ b ↔ #(Common n F b) ≤ 1 := by
  constructor
  · exact fun hu ↦ (card_le_card (common_anti hu)).trans (h.rr_one hn)
  · exact fun hu ↦ Nat.sInf_le hu

lemma Strict.rr_ss (h : Strict n F) (hn : 1 ≤ n) : rr n F ≤ ss n F :=
  (h.rr_le hn).mpr (by rw [h.ss_none hn]; simp)

lemma Strict.ss_board (h : Strict n F) (hn : 1 ≤ n) : ss n F ≤ n := (h.ss_le hn).mpr (h.none hn)

/-- `m ≤ r`: below the minimum size, `H_j` is the whole board. -/
lemma Strict.min_rr (h : Strict n F) (hn : 2 ≤ n) (hm : ∀ S ∈ F, m ≤ #S) : m ≤ rr n F := by
  by_contra! hu
  have he : Common n F (rr n F) = Icc 1 n := by
    apply filter_true_of_mem
    exact fun x _ S hs hc ↦ absurd (hm S hs) (by omega)
  have := h.rr_one (by omega)
  rw [he,Nat.card_Icc] at this
  omega

/-- The rows of size less than `s` share a site, and each site is omitted by some row of
    size at most `s`. -/
lemma Strict.site (h : Strict n F) (hn : 1 ≤ n) (hj : j < ss n F) :
    ∃ x ∈ Icc 1 n, ∀ S ∈ F, #S ≤ j → x ∈ S := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (fun he ↦ hj.not_ge ((h.ss_le hn).mpr he))
  exact ⟨x,mem_common.mp hx⟩

lemma Strict.omitter (h : Strict n F) (hn : 1 ≤ n) (hx : x ∈ Icc 1 n) :
    ∃ S ∈ Omits F x, #S ≤ ss n F := by
  by_contra! hu
  refine notMem_empty x (h.ss_none hn ▸ mem_common.mpr ⟨hx,fun S hs hc ↦ ?_⟩)
  by_contra hh
  exact (hu S (mem_filter.mpr ⟨hs,hh⟩)).not_ge hc

/-- The rows of size less than `r` share two sites. -/
lemma Strict.pair (h : Strict n F) (hn : 1 ≤ n) (hj : j < rr n F) :
    ∃ x ∈ Icc 1 n, ∃ y ∈ Icc 1 n, x ≠ y ∧ ∀ S ∈ F, #S ≤ j → x ∈ S ∧ y ∈ S := by
  have hu : 1 < #(Common n F j) := by
    by_contra! hc
    exact hj.not_ge ((h.rr_le hn).mpr hc)
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hu
  obtain ⟨h1,h2⟩ := mem_common.mp hx
  obtain ⟨h3,h4⟩ := mem_common.mp hy
  exact ⟨x,h1,y,h3,hne,fun S hs hc ↦ ⟨h2 S hs hc,h4 S hs hc⟩⟩

/-! ### Hull, intrinsic triples and distance to a progression -/

/-- `⟨A⟩`: the smallest progression containing the nonempty set `A`. -/
def hull (A : Row) : Row :=
  (Icc (first A) (last A)).filter fun x ↦ A.gcd (fun a ↦ a-first A) ∣ x-first A

lemma mem_hull : x ∈ hull A ↔ (first A ≤ x ∧ x ≤ last A) ∧ A.gcd (fun a ↦ a-first A) ∣ x-first A := by
  simp only [hull,mem_filter,mem_Icc]

lemma sub_hull (A : Row) : A ⊆ hull A := by
  intro x hx
  exact mem_hull.mpr ⟨site_bounds hx,Finset.gcd_dvd hx⟩

/-- Every progression containing `A` contains its hull. -/
lemma hull_min (hp : Good P) (ha : A.Nonempty) (hs : A ⊆ P) : hull A ⊆ P := by
  have h1 := first_mem ha
  obtain ⟨d,hd⟩ := good_paths hp (Subset.refl P) (hs h1)
  have hup : ∀ y ∈ A, ∃ k, first A+d*k=y ∧ ∀ j ≤ k, first A+d*j ∈ P := by
    intro y hy
    have hl := (site_bounds hy).1
    rcases hd y (hs hy) with ⟨k,hk,_⟩|hk
    · refine ⟨0,by omega,fun j hj ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero hj]
      simpa using hs h1
    · exact hk
  have hg : d ∣ A.gcd (fun a ↦ a-first A) := by
    apply Finset.dvd_gcd
    intro y hy
    obtain ⟨k,hk,_⟩ := hup y hy
    exact ⟨k,by omega⟩
  obtain ⟨K,hK,hP⟩ := hup _ (last_mem ha)
  intro x hx
  obtain ⟨⟨hl,hr⟩,hdiv⟩ := mem_hull.mp hx
  obtain ⟨t,ht⟩ := hg.trans hdiv
  rcases Nat.eq_zero_or_pos d with rfl|hpos
  · rw [show x=first A by omega]
    exact hs h1
  · have hle : t ≤ K := Nat.le_of_mul_le_mul_left (show d*t ≤ d*K by omega) hpos
    rw [show x=first A+d*t by omega]
    exact hP t hle

lemma hull_good (ha : A.Nonempty) : Good (hull A) := by
  have h1 := first_mem ha
  have h2 := (site_bounds (last_mem ha)).1
  rcases Nat.eq_zero_or_pos (A.gcd (fun a ↦ a-first A)) with h0|hpos
  · have he : hull A = {first A} := by
      ext x
      rw [mem_hull,h0,mem_singleton,zero_dvd_iff]
      omega
    rw [he]
    exact good_single _
  · have he : hull A = Check.runs (first A) (A.gcd fun a ↦ a-first A)
        ((last A-first A)/(A.gcd fun a ↦ a-first A)+1) := by
      ext x
      rw [mem_hull]
      simp only [Check.runs,mem_image,mem_range,Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨hl,hr⟩,k,hk⟩
        refine ⟨k,(Nat.le_div_iff_mul_le hpos).mpr ?_,by omega⟩
        rw [mul_comm]; omega
      · rintro ⟨k,hk,rfl⟩
        have hm := (Nat.le_div_iff_mul_le hpos).mp hk
        rw [mul_comm] at hm
        exact ⟨⟨by omega,by omega⟩,k,by omega⟩
    rw [he]
    exact Diagram.run_good _ hpos (Nat.succ_pos _)

lemma good_iff_hull (ha : A.Nonempty) : Good A ↔ hull A ⊆ A := by
  constructor
  · exact fun hg ↦ hull_min hg ha (Subset.refl _)
  · intro hs
    rw [Subset.antisymm (sub_hull A) hs]
    exact hull_good ha

/-- First part of lem:private: a subset whose hull is not contained in the row is private. -/
theorem hull_private (hf : IsArithInterSet n F) (hs : S ∈ F) (ht : T ∈ F)
    (ha : A.Nonempty) (hA : A ⊆ S) (hA' : A ⊆ T) (hn : ¬ hull A ⊆ S) : T=S := by
  by_contra hne
  exact hn ((hull_min (hf.2 hs ht (Ne.symm hne)) ha (subset_inter hA hA')).trans inter_subset_left)

/-- A pair is deficient at the root `h` when the hull of the triple is not contained in the row. -/
lemma witnessed_iff (hh : h ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    witnessed h S x y ↔ hull {h,x,y} ⊆ S := by
  have hsub : ({h,x,y} : Row) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hh,hx,hy⟩
  constructor
  · rintro ⟨A,ha,hg,h1,h2,h3⟩
    refine (hull_min hg ⟨h,by simp⟩ ?_).trans ha
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨h1,h2,h3⟩
  · intro hu
    have hc := sub_hull ({h,x,y} : Row)
    exact ⟨_,hu,hull_good ⟨h,by simp⟩,hc (by simp),hc (by simp),hc (by simp)⟩

/-- Intrinsic triples of a row: their hull is not contained in it. -/
noncomputable def intrinsic (S : Row) : Family := (S.powersetCard 3).filter fun A ↦ ¬ hull A ⊆ S

/-- `f(R)`: the number of intrinsic triples. -/
noncomputable def price (S : Row) : ℕ := #(intrinsic S)

lemma mem_intrinsic : A ∈ intrinsic S ↔ (A ⊆ S ∧ #A = 3) ∧ ¬ hull A ⊆ S := by
  rw [intrinsic,mem_filter,mem_powersetCard]

lemma intrinsic_bad (ha : A ∈ intrinsic S) : ¬ Good A := by
  obtain ⟨⟨hs,hc⟩,hn⟩ := mem_intrinsic.mp ha
  exact fun hg ↦ hn (((good_iff_hull (card_pos.mp (by omega))).mp hg).trans hs)

lemma intrinsic_good (hg : Good S) : intrinsic S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨⟨hs,hc⟩,hn⟩ := mem_intrinsic.mp ha
  exact hn (hull_min hg (card_pos.mp (by omega)) hs)

/-- Second part of lem:private: through each site of a crooked row passes an intrinsic
    triple. -/
theorem intrinsic_at (hb : S ⊆ Icc 1 n) (hh : h ∈ S) (hs : 2 ≤ #S) (hn : ¬ Good S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ h ∧ y ≠ h ∧ x ≠ y ∧ ({h,x,y} : Row) ∈ intrinsic S := by
  obtain ⟨⟨x,y⟩,he,_,hw⟩ := Bracket.bad_exists hb hh hs hn
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  obtain ⟨hx0,hx⟩ := mem_erase.mp hx
  obtain ⟨hy0,hy⟩ := mem_erase.mp hy
  refine ⟨x,hx,y,hy,hx0,hy0,hxy.ne,mem_intrinsic.mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hh,hx,hy⟩
  · simp [hx0.symm,hy0.symm,hxy.ne]
  · exact fun ht ↦ hw ((witnessed_iff hh hx hy).mpr ht)

/-- Triples of the board that are not progressions. -/
noncomputable def badTriples (n : ℕ) : Family := ((Icc 1 n).powersetCard 3).filter fun A ↦ ¬ Good A

/-- The intrinsic triples of distinct rows are distinct: `Σ f(R) ≤ D_n`. -/
theorem total_price (hf : IsArithInterSet n F) : ∑ S ∈ F, price S ≤ #(badTriples n) := by
  have hd : (F : Set Row).PairwiseDisjoint intrinsic := by
    intro S hs T ht hne
    apply disjoint_left.mpr
    intro A ha ha'
    obtain ⟨⟨h1,hc⟩,hn⟩ := mem_intrinsic.mp ha
    exact hne (hull_private hf hs ht (card_pos.mp (by omega)) h1
      (mem_intrinsic.mp ha').1.1 hn).symm
  have he : ∑ S ∈ F, price S = #(F.biUnion intrinsic) := (card_biUnion hd).symm
  rw [he]
  apply card_le_card
  intro A ha
  obtain ⟨S,hs,hA⟩ := mem_biUnion.mp ha
  obtain ⟨⟨h1,hc⟩,_⟩ := mem_intrinsic.mp hA
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h1.trans (board_sub hf _ hs),hc⟩,intrinsic_bad hA⟩

/-- `δ(S)`: the least number of sites whose removal from `S` leaves a progression. -/
noncomputable def far (S : Row) : ℕ := sInf {j | Core.Almost S j}

lemma almost_all (hs : S.Nonempty) : Core.Almost S (#S-1) := by
  obtain ⟨x,hx⟩ := hs
  refine ⟨{x},singleton_subset_iff.mpr hx,good_single x,?_⟩
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),card_singleton]

lemma almost_mono (h : Core.Almost S i) (hu : i ≤ j) : Core.Almost S j := by
  obtain ⟨P,h1,h2,h3⟩ := h
  exact ⟨P,h1,h2,h3.trans hu⟩

lemma far_le_iff (hs : S.Nonempty) : far S ≤ j ↔ Core.Almost S j := by
  have hm : Core.Almost S (far S) := Nat.sInf_mem (s:={j | Core.Almost S j}) ⟨_,almost_all hs⟩
  exact ⟨fun h ↦ almost_mono hm h,fun h ↦ Nat.sInf_le h⟩

lemma far_zero (hs : S.Nonempty) : far S = 0 ↔ Good S := by
  rw [← Nat.le_zero,far_le_iff hs]
  constructor
  · rintro ⟨P,h1,h2,h3⟩
    have he : S \ P = ∅ := card_eq_zero.mp (Nat.le_zero.mp h3)
    rwa [Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) h1]
  · exact fun hg ↦ ⟨S,Subset.refl _,hg,by simp⟩

/-- The price `Integral.toll` of `Solution` is `min (q+1) δ` on crooked rows. -/
theorem toll_far (hs : S.Nonempty) (hn : ¬ Good S) (q : ℕ) :
    Integral.toll q S = min (q+1) (far S) := by
  have hp : 1 ≤ far S := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hn ((far_zero hs).mp h))
  have he : (segment q).filter (fun i ↦ ¬ Core.Almost S i) = Icc 1 (min q (far S-1)) := by
    ext i
    simp only [segment,mem_filter,mem_Icc,← far_le_iff hs]
    omega
  unfold Integral.toll
  rw [he,Nat.card_Icc]
  omega

/-- `W_q(C)`: the sum of `min (q, δ)`. Genuine rows contribute nothing. -/
noncomputable def mass (q : ℕ) (F : Family) : ℕ := ∑ S ∈ F, min q (far S)

theorem mass_paid (hm : ∀ S ∈ F, S.Nonempty) (hn : ∀ S ∈ F, ¬ Good S) (q : ℕ) :
    mass (q+1) F = Integral.paid q F :=
  sum_congr rfl fun S hs ↦ (toll_far (hm S hs) (hn S hs) q).symm

/-! ### Counting intervals through a site -/

/-- `S(L,k)`: intervals of length at least `k` through one site of a line of `L` sites. -/
def lineCount (L k : ℕ) : ℕ := ∑ j ∈ Icc k L, min j (L+1-j)

/-- `R(A,D;k)`: pairs `i < A`, `j < D` with `1+i+j ≥ k`. -/
def boxCount (A D k : ℕ) : ℕ := #((range A ×ˢ range D).filter fun p ↦ k ≤ 1+p.1+p.2)

/-- `D₃(n)`: triples in `n` consecutive sites that are not progressions. -/
def badCount (n : ℕ) : ℕ := n.choose 3 - (n-1)^2/4

lemma line_mono {L K : ℕ} (h : L ≤ K) (k : ℕ) : lineCount L k ≤ lineCount K k := by
  apply (sum_le_sum (fun j _ ↦ show min j (L+1-j) ≤ min j (K+1-j) by omega)).trans
  exact sum_le_sum_of_subset (Icc_subset_Icc_right h)

theorem box_line (a b k : ℕ) : boxCount (a+1) (b+1) k ≤ lineCount (a+b+1) k := by
  unfold boxCount lineCount
  rw [card_eq_sum_card_fiberwise (f:=fun p : ℕ × ℕ ↦ 1+p.1+p.2) (t:=Icc k (a+b+1))]
  · apply sum_le_sum
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · rw [filter_eq_empty_iff.mpr (fun p _ ↦ by omega)]
      simp
    have hu : ∀ p ∈ ((range (a+1) ×ˢ range (b+1)).filter fun p ↦ k ≤ 1+p.1+p.2).filter
        (fun p ↦ 1+p.1+p.2=j), p.1 ∈ Icc (j-1-b) (min a (j-1)) := by
      rintro ⟨x,y⟩ hp
      simp only [mem_filter,mem_product,mem_range] at hp
      simp only [mem_Icc]
      omega
    have hc := card_le_card_of_injOn Prod.fst hu (by
      rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
      simp only [coe_filter,Set.mem_ofPred_eq,mem_filter] at hp hq
      change x=z at he
      exact Prod.ext he (by change y=w; omega))
    rw [Nat.card_Icc] at hc
    omega
  · rintro ⟨x,y⟩ hp
    simp only [coe_filter,Set.mem_ofPred_eq,mem_product,mem_range] at hp
    simp only [coe_Icc,Set.mem_Icc]
    omega

/-- lem:stock for an arbitrary pitch and minimum size: `(n-1)/d+1 = ⌈n/d⌉`. -/
theorem pitch_len (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F) (hd : 0 < d)
    (hk : ∀ S ∈ Stock.lines F d, k ≤ #S) :
    #(Stock.lines F d) ≤ lineCount ((n-1)/d+1) k := by
  rcases (Stock.lines F d).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨c,hc,hs⟩ := Stock.common_pitch hd hm h
  obtain ⟨T,ht,hct⟩ := mem_biUnion.mp hc
  have hb := mem_Icc.mp (mem_powerset.mp (hf (mem_filter.mp ht).1) hct)
  let a := (c-1)/d
  let b := (n-c)/d
  have hu : Stock.lines F d ⊆ ((range (a+1) ×ˢ range (b+1)).filter
      fun p ↦ k ≤ 1+p.1+p.2).image (fun t ↦ grid c d t.1 t.2) := by
    intro S hS
    obtain ⟨hl,hr⟩ := mem_filter.mp hS
    obtain ⟨i,j,h1,h2,_,he⟩ := Stock.line_grid hr (mem_powerset.mp (hf hl)) (hs S hS)
    have hia : i ≤ a := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
    have hjb : j ≤ b := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
    have hz : k ≤ i+j+1 := (hk S hS).trans (he ▸ Scale.grid_size c d i j)
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_iff.mpr hia),mem_range.mpr (Nat.lt_succ_iff.mpr hjb)⟩,
      by change k ≤ 1+i+j; omega⟩,he.symm⟩
  have hq : a+b ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have h1 : a*d ≤ c-1 := Nat.div_mul_le_self _ _
    have h2 : b*d ≤ n-c := Nat.div_mul_le_self _ _
    omega
  exact (card_le_card hu).trans (card_image_le.trans ((box_line a b k).trans
    (line_mono (by omega) k)))

/-! ### Replacement (lem:replace) -/

lemma sub_pair (h2 : #A = 2) : ∀ P ⊆ A, P.Nonempty → Good P :=
  fun _ hp hn ↦ good_small hn ((card_le_card hp).trans h2.le)

/-- Valid only for genuine triples: a crooked triple contained in another row meets it
    in the triple itself. -/
lemma sub_triple (h3 : #A = 3) (hg : Good A) : ∀ P ⊆ A, P.Nonempty → Good P := by
  intro P hp hn
  by_cases hc : #P ≤ 2
  · exact good_small hn hc
  · rw [eq_of_subset_of_card_le hp (by omega)]
    exact hg

lemma insert_legal (hf : IsArithInterSet n F) (hA : A ⊆ Icc 1 n)
    (hg : ∀ P ⊆ A, P.Nonempty → Good P) (hc : Covers F A) : IsArithInterSet n (insert A F) := by
  refine ⟨insert_subset (mem_powerset.mpr hA) hf.1,?_⟩
  intro S hs T ht hne
  rcases mem_insert.mp (mem_coe.mp hs) with rfl|hs' <;>
    rcases mem_insert.mp (mem_coe.mp ht) with rfl|ht'
  · exact (hne rfl).elim
  · exact hg _ inter_subset_left (by rw [inter_comm]; exact hc _ ht')
  · exact hg _ inter_subset_right (hc _ hs')
  · exact hf.2 hs' ht' hne

/-- If at most one row omits `A`, then `A` can be inserted keeping the number of rows and also the row
    `R`, which meets it. -/
theorem replace (hs : Strict n F) (hn : 1 ≤ n) (hA : A ⊆ Icc 1 n)
    (hg : ∀ P ⊆ A, P.Nonempty → Good P) (h1 : #(Skips F A) ≤ 1)
    (hR : R ∈ F) (hr : (R ∩ A).Nonempty) :
    ∃ G, Strict n G ∧ A ∈ G ∧ R ∈ G ∧ G ⊆ insert A F := by
  by_cases ha : A ∈ F
  · exact ⟨F,hs,ha,hR,subset_insert _ _⟩
  let K := F \ Skips F A
  have hK : K ⊆ F := sdiff_subset
  have hc : Covers K A := by
    intro S hS
    obtain ⟨h2,h3⟩ := mem_sdiff.mp hS
    by_contra he
    exact h3 (mem_skips.mpr ⟨h2,disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp he)⟩)
  have hl := insert_legal (legal_sub hs.legal hK) hA hg hc
  have hRK : R ∈ K := by
    refine mem_sdiff.mpr ⟨hR,fun h ↦ ?_⟩
    exact hr.ne_empty (disjoint_iff_inter_eq_empty.mp (mem_skips.mp h).2)
  have hsize : erdos_272.answer n + 1 ≤ #(insert A K) := by
    rw [card_insert_of_notMem (fun h ↦ ha (hK h))]
    have := card_sdiff_of_subset (show Skips F A ⊆ F from filter_subset _ _)
    have h2 : #K = #F - #(Skips F A) := this
    have := hs.size
    omega
  have hp : ({A,R} : Family) ⊆ insert A K := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_insert_self _ _,mem_insert_of_mem hRK⟩
  have h2 : #({A,R} : Family) ≤ erdos_272.answer n + 1 := by
    have := card_le_two (a:=A) (b:=R)
    unfold erdos_272.answer
    omega
  obtain ⟨G,h3,h4,h5⟩ := exists_subsuperset_card_eq hp h2 hsize
  exact ⟨G,⟨legal_sub hl h4,h5⟩,h3 (by simp),h3 (by simp),h4.trans (insert_subset_insert _ hK)⟩

/-! ### The three cases, normalized -/

/-- Case U: the family contains a pair, this is its only pair, and every pair meeting it in one site
    is omitted by at least two rows. -/
structure PairCase (n : ℕ) (F : Family) (h x : ℕ) : Prop where
  strict : Strict n F
  hh : h ∈ Icc 1 n
  hx : x ∈ Icc 1 n
  ne : x ≠ h
  mem : ({h,x} : Row) ∈ F
  rest : ∀ S ∈ F, S ≠ {h,x} → 3 ≤ #S
  skip : ∀ A ⊆ Icc 1 n, #A = 2 → A ≠ {h,x} → (A ∩ {h,x}).Nonempty → 2 ≤ #(Skips F A)

/-- Case T: minimum size three, and every pair is omitted by at least two rows. -/
structure TripleCase (n : ℕ) (F : Family) : Prop where
  strict : Strict n F
  three : ∀ S ∈ F, 3 ≤ #S
  short : ∃ S ∈ F, #S = 3
  skip : ∀ A ⊆ Icc 1 n, #A = 2 → 2 ≤ #(Skips F A)

/-- Case L: minimum size at least four; every pair and every genuine triple is omitted by at least
    two rows. -/
structure LargeCase (n : ℕ) (F : Family) : Prop where
  strict : Strict n F
  four : ∀ S ∈ F, 4 ≤ #S
  skip : ∀ A ⊆ Icc 1 n, #A = 2 → 2 ≤ #(Skips F A)
  skip3 : ∀ A ⊆ Icc 1 n, #A = 3 → Good A → 2 ≤ #(Skips F A)

lemma Strict.row (hs : Strict n F) : F.Nonempty := card_pos.mp (by rw [hs.size]; omega)

theorem pair_case (hs : Strict n F) (hn : 1 ≤ n) (hA : A ⊆ Icc 1 n) (h2 : #A = 2)
    (hc : Covers F A) : ∃ G h x, PairCase n G h x := by
  obtain ⟨R,hR⟩ := hs.row
  obtain ⟨G,hG,hAG,_,_⟩ := replace hs hn hA (sub_pair h2)
    (by rw [covers_iff.mp hc]; simp) hR (hc R hR)
  obtain ⟨h,x,hne,rfl⟩ := card_eq_two.mp h2
  refine ⟨G,h,x,hG,hA (by simp),hA (by simp),hne.symm,hAG,?_,?_⟩
  · intro S hS he
    have h1 := strict_minimum hn hG.legal hG.lt S hS
    by_contra! hu
    exact hG.lt.not_ge (two_members_upper hG.legal hS hAG (by omega) h2 he)
  · intro T hT ht he hi
    by_contra! hu
    obtain ⟨H,hH,h3,h4,_⟩ := replace hG hn hT (sub_pair ht) (by omega) hAG
      (by rwa [inter_comm])
    exact hH.lt.not_ge (two_members_upper hH.legal h3 h4 ht h2 he)

/-- Outside case U every pair is omitted by at least two rows. -/
theorem pair_skips (hU : ∀ F h x, ¬ PairCase n F h x) (hs : Strict n F) (hn : 1 ≤ n)
    (hA : A ⊆ Icc 1 n) (h2 : #A = 2) : 2 ≤ #(Skips F A) := by
  by_contra! hu
  have hr : ∃ R ∈ F, (R ∩ A).Nonempty := by
    by_contra! he
    have : Skips F A = F := filter_true_of_mem
      fun S hS ↦ disjoint_iff_inter_eq_empty.mpr (he S hS)
    rw [this,hs.size] at hu
    unfold erdos_272.answer at hu
    omega
  obtain ⟨R,hR,hr⟩ := hr
  obtain ⟨G,hG,h3,_,_⟩ := replace hs hn hA (sub_pair h2) (by omega) hR hr
  obtain ⟨H,h,x,hH⟩ := pair_case hG hn hA h2 (fun S hS ↦ hG.meets hn S hS A h3)
  exact hU H h x hH

theorem three_rows (hU : ∀ F h x, ¬ PairCase n F h x) (hs : Strict n F) (hn : 1 ≤ n) :
    ∀ S ∈ F, 3 ≤ #S := by
  intro S hS
  have h1 := strict_minimum hn hs.legal hs.lt S hS
  by_contra! hu
  obtain ⟨H,h,x,hH⟩ := pair_case hs hn (board_sub hs.legal _ hS) (by omega)
    (fun T hT ↦ hs.meets hn T hT S hS)
  exact hU H h x hH

theorem triple_case (hU : ∀ F h x, ¬ PairCase n F h x) (hs : Strict n F) (hn : 1 ≤ n)
    (h3 : ∃ S ∈ F, #S = 3) : TripleCase n F :=
  ⟨hs,three_rows hU hs hn,h3,fun _ hA h2 ↦ pair_skips hU hs hn hA h2⟩

theorem large_case (hU : ∀ F h x, ¬ PairCase n F h x) (hT : ∀ F, ¬ TripleCase n F)
    (hs : Strict n F) (hn : 1 ≤ n) : LargeCase n F := by
  refine ⟨hs,?_,fun _ hA h2 ↦ pair_skips hU hs hn hA h2,?_⟩
  · intro S hS
    have h1 := three_rows hU hs hn S hS
    by_contra! hu
    exact hT F (triple_case hU hs hn ⟨S,hS,by omega⟩)
  · intro A hA h3 hg
    by_contra! hu
    have hr : ∃ R ∈ F, (R ∩ A).Nonempty := by
      by_contra! he
      have : Skips F A = F := filter_true_of_mem
        fun S hS ↦ disjoint_iff_inter_eq_empty.mpr (he S hS)
      rw [this,hs.size] at hu
      unfold erdos_272.answer at hu
      omega
    obtain ⟨R,hR,hr⟩ := hr
    obtain ⟨G,hG,h4,_,_⟩ := replace hs hn hA (sub_triple h3 hg) (by omega) hR hr
    exact hT G (triple_case hU hG hn ⟨A,h4,h3⟩)

/-- Reduction to the three cases, with their strongest hypotheses. -/
theorem upper_of_cases (hn : 1 ≤ n) (hU : ∀ F h x, ¬ PairCase n F h x)
    (hT : ∀ F, ¬ TripleCase n F) (hL : ∀ F, ¬ LargeCase n F) : Upper n :=
  upper_of_strict fun F hF ↦ hL F (large_case hU hT hF hn)

/-- In case U the short rows can share only sites of the pair. -/
lemma PairCase.common (c : PairCase n F h x) : Common n F 3 ⊆ {h,x} := by
  intro z hz
  exact (mem_common.mp hz).2 _ c.mem ((card_le_two).trans (by decide))

/-! ### The leaves of the tree from 21 to 299 -/

/-- Everything that has to be proved in order to close 21 ≤ n ≤ 299. Each field is a leaf of the
    tree and carries the label of the statement of the article that closes it. -/
structure Hojas : Prop where
  /-- §14, orders 21–27: lem:three:shortpair, pairs:triangle and pairs:both. -/
  u_corto : ∀ n F h x, 21 ≤ n → n ≤ 27 → PairCase n F h x → False
  /-- §14.4, pairs:empty. -/
  u_vacio : ∀ n F h x, 28 ≤ n → n ≤ 299 → PairCase n F h x → Common n F 3 = ∅ → False
  /-- §14.6, pairs:one. -/
  u_uno : ∀ n F h x, 28 ≤ n → n ≤ 51 → PairCase n F h x → #(Common n F 3) = 1 → False
  /-- §14.5, pairs:both. -/
  u_dos : ∀ n F h x, 28 ≤ n → n ≤ 299 → PairCase n F h x → #(Common n F 3) = 2 → False
  /-- §19.1, three:center, with two rows omitting each pair. -/
  centro_corto : ∀ n F h, 28 ≤ n → n ≤ 51 → Strict n F → Common n F 3 = {h} →
    (∀ A ⊆ Icc 1 n, #A = 2 → 2 ≤ #(Skips F A)) → False
  /-- §19.1, three:center, without using case U. -/
  centro_largo : ∀ n F h, 52 ≤ n → n ≤ 299 → Strict n F → Common n F 3 = {h} → False
  /-- §18, twenties:bound with minimum size three. -/
  t_corto : ∀ n F, 21 ≤ n → n ≤ 27 → TripleCase n F → False
  /-- §19.3, three:none. -/
  t_vacio : ∀ n F, 28 ≤ n → n ≤ 299 → TripleCase n F → Common n F 3 = ∅ → False
  /-- §19.4, three:broad; from 106 on, three:range suffices. -/
  t_ancho : ∀ n F, 28 ≤ n → n ≤ 299 → TripleCase n F → 2 ≤ #(Common n F 3) → False
  /-- §18, twenties:bound with minimum size four or more. -/
  l_corto : ∀ n F, 21 ≤ n → n ≤ 27 → LargeCase n F → False
  /-- §21, four:bound. -/
  l_cuatro : ∀ n F, 28 ≤ n → n ≤ 79 → LargeCase n F → (∃ S ∈ F, #S = 4) → False
  /-- §17, five:bound (1). -/
  l_cinco : ∀ n F, 28 ≤ n → n ≤ 36 → LargeCase n F → (∀ S ∈ F, 5 ≤ #S) → False
  /-- §17, five:bound (2). -/
  l_cinco_medio : ∀ n F, 37 ≤ n → n ≤ 79 → LargeCase n F → (∀ S ∈ F, 5 ≤ #S) →
    (∃ S ∈ F, #S = 5) → False
  /-- §20, six:bound. -/
  l_seis : ∀ n F, 37 ≤ n → n ≤ 79 → LargeCase n F → (∀ S ∈ F, 6 ≤ #S) → False
  /-- §22, large:bound. -/
  l_grande : ∀ n F, 80 ≤ n → n ≤ 299 → LargeCase n F → False

/-- The tree is exhaustive: the fifteen leaves close the whole range. -/
theorem tramo (H : Hojas) (h1 : 21 ≤ n) (h2 : n ≤ 299) : Upper n := by
  have hU : ∀ F h x, ¬ PairCase n F h x := by
    intro F h x c
    by_cases h27 : n ≤ 27
    · exact H.u_corto n F h x h1 h27 c
    have hc : #(Common n F 3) ≤ 2 := (card_le_card c.common).trans card_le_two
    rcases (show #(Common n F 3) = 0 ∨ #(Common n F 3) = 1 ∨ #(Common n F 3) = 2 by omega)
      with h0|h0|h0
    · exact H.u_vacio n F h x (by omega) h2 c (card_eq_zero.mp h0)
    · by_cases h51 : n ≤ 51
      · exact H.u_uno n F h x (by omega) h51 c h0
      obtain ⟨z,hz⟩ := card_eq_one.mp h0
      exact H.centro_largo n F z (by omega) h2 c.strict hz
    · exact H.u_dos n F h x (by omega) h2 c h0
  have hT : ∀ F, ¬ TripleCase n F := by
    intro F c
    by_cases h27 : n ≤ 27
    · exact H.t_corto n F h1 h27 c
    rcases (show #(Common n F 3) = 0 ∨ #(Common n F 3) = 1 ∨ 2 ≤ #(Common n F 3) by omega)
      with h0|h0|h0
    · exact H.t_vacio n F (by omega) h2 c (card_eq_zero.mp h0)
    · obtain ⟨z,hz⟩ := card_eq_one.mp h0
      by_cases h51 : n ≤ 51
      · exact H.centro_corto n F z (by omega) h51 c.strict hz c.skip
      · exact H.centro_largo n F z (by omega) h2 c.strict hz
    · exact H.t_ancho n F (by omega) h2 c h0
  apply upper_of_cases (by omega) hU hT
  intro F c
  by_cases h27 : n ≤ 27
  · exact H.l_corto n F h1 h27 c
  by_cases h80 : 80 ≤ n
  · exact H.l_grande n F h80 h2 c
  by_cases h4 : ∃ S ∈ F, #S = 4
  · exact H.l_cuatro n F (by omega) (by omega) c h4
  have h5 : ∀ S ∈ F, 5 ≤ #S := by
    intro S hS
    have := c.four S hS
    have : #S ≠ 4 := fun he ↦ h4 ⟨S,hS,he⟩
    omega
  by_cases h36 : n ≤ 36
  · exact H.l_cinco n F (by omega) h36 c h5
  by_cases h5' : ∃ S ∈ F, #S = 5
  · exact H.l_cinco_medio n F (by omega) (by omega) c h5 h5'
  refine H.l_seis n F (by omega) (by omega) c fun S hS ↦ ?_
  have := h5 S hS
  have : #S ≠ 5 := fun he ↦ h5' ⟨S,hS,he⟩
  omega

/-- Given the fifteen leaves, the exact value in the whole range. -/
theorem tramo_exacto (H : Hojas) (h1 : 21 ≤ n) (h2 : n ≤ 299) :
    maxArithInterCard n = erdos_272.answer n := (tramo H h1 h2).exact (by omega)

end Erdos272.Plano
