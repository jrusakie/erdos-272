import Explora.RejaEnunciado

/- lem:selections of D. O'Keefe (grids.tex), without reference to the terminal family: rows `R S` of
   order `r S`, which meet pairwise in runs of pitch `g/gcd`, choose units at sites outside
   their run and outside the span. `ω z` is the capacity of the site `z`; with `ω = 1` this is the ordinary choice. -/
namespace Erdos272.Reja
open Finset Erdos272.Star
open scoped Classical

/-- The hypotheses of lem:selections. -/
structure Choice (x g k q : ℕ) (D : Finset ℕ) (P : Family) (R : Row → Row) (r : Row → ℕ)
    (σ : Row → ℕ → ℕ) (ω : ℕ → ℕ) : Prop where
  down : ∀ b ∈ D, ∀ a, a ∣ b → a ∈ D
  pos : ∀ b ∈ D, 0 < b
  order : ∀ S ∈ P, r S ∈ D
  meet : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → ∀ z ∈ R S ∩ R T, path x (g/Nat.gcd (r S) (r T)) (R S ∩ R T) z
  out : ∀ S ∈ P, ∀ z ∈ R S, σ S z ≠ 0 → (z < x ∨ x+k*g < z) ∧ ¬ path x (g/r S) (R S) z
  cap : ∀ S ∈ P, ∀ z ∈ R S, σ S z ≤ ω z
  total : ∀ S ∈ P, ∑ z ∈ R S, σ S z ≤ q

/-- Sites of `E` outside the span, in the grid of pitch `d` through `x`. -/
def outer (x g k d : ℕ) (E : Row) : Row :=
  E.filter fun z ↦ (z < x ∨ x+k*g < z) ∧ d ∣ Nat.dist x z

variable {x g k q u : ℕ} {D : Finset ℕ} {P : Family} {R : Row → Row} {r : Row → ℕ}
  {σ : Row → ℕ → ℕ} {ω : ℕ → ℕ} {E : Row}

/-- The chosen units, one for each row and site. -/
noncomputable def picks (P : Family) (R : Row → Row) (σ : Row → ℕ → ℕ) : Finset ((_ : Row) × ℕ) :=
  (P.sigma R).filter fun p ↦ σ p.1 p.2 ≠ 0

lemma mem_picks {p : (_ : Row) × ℕ} :
    p ∈ picks P R σ ↔ (p.1 ∈ P ∧ p.2 ∈ R p.1) ∧ σ p.1 p.2 ≠ 0 := by
  rw [picks,mem_filter,mem_sigma]

lemma sum_picks : ∑ S ∈ P, ∑ z ∈ R S, σ S z = ∑ p ∈ picks P R σ, σ p.1 p.2 := by
  rw [picks,sum_filter_ne_zero,sum_sigma]

lemma path_dvd {d z : ℕ} {S : Row} (h : path x d S z) : d ∣ Nat.dist x z := by
  unfold Nat.dist
  rcases h with ⟨j,hj,_⟩|⟨j,hj,_⟩
  · exact ⟨j,by omega⟩
  · exact ⟨j,by omega⟩

/-- If each site is chosen by a single row, the units fit in the capacity of the sites. -/
lemma single_sum (h : Choice x g k q D P R r σ ω) {W : Finset ((_ : Row) × ℕ)}
    (hW : W ⊆ picks P R σ) (hE : ∀ p ∈ W, p.2 ∈ E)
    (hs : ∀ p ∈ W, ∀ t ∈ W, p.2 = t.2 → p.1 = t.1) : ∑ p ∈ W, σ p.1 p.2 ≤ ∑ z ∈ E, ω z := by
  have hinj : Set.InjOn (fun p : (_ : Row) × ℕ ↦ p.2) W := by
    rintro ⟨S,z⟩ hp ⟨T,w⟩ ht (he : z = w)
    have := hs _ hp _ ht he
    subst he
    exact congrArg (fun S ↦ (⟨S,z⟩ : (_ : Row) × ℕ)) this
  calc
    _ ≤ ∑ p ∈ W, ω p.2 := sum_le_sum fun p hp ↦ by
      obtain ⟨⟨h1,h2⟩,_⟩ := mem_picks.mp (hW hp)
      exact h.cap _ h1 _ h2
    _ = ∑ z ∈ W.image fun p ↦ p.2, ω z := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset (image_subset_iff.mpr hE)

/-- If all the choices belong to one row, there are at most `q` units. -/
lemma one_row (h : Choice x g k q D P R r σ ω) {W : Finset ((_ : Row) × ℕ)}
    (hW : W ⊆ picks P R σ) (hs : ∀ p ∈ W, ∀ t ∈ W, p.1 = t.1) : ∑ p ∈ W, σ p.1 p.2 ≤ q := by
  rcases W.eq_empty_or_nonempty with h0|⟨t,ht⟩
  · rw [h0,sum_empty]; exact Nat.zero_le _
  have h1 := (mem_picks.mp (hW ht)).1.1
  refine le_trans ?_ (h.total _ h1)
  have h2 : W ⊆ (R t.1).image fun z ↦ (⟨t.1,z⟩ : (_ : Row) × ℕ) := by
    intro p hp
    have he := hs p hp t ht
    have := (mem_picks.mp (hW hp)).1.2
    exact mem_image.mpr ⟨p.2,he ▸ this,by rw [← he]⟩
  refine (sum_le_sum_of_subset h2).trans (le_of_eq ?_)
  exact sum_image fun a _ b _ he ↦ by simpa using he

/-- If only one row chooses on each side of the span, there are at most `2q` units. -/
lemma bucket (h : Choice x g k q D P R r σ ω) {W : Finset ((_ : Row) × ℕ)}
    (hW : W ⊆ picks P R σ) (hE : ∀ p ∈ W, p.2 ∈ E)
    (hs : ∀ p ∈ W, ∀ t ∈ W, Wu.side x p.2 = Wu.side x t.2 → p.1 = t.1) :
    ∑ p ∈ W, σ p.1 p.2 ≤ min (2*q) (∑ z ∈ E, ω z) := by
  refine le_min ?_ (single_sum h hW hE fun p hp t ht he ↦ hs p hp t ht (by rw [he]))
  have hside : ∀ i, ∑ p ∈ W with Wu.side x p.2 = i, σ p.1 p.2 ≤ q := fun i ↦
    one_row h ((filter_subset _ _).trans hW) fun p hp t ht ↦
      hs p (mem_filter.mp hp).1 t (mem_filter.mp ht).1 ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm)
  have hsplit : W = (W.filter fun p ↦ Wu.side x p.2 = 0) ∪ (W.filter fun p ↦ Wu.side x p.2 = 1) := by
    ext p
    simp only [mem_union,mem_filter,← and_or_left]
    refine ⟨fun hp ↦ ⟨hp,?_⟩,fun hp ↦ hp.1⟩
    unfold Wu.side
    split_ifs <;> simp
  rw [hsplit,Nat.two_mul]
  exact (Nat.le_add_right _ _).trans (sum_union_inter.le.trans (Nat.add_le_add (hside 0) (hside 1)))

/-- Splitting: what is kept, plus one group for each label of `B`. -/
lemma sorted {ι κ : Type*} [DecidableEq κ] {I : Finset ι} {f : ι → ℕ} {kept : ι → Prop}
    [DecidablePred kept] {B : Finset κ} {β : ι → κ} {w : κ → ℕ} (h1 : ∀ p ∈ I, ¬ kept p → β p ∈ B)
    (h2 : ∀ b ∈ B, ∑ p ∈ I with ¬ kept p ∧ β p = b, f p ≤ w b) :
    ∑ p ∈ I, f p ≤ ∑ p ∈ I with kept p, f p + ∑ b ∈ B, w b := by
  rw [← sum_filter_add_sum_filter_not I kept]
  refine Nat.add_le_add_left ?_ _
  rw [← sum_fiberwise_of_maps_to (t:=B) (g:=β) fun p hp ↦ h1 p (mem_filter.mp hp).1 (mem_filter.mp hp).2]
  refine sum_le_sum fun b hb ↦ ?_
  rw [filter_filter]
  exact h2 b hb

/-- The farther of two sites in the same grid and on the same side forces the nearer one. -/
lemma nearer {d z w : ℕ} {S T : Row} (h : path x d S z) (h' : path x d T w)
    (hz : z < x ∨ x+k*g < z) (hw : w < x ∨ x+k*g < w) (he : Wu.side x z = Wu.side x w) :
    z ∈ T ∨ w ∈ S := by
  refine Wu.common_run h h' ?_ ?_ he
  · rintro rfl
    exact hz.elim (lt_irrefl _) fun h ↦ by omega
  · rintro rfl
    exact hw.elim (lt_irrefl _) fun h ↦ by omega

/-- If a row chooses at a site of another row, its order does not divide the order of the other. -/
lemma Choice.strict (h : Choice x g k q D P R r σ ω) {S T : Row} {z : ℕ} (hS : S ∈ P) (hT : T ∈ P)
    (hne : S ≠ T) (hz : z ∈ R S) (hzT : z ∈ R T) (h0 : σ S z ≠ 0) :
    Nat.gcd (r S) (r T) ≠ r S := by
  intro he
  have h1 := h.meet S hS T hT hne z (mem_inter.mpr ⟨hz,hzT⟩)
  rw [he] at h1
  exact (h.out S hS z hz h0).2 (Wu.path_mono h1 inter_subset_left)

/-! ### The two discards of lem:selections -/

/-- What the exterior sites of the grid of order `u` admit, or two whole rows. -/
def load (x g k q : ℕ) (E : Row) (ω : ℕ → ℕ) (u : ℕ) : ℕ :=
  min (2*q) (∑ z ∈ outer x g k (g/u) E, ω z)

/-- **eq:prime-price.** Discard by the valuation at `π`, which may be any number: if it is not
    prime, all the valuations are zero. -/
theorem choice_prime (h : Choice x g k q D P R r σ ω) (π : ℕ)
    (hE : ∀ S ∈ P, ∀ z ∈ R S, σ S z ≠ 0 → z ∈ E) :
    ∑ S ∈ P, ∑ z ∈ R S, σ S z ≤ ∑ z ∈ E, ω z +
      ∑ u ∈ D, load x g k q E ω u*#(D.filter fun p ↦ p.Prime ∧ p ≠ π ∧ u*p ∈ D) := by
  let wit (p : (_ : Row) × ℕ) (T : Row) : Prop :=
    T ∈ P ∧ p.1 ≠ T ∧ p.2 ∈ R T ∧ (r p.1).factorization π ≤ (r T).factorization π
  have h1 : ∀ p ∈ picks P R σ, (∃ T, wit p T) → ∃ b : (_ : ℕ) × ℕ,
      b ∈ D.sigma (fun u ↦ D.filter fun p ↦ p.Prime ∧ p ≠ π ∧ u*p ∈ D) ∧
      b.1*b.2 ∣ r p.1 ∧ b.1.factorization π = (r p.1).factorization π ∧
      (∃ U, path x (g/b.1) (R p.1 ∩ U) p.2) ∧ ∀ T, wit p T → Nat.gcd (r p.1) (r T) ≤ b.1 := by
    rintro ⟨S,z⟩ hp ⟨T0,hT0⟩
    obtain ⟨T,hT,hm⟩ := exists_max_image (P.filter (wit ⟨S,z⟩)) (fun T ↦ Nat.gcd (r S) (r T))
      ⟨T0,mem_filter.mpr ⟨hT0.1,hT0⟩⟩
    obtain ⟨hTP,hne,hzT,hv⟩ := (mem_filter.mp hT).2
    obtain ⟨⟨hS,hz⟩,h0⟩ := mem_picks.mp hp
    have hrS := h.pos _ (h.order S hS)
    have hrT := h.pos _ (h.order T hTP)
    obtain ⟨c,hc⟩ := Nat.gcd_dvd_left (r S) (r T)
    have hu0 := Nat.gcd_pos_of_pos_left (r T) hrS
    have hc1 : c ≠ 1 := by
      rintro rfl
      rw [mul_one] at hc
      exact h.strict hS hTP hne hz hzT h0 hc.symm
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
    have hpr := Nat.minFac_prime hc1
    have hd : Nat.gcd (r S) (r T)*c.minFac ∣ r S := by
      conv_rhs => rw [hc]
      exact Nat.mul_dvd_mul_left _ (Nat.minFac_dvd c)
    have hval : (Nat.gcd (r S) (r T)).factorization π = (r S).factorization π := by
      rw [Nat.factorization_gcd hrS.ne' hrT.ne',Finsupp.inf_apply]
      exact min_eq_left hv
    refine ⟨⟨Nat.gcd (r S) (r T),c.minFac⟩,mem_sigma.mpr ⟨h.down _ (h.order S hS) _
      (Nat.gcd_dvd_left _ _),mem_filter.mpr ⟨h.down _ (h.order S hS) _
        (dvd_trans (dvd_mul_left _ _) hd),hpr,?_,h.down _ (h.order S hS) _ hd⟩⟩,hd,hval,
      ⟨R T,h.meet S hS T hTP hne z (mem_inter.mpr ⟨hz,hzT⟩)⟩,
      fun U hU ↦ hm U (mem_filter.mpr ⟨hU.1,hU⟩)⟩
    intro he
    have h2 := Nat.factorization_mul hu0.ne' hc0
    rw [← hc] at h2
    have h3 := congrArg (fun f ↦ f π) h2
    simp only [Finsupp.add_apply,hval] at h3
    have h4 := hpr.factorization_pos_of_dvd hc0 (Nat.minFac_dvd c)
    simp only at he
    rw [he] at h4
    omega
  choose! β hB hd hval hU hmax using h1
  rw [sum_picks]
  refine (sorted (kept:=fun p ↦ ¬ ∃ T, wit p T) (β:=β) (w:=fun b ↦ load x g k q E ω b.1)
    (fun p hp hk ↦ hB p hp (not_not.mp hk)) fun b _ ↦ ?_).trans (Nat.add_le_add ?_ (le_of_eq ?_))
  · refine bucket h (filter_subset _ _) ?_ ?_
    · intro p hq
      obtain ⟨hp,hk,rfl⟩ := mem_filter.mp hq
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp hp
      obtain ⟨U,h5⟩ := hU p hp (not_not.mp hk)
      exact mem_filter.mpr ⟨hE _ h2 _ h3 h4,(h.out _ h2 _ h3 h4).1,path_dvd h5⟩
    · intro p hq t hq' hs
      obtain ⟨hp,hk,rfl⟩ := mem_filter.mp hq
      obtain ⟨ht,hk',he⟩ := mem_filter.mp hq'
      have hk := not_not.mp hk
      have hk' := not_not.mp hk'
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp hp
      obtain ⟨⟨h2',h3'⟩,h4'⟩ := mem_picks.mp ht
      obtain ⟨U,h5⟩ := hU p hp hk
      obtain ⟨U',h5'⟩ := hU t ht hk'
      have hu0 := h.pos _ (mem_sigma.mp (hB p hp hk)).1
      have hp2 := (mem_filter.mp (mem_sigma.mp (hB p hp hk)).2).2.1.two_le
      have hbig : ¬ Nat.gcd (r p.1) (r t.1) ≤ (β p).1 := fun hh ↦ by
        have h6 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (h.pos _ (h.order _ h2)))
          (Nat.dvd_gcd (hd p hp hk) (he ▸ hd t ht hk'))
        nlinarith only [hh,h6,hu0,hp2]
      by_contra hne
      rw [he] at h5'
      rcases nearer h5 h5' (h.out _ h2 _ h3 h4).1 (h.out _ h2' _ h3' h4').1 hs with h7|h7
      · exact hbig (hmax p hp hk _ ⟨h2',hne,(mem_inter.mp h7).1,
          le_of_eq ((hval p hp hk).symm.trans (he ▸ hval t ht hk'))⟩)
      · have h8 := hmax t ht hk' _ ⟨h2,Ne.symm hne,(mem_inter.mp h7).1,
          le_of_eq ((hval t ht hk').symm.trans (he ▸ hval p hp hk))⟩
        rw [Nat.gcd_comm,he] at h8
        exact hbig h8
  · refine single_sum h (filter_subset _ _) ?_ ?_
    · intro p hp
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp (mem_filter.mp hp).1
      exact hE _ h2 _ h3 h4
    · intro p hp t ht he
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      obtain ⟨ht,hk'⟩ := mem_filter.mp ht
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp hp
      obtain ⟨⟨h2',h3'⟩,h4'⟩ := mem_picks.mp ht
      by_contra hne
      rcases le_total ((r p.1).factorization π) ((r t.1).factorization π) with h5|h5
      · exact hk ⟨t.1,h2',hne,he ▸ h3',h5⟩
      · exact hk' ⟨p.1,h2,Ne.symm hne,he ▸ h3,h5⟩
  · rw [sum_sigma]
    exact sum_congr rfl fun u _ ↦ by simp only [sum_const,smul_eq_mul]; exact Nat.mul_comm _ _

lemma cover_spec (D : Finset ℕ) (u y : ℕ) : ∃ K, Cover D u y K ∧ #K = cover D u y :=
  Nat.sInf_mem (s:={j | ∃ K, Cover D u y K ∧ #K = j})
    ⟨_,D,⟨fun _ hr _ _ _ _ _ ↦ Or.inl hr,fun _ hr _ _ ↦ hr⟩,rfl⟩

/-- **eq:cover-price.** Discard by covers, with a reserved row `R₀` of order `y` whose
    sites are not used either. Without a reservation, `R₀ = ∅` and `y = 0`. -/
theorem choice_cover (h : Choice x g k q D P R r σ ω) {R₀ : Row} {y : ℕ}
    (h0 : ∀ S ∈ P, ∀ z ∈ R S ∩ R₀, path x (g/Nat.gcd (r S) y) (R S ∩ R₀) z)
    (hE : ∀ S ∈ P, ∀ z ∈ R S, σ S z ≠ 0 → z ∈ E) :
    ∑ S ∈ P, ∑ z ∈ R S, σ S z ≤ ∑ z ∈ E \ R₀, ω z +
      ∑ u ∈ D, load x g k q E ω u*cover D u y := by
  choose K hK hKc using fun u ↦ cover_spec D u y
  let lost (p : (_ : Row) × ℕ) (u : ℕ) : Prop :=
    u ∈ D ∧ r p.1 ∈ K u ∧ ∃ U, path x (g/u) (R p.1 ∩ U) p.2
  have h1 : ∀ p ∈ picks P R σ, (∃ u, lost p u) → ∃ u, lost p u := fun _ _ h ↦ h
  choose! β hβ using h1
  rw [sum_picks]
  refine (sorted (B:=D.sigma K) (kept:=fun p ↦ ¬ ∃ u, lost p u) (β:=fun p ↦ ⟨β p,r p.1⟩)
    (w:=fun b ↦ load x g k q E ω b.1) (fun p hp hk ↦ mem_sigma.mpr
      ⟨(hβ p hp (not_not.mp hk)).1,(hβ p hp (not_not.mp hk)).2.1⟩) fun b _ ↦ ?_).trans
    (Nat.add_le_add ?_ (le_of_eq ?_))
  · refine bucket h (filter_subset _ _) ?_ ?_
    · intro p hq
      obtain ⟨hp,hk,rfl⟩ := mem_filter.mp hq
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp hp
      obtain ⟨_,_,U,h5⟩ := hβ p hp (not_not.mp hk)
      exact mem_filter.mpr ⟨hE _ h2 _ h3 h4,(h.out _ h2 _ h3 h4).1,path_dvd h5⟩
    · intro p hq t hq' hs
      obtain ⟨hp,hk,rfl⟩ := mem_filter.mp hq
      obtain ⟨ht,hk',he⟩ := mem_filter.mp hq'
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp hp
      obtain ⟨⟨h2',h3'⟩,h4'⟩ := mem_picks.mp ht
      obtain ⟨_,_,U,h5⟩ := hβ p hp (not_not.mp hk)
      obtain ⟨_,_,U',h5'⟩ := hβ t ht (not_not.mp hk')
      obtain ⟨he1,he2⟩ : β t = β p ∧ r t.1 = r p.1 := by simpa using he
      by_contra hne
      rw [he1] at h5'
      rcases nearer h5 h5' (h.out _ h2 _ h3 h4).1 (h.out _ h2' _ h3' h4').1 hs with h7|h7
      · exact h.strict h2 h2' hne h3 (mem_inter.mp h7).1 h4 (by rw [he2,Nat.gcd_self])
      · exact h.strict h2' h2 (Ne.symm hne) h3' (mem_inter.mp h7).1 h4' (by rw [he2,Nat.gcd_self])
  · refine single_sum h (filter_subset _ _) ?_ ?_
    · intro p hp
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp hp
      refine mem_sdiff.mpr ⟨hE _ h2 _ h3 h4,fun hz ↦ hk ?_⟩
      have h5 := h0 _ h2 _ (mem_inter.mpr ⟨h3,hz⟩)
      have h6 := h.down _ (h.order _ h2) _ (Nat.gcd_dvd_left (r p.1) y)
      refine ⟨_,h6,(hK _).2 _ (h.order _ h2) (fun he ↦ ?_) rfl,_,h5⟩
      rw [← he] at h5
      exact (h.out _ h2 _ h3 h4).2 (Wu.path_mono h5 inter_subset_left)
    · intro p hp t ht he
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      obtain ⟨ht,hk'⟩ := mem_filter.mp ht
      obtain ⟨⟨h2,h3⟩,h4⟩ := mem_picks.mp hp
      obtain ⟨⟨h2',h3'⟩,h4'⟩ := mem_picks.mp ht
      by_contra hne
      have h5 : p.2 ∈ R t.1 := he ▸ h3'
      have h5' : t.2 ∈ R p.1 := he ▸ h3
      have h6 := h.down _ (h.order _ h2) _ (Nat.gcd_dvd_left (r p.1) (r t.1))
      have h7 := h.strict h2 h2' hne h3 h5 h4
      have h7' := h.strict h2' h2 (Ne.symm hne) h3' h5' h4'
      rw [Nat.gcd_comm] at h7'
      rcases (hK _).1 _ (h.order _ h2) _ (h.order _ h2') h7.symm h7'.symm rfl with h8|h8
      · exact hk ⟨_,h6,h8,_,h.meet _ h2 _ h2' hne _ (mem_inter.mpr ⟨h3,h5⟩)⟩
      · have h9 := h.meet _ h2' _ h2 (Ne.symm hne) _ (mem_inter.mpr ⟨h3',h5'⟩)
        rw [Nat.gcd_comm] at h9
        exact hk' ⟨_,h6,h8,_,h9⟩
  · rw [sum_sigma]
    exact sum_congr rfl fun u _ ↦ by simp only [sum_const,smul_eq_mul,hKc]; exact Nat.mul_comm _ _

/-- The floor in eq:room: exterior sites of the grid of order `u`, both sides together. -/
lemma outer_card {n : ℕ} (hg : 0 < g) (hE : E ⊆ Icc 1 n) (hx : 1 ≤ x) (hk : x+k*g ≤ n)
    (hu : u ∣ g) : #(outer x g k (g/u) E) ≤ (n-1-k*g)*u/g := by
  obtain ⟨d,hd⟩ := hu
  rw [Nat.mul_comm] at hd
  subst hd
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hg
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hg
  rw [Nat.mul_div_cancel d hu0,Nat.mul_div_mul_right _ _ hu0]
  have h1 : outer x (d*u) k d E ⊆ ((Icc 1 ((x-1)/d)).image fun i ↦ x-d*i) ∪
      ((Icc 1 ((n-x-k*(d*u))/d)).image fun i ↦ x+k*(d*u)+d*i) := by
    intro z hz
    obtain ⟨hz,ho,i,hi⟩ := mem_filter.mp hz
    have hz1 := mem_Icc.mp (hE hz)
    unfold Nat.dist at hi
    rcases ho with ho|ho
    · refine mem_union_left _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨?_,?_⟩,by omega⟩)
      · by_contra! h0
        rw [Nat.lt_one_iff.mp h0,mul_zero] at hi
        omega
      · rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm]
        omega
    · have h2 : k*(d*u) = d*(k*u) := by ring
      have h3 : k*u < i := Nat.lt_of_mul_lt_mul_left (a:=d) (by omega)
      have h4 : d*(i-k*u) = d*i-d*(k*u) := Nat.mul_sub _ _ _
      refine mem_union_right _ (mem_image.mpr ⟨i-k*u,mem_Icc.mpr ⟨by omega,?_⟩,by omega⟩)
      rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm]
      omega
  refine (card_le_card h1).trans ((card_union_le _ _).trans ((Nat.add_le_add card_image_le
    card_image_le).trans ?_))
  rw [Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (by omega))

end Erdos272.Reja
