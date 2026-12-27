import Explora.RaizCrece

/- The thresholds for every set of up to nine sites, given a closed catalogue. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X C : Finset ℚ} {c d e x y : ℚ} {p n : List ℕ} {rs : List Rule} {r : Rule} {t : Tree}

/-- If a site of `C` is `k` steps away and the site at one step is missing from `C`, some site of `C` is
    a prime number of steps away with the site at one step missing. -/
lemma chain : ∀ (k : ℕ) (d x : ℚ), 1 ≤ k → x = k*d → Reach X d (k:ℤ) → x ∈ C → d ∉ C →
    ∃ (q : ℕ) (e y : ℚ), q.Prime ∧ y = q*e ∧ Reach X e (q:ℤ) ∧ y ∈ C ∧ e ∉ C := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d x hk hx hr hC hd
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hd (by simpa [hx] using hC)
    have hq := Nat.minFac_prime hk1
    obtain ⟨k',hk'⟩ := Nat.minFac_dvd k
    generalize k.minFac = q at hq hk'
    subst hk'
    have hk0 : 1 ≤ k' := Nat.pos_of_mul_pos_left hk
    have hlt : k' < q*k' := lt_mul_left hk0 hq.one_lt
    have hr1 : Reach X ((k':ℚ)*d) (q:ℤ) := by
      intro j hj
      obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat,by omega⟩
      have h1 : i*k' ≤ q*k' := Nat.mul_le_mul_right k' (by omega)
      have h2 := hr ((i*k' : ℕ):ℤ) (by omega)
      convert h2 using 1
      push_cast
      ring
    by_cases h : (k':ℚ)*d ∈ C
    · exact ih k' hlt d _ hk0 rfl (hr.sub (by omega)) h hd
    · exact ⟨q,(k':ℚ)*d,x,hq,by rw [hx]; push_cast; ring,hr1,hC,h⟩

lemma stretch_mirror (c : ℚ) : stretch (-c) (sh n p) = stretch c (sh p n) := by
  rw [← sh_swap,stretch_stretch]
  exact congrArg (stretch · _) (by ring)

/-- A link leaving a closed shape enlarges it. -/
lemma step (hr : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k) (ht : allTree (entry rs t) t = true)
    (h0 : (0:ℚ) ∈ X) (h9 : #X ≤ 9) (hF : Fine rs t p n) (hc : c ≠ 0)
    (hs : stretch c (sh p n) ⊆ X) (hl : Link X x y) (hx : x ∈ stretch c (sh p n)) (hx0 : x ≠ 0)
    (hy : y ∉ stretch c (sh p n)) : Gains rs t X #(sh p n) := by
  obtain ⟨d,k,m,h1,h2,h3,h4⟩ := hl
  wlog hk : 0 < k generalizing d k m
  · have hk0 : k ≠ 0 := by
      rintro rfl
      exact hx0 (by rw [h1]; simp)
    exact this (-d) (-k) (-m) (by rw [h1]; push_cast; ring) (by rw [h2]; push_cast; ring)
      h3.neg h4.neg (by omega)
  have hsw : #(sh n p) = #(sh p n) := by rw [hF.valid.swap.card,hF.valid.card]; omega
  by_cases hd : d ∈ stretch c (sh p n)
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rcases mem_sh.mp hv with rfl|⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
    · exact absurd (by rw [h1]; simp) hx0
    · exact step_unit hr ht h0 h9 hF hc hs hb h4 (h2 ▸ hy)
    · have h5 : c*(-(b:ℚ)) = -c*b := by ring
      simp only [h5] at h2 h4
      rw [← hsw]
      rw [← stretch_mirror] at hs hy
      exact step_unit hr ht h0 h9 hF.swap (neg_ne_zero.mpr hc) hs hb h4 (h2 ▸ hy)
  · obtain ⟨u,rfl⟩ : ∃ u : ℕ, k = u := ⟨k.toNat,by omega⟩
    obtain ⟨q,e,z,h5,h6,h7,h8,h9'⟩ := chain (C:=stretch c (sh p n)) u d x (by omega)
      (by exact_mod_cast h1) h3 hx hd
    obtain ⟨v,hv,h10⟩ := mem_image.mp h8
    have h11 : c*v = q*e := h10.trans h6
    rcases mem_sh.mp hv with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
    · have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast h5.ne_zero
      have : e = 0 := by
        have h12 : (q:ℚ)*e = 0 := by rw [← h11,mul_zero]
        exact (mul_eq_zero.mp h12).resolve_left hq0
      exact absurd (this ▸ (zero_stretch hc).mpr zero_mem_sh) h9'
    · exact step_split hr ht h0 h9 hF hc hs ha h5 h11 h7 h9'
    · rw [← hsw]
      rw [← stretch_mirror] at hs h9'
      exact step_split hr ht h0 h9 hF.swap (neg_ne_zero.mpr hc) hs ha h5
        (by rw [← h11]; ring) h7 h9'

/-- Every nonempty block without the root has a link to the rest. -/
def Conn (X : Finset ℚ) : Prop := ∀ U ⊆ X, (0:ℚ) ∉ U → U.Nonempty →
  (∃ y ∈ X, y ∉ U ∧ y ≠ 0) → ∃ x ∈ U, ∃ y ∈ X, y ∉ U ∧ y ≠ 0 ∧ Link X x y

/-- The thresholds for connected sets of up to nine sites. -/
theorem pays_conn (hr : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k)
    (ht : allTree (entry rs t) t = true) (hroot : known t (mask [1]) (mask []) = true)
    (h0 : (0:ℚ) ∈ X) (h9 : #X ≤ 9) (hne : ∃ x ∈ X, x ≠ 0) (hC : Conn X) :
    ∀ r ∈ rs, Pays r X := by
  have main : ∀ (f : ℕ) (p n : List ℕ) (c : ℚ), Fine rs t p n → c ≠ 0 →
      stretch c (sh p n) ⊆ X → 2 ≤ #(sh p n) → 9 ≤ #(sh p n)+f → ∀ r ∈ rs, Pays r X := by
    intro f
    induction f with
    | zero =>
      intro p n c hF hc hs _ hf r hm
      have h1 : stretch c (sh p n) = X :=
        eq_of_subset_of_card_le hs (by rw [card_stretch hc]; omega)
      rw [← h1,pays_stretch hc]
      exact hF.pays r hm
    | succ f ih =>
      intro p n c hF hc hs h2 hf
      by_cases heq : stretch c (sh p n) = X
      · intro r hm
        rw [← heq,pays_stretch hc]
        exact hF.pays r hm
      have hz : (0:ℚ) ∈ stretch c (sh p n) := (zero_stretch hc).mpr zero_mem_sh
      obtain ⟨y,hy,hyn⟩ := exists_of_ssubset (hs.ssubset_of_ne heq)
      obtain ⟨x,hx,z,_,hz2,hz3,hl⟩ := hC ((stretch c (sh p n)).erase 0)
        ((erase_subset _ _).trans hs) (notMem_erase _ _)
        (card_pos.mp (by rw [card_erase_of_mem hz,card_stretch hc]; omega))
        ⟨y,hy,fun h ↦ hyn (mem_of_mem_erase h),fun h ↦ hyn (h ▸ hz)⟩
      obtain ⟨hx0,hx1⟩ := mem_erase.mp hx
      rcases step hr ht h0 h9 hF hc hs hl hx1 hx0 (fun h ↦ hz2 (mem_erase.mpr ⟨hz3,h⟩)) with
        h3|⟨p',n',c',h3,h4,h5,h6⟩
      · exact h3
      · exact ih p' n' c' h3 h4 h5 (by omega) (by omega)
  obtain ⟨x,hx,hx0⟩ := hne
  have hv : Valid [1] [] := ⟨by simp,by simp,by simp,by simp⟩
  have hs : stretch x (sh [1] []) ⊆ X := sub_of h0 (by simpa using hx) (by simp)
  obtain ⟨p,n,h1,h2|h2⟩ := known_fine hr ht hv hroot
  · exact main 9 p n x h1 hx0 (h2 ▸ hs) (by rw [← h2,hv.card]; simp) (by omega)
  · exact main 9 n p x h1.swap hx0 (h2 ▸ hs) (by rw [← h2,hv.card]; simp) (by omega)

/-! ### Sets with loose blocks -/

lemma mul_low {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) : u+v ≤ u*v+1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
  nlinarith [Nat.zero_le (a*b)]

lemma mul_high {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) : 2*(u+v) ≤ u*v+4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
  nlinarith [Nat.zero_le (a*b)]

/-- Restrictions between size and thresholds used by the proof. -/
def Rule.Fair (r : Rule) : Prop := r.c+2 ≤ r.k ∧ r.t+6 ≤ 2*r.k ∧ r.t ≤ 2*r.c ∧ r.k ≤ 9

lemma Rule.Fair.low (h : r.Fair) : r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨by omega,by omega,by omega⟩

/-- **Small case.** The thresholds hold for every set of up to nine sites. -/
theorem pays_small (hr : ∀ r ∈ rs, r.Fair) (ht : allTree (entry rs t) t = true)
    (hroot : known t (mask [1]) (mask []) = true) (h0 : (0:ℚ) ∈ X) (h9 : #X ≤ 9) :
    ∀ r ∈ rs, Pays r X := by
  have hr' : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k := fun r hm ↦ (hr r hm).low
  -- a set that is not connected has a loose block `U`
  have cut : ∀ {X : Finset ℚ}, (0:ℚ) ∈ X → ¬ Conn X → ∃ U ⊆ X, 1 ≤ #U ∧ #U+2 ≤ #X ∧
      (0:ℚ) ∉ U ∧ ∀ x ∈ U, ∀ y ∈ X, y ∉ U → y ≠ 0 → ¬ Link X x y := by
    intro X h0 hC
    unfold Conn at hC
    push Not at hC
    obtain ⟨U,hU,h1,h2,⟨y,hy,hyU,hy0⟩,h3⟩ := hC
    refine ⟨U,hU,card_pos.mpr h2,?_,h1,h3⟩
    have h4 : insert y (insert 0 U) ⊆ X := insert_subset hy (insert_subset h0 hU)
    have h5 := card_le_card h4
    rw [card_insert_of_notMem (by simp [hyU,hy0]),card_insert_of_notMem h1] at h5
    omega
  have first : ∀ {X : Finset ℚ}, (0:ℚ) ∈ X → #X ≤ 9 → ¬ Line X → ∀ r ∈ rs,
      (#X+1 = r.k → 2*(r.t+2) ≤ 2*r.k+weight r.T X) ∧ (r.k ≤ #X → 2*r.c ≤ weight r.T X) := by
    intro X h0 h9 hl r hm
    by_cases hC : Conn X
    · have hne : ∃ x ∈ X, x ≠ 0 := by
        by_contra h
        push Not at h
        exact hl ⟨0,fun x hx ↦ ⟨0,by simp [h x hx],reach_zero h0 0⟩⟩
      have h1 := pays_conn hr' ht hroot h0 h9 hne hC r hm hl
      exact ⟨h1.1,fun h2 ↦ (h1.2 h2).1⟩
    · obtain ⟨U,hU,h1,h2,h3,h4⟩ := cut h0 hC
      have h5 := weight_cut (T:=r.T) hU h0 h3 h4
      have h6 := mul_low (u:=#U) (v:=#X-1-#U) h1 (by omega)
      obtain ⟨h7,h8,h9,h10⟩ := hr r hm
      exact ⟨fun h11 ↦ by omega,fun h11 ↦ by omega⟩
  intro r hm hl
  obtain ⟨h1,h2⟩ := first h0 h9 hl r hm
  refine ⟨h1,fun hk ↦ ⟨h2 hk,fun hn ↦ ?_⟩⟩
  by_cases hC : Conn X
  · have hne : ∃ x ∈ X, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hl ⟨0,fun x hx ↦ ⟨0,by simp [h x hx],reach_zero h0 0⟩⟩
    exact ((pays_conn hr' ht hroot h0 h9 hne hC r hm hl).2 hk).2 hn
  obtain ⟨U,hU,h3,h4,h5,h6⟩ := cut h0 hC
  obtain ⟨h7,h8,h9',h10⟩ := hr r hm
  -- an isolated site
  have lone : ∀ x ∈ X, x ≠ 0 → (∀ y ∈ X, y ≠ x → y ≠ 0 → ¬ Link X x y) →
      2*r.t ≤ weight r.T X := by
    intro x hx hx0 hx1
    have h11 := weight_cut (T:=r.T) (singleton_subset_iff.mpr hx) h0
      (fun h ↦ hx0 (mem_singleton.mp h).symm) (by
        intro u hu y hy hyu hy0
        obtain rfl := mem_singleton.mp hu
        exact hx1 y hy (fun h ↦ hyu (mem_singleton.mpr h)) hy0)
    rw [sdiff_singleton_eq_erase,card_singleton] at h11
    have h12 : ¬ Line (X.erase x) := fun h ↦ hn ⟨x,hx,hx0,h⟩
    have h13 := card_erase_of_mem hx
    obtain ⟨h14,h15⟩ := first (mem_erase.mpr ⟨hx0.symm,h0⟩) (by omega) h12 r hm
    by_cases h16 : r.k ≤ #(X.erase x)
    · have := h15 h16
      omega
    · have := h14 (by omega)
      omega
  by_cases hu : #U = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hu
    exact lone x (hU (mem_singleton_self x)) (fun h ↦ h5 (mem_singleton.mpr h.symm))
      fun y hy hyx ↦ h6 x (mem_singleton_self x) y hy fun h ↦ hyx (mem_singleton.mp h)
  by_cases hv : #X-1-#U = 1
  · have hU' : U ⊆ X.erase 0 := fun x hx ↦
      mem_erase.mpr ⟨fun h : x = 0 ↦ h5 (h ▸ hx),hU hx⟩
    have h11 : #((X.erase 0) \ U) = 1 := by
      rw [card_sdiff_of_subset hU',card_erase_of_mem h0]
      exact hv
    obtain ⟨x,hx⟩ := card_eq_one.mp h11
    have hx' : x ∈ (X.erase 0) \ U := hx ▸ mem_singleton_self x
    obtain ⟨h12,h13⟩ := mem_sdiff.mp hx'
    obtain ⟨h14,h15⟩ := mem_erase.mp h12
    refine lone x h15 h14 fun y hy hyx hy0 hl' ↦ ?_
    have h16 : y ∈ U := by
      by_contra h
      have : y ∈ (X.erase 0) \ U := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy0,hy⟩,h⟩
      rw [hx] at this
      exact hyx (mem_singleton.mp this)
    exact h6 y h16 x h15 h13 h14 hl'.symm
  have h11 := weight_cut (T:=r.T) hU h0 h5 h6
  have h12 := mul_high (u:=#U) (v:=#X-1-#U) (by omega) (by omega)
  omega

end Erdos272.Plano.Raiz
