import Explora.RaizPeso
import Mathlib.Data.Int.Interval

/- From a row `S` through `h` to the rational set `X = {s-h}`, and back. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X : Finset ℚ} {T : Primas} {c d x y z : ℚ} {A B h : ℕ} {S : Row}

/-! ### Progressions through the root as intervals -/

noncomputable def seg (A B : ℕ) : Finset ℚ := (Icc (-(A:ℤ)) B).image fun i : ℤ ↦ (i:ℚ)

lemma mem_seg : x ∈ seg A B ↔ ∃ i : ℤ, -(A:ℤ) ≤ i ∧ i ≤ B ∧ (i:ℚ) = x := by
  simp [seg,and_assoc]

lemma int_mem_seg {i : ℤ} : (i:ℚ) ∈ seg A B ↔ -(A:ℤ) ≤ i ∧ i ≤ B := by
  rw [mem_seg]
  constructor
  · rintro ⟨j,h1,h2,h3⟩
    obtain rfl : j = i := by exact_mod_cast h3
    exact ⟨h1,h2⟩
  · exact fun h ↦ ⟨i,h.1,h.2,rfl⟩

lemma zero_mem_seg : (0:ℚ) ∈ seg A B := mem_seg.mpr ⟨0,by omega,by omega,by simp⟩

lemma card_seg (A B : ℕ) : #(seg A B) = A+B+1 := by
  unfold seg
  rw [card_image_of_injective _ Int.cast_injective,Int.card_Icc]
  omega

lemma line_of_seg : Line (seg A B) := by
  refine ⟨1,fun x hx ↦ ?_⟩
  obtain ⟨i,h1,h2,rfl⟩ := mem_seg.mp hx
  refine ⟨i,by simp,fun j hj ↦ ?_⟩
  rw [mul_one]
  exact int_mem_seg.mpr (by omega)

lemma stretch_neg_seg : stretch (-1) (seg A B) = seg B A := by
  ext x
  rw [mem_stretch' (by norm_num),mem_seg,mem_seg]
  constructor
  · rintro ⟨i,h1,h2,h3⟩
    exact ⟨-i,by omega,by omega,by push_cast; rw [h3]; ring⟩
  · rintro ⟨i,h1,h2,rfl⟩
    exact ⟨-i,by omega,by omega,by push_cast; ring⟩

/-- A progression through the root is a scaled interval. -/
lemma line_seg (hl : Line X) (h0 : (0:ℚ) ∈ X) : ∃ d : ℚ, d ≠ 0 ∧ ∃ A B : ℕ, X = stretch d (seg A B) := by
  obtain ⟨d,hd⟩ := hl
  by_cases hz : ∀ x ∈ X, x = 0
  · refine ⟨1,one_ne_zero,0,0,?_⟩
    rw [stretch_one]
    ext x
    rw [mem_seg]
    constructor
    · exact fun hx ↦ ⟨0,by omega,by omega,by simp [hz x hx]⟩
    · rintro ⟨i,h1,h2,rfl⟩
      obtain rfl : i = 0 := by omega
      simpa using h0
  push Not at hz
  obtain ⟨w,hw,hw0⟩ := hz
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨k,h1,_⟩ := hd w hw
    exact hw0 (by rw [h1,mul_zero])
  choose! k hk hr using hd
  refine ⟨d,hd0,X.sup fun x ↦ (-k x).toNat,X.sup fun x ↦ (k x).toNat,?_⟩
  ext x
  rw [mem_stretch' hd0,mem_seg]
  constructor
  · intro hx
    have h1 : (-k x).toNat ≤ X.sup fun x ↦ (-k x).toNat := le_sup (f:=fun x ↦ (-k x).toNat) hx
    have h2 : (k x).toNat ≤ X.sup fun x ↦ (k x).toNat := le_sup (f:=fun x ↦ (k x).toNat) hx
    refine ⟨k x,by omega,by omega,?_⟩
    rw [eq_inv_mul_iff_mul_eq₀ hd0,mul_comm,← hk x hx]
  · rintro ⟨i,h1,h2,h3⟩
    rw [eq_inv_mul_iff_mul_eq₀ hd0,mul_comm] at h3
    rw [← h3]
    obtain ⟨u,hu,h4⟩ := exists_mem_eq_sup X ⟨w,hw⟩ fun x ↦ (-k x).toNat
    obtain ⟨v,hv,h5⟩ := exists_mem_eq_sup X ⟨w,hw⟩ fun x ↦ (k x).toNat
    rcases le_total 0 i with hi|hi
    · exact hr v hv i (by omega)
    · exact hr u hu i (by omega)

/-! ### Rows -/

/-- The row `S` as seen from `h`. -/
noncomputable def rel (S : Row) (h : ℕ) : Finset ℚ := S.image fun s : ℕ ↦ (s:ℚ)-h

lemma rel_inj (h : ℕ) : Function.Injective fun s : ℕ ↦ (s:ℚ)-h := fun a b he ↦ by
  have : (a:ℚ) = b := by simpa using he
  exact_mod_cast this

lemma mem_rel {s : ℕ} : (s:ℚ)-h ∈ rel S h ↔ s ∈ S := (rel_inj h).mem_finset_image

lemma card_rel : #(rel S h) = #S := card_image_of_injective _ (rel_inj h)

lemma zero_mem_rel (hh : h ∈ S) : (0:ℚ) ∈ rel S h := by
  simpa using mem_rel (h:=h).mpr hh

lemma rel_erase {s : ℕ} : (rel S h).erase ((s:ℚ)-h) = rel (S.erase s) h :=
  (image_erase (rel_inj h) S s).symm

/-- A row that is a progression through the root is genuine. -/
lemma good_of_line (hh : h ∈ S) (hl : Line (rel S h)) : Good S := by
  obtain ⟨d,hd,A,B,he⟩ := line_seg hl (zero_mem_rel hh)
  wlog hp : 0 < d generalizing d A B
  · refine this (-d) (neg_ne_zero.mpr hd) B A ?_ (by
      rcases lt_or_gt_of_ne hd with h1|h1
      · linarith
      · exact absurd h1 hp)
    rw [he,← stretch_neg_seg,stretch_stretch]
    exact congrArg (stretch · _) (by ring)
  have key : ∀ s : ℕ, s ∈ S ↔ ∃ i : ℤ, -(A:ℤ) ≤ i ∧ i ≤ B ∧ (s:ℚ)-h = d*i := by
    intro s
    rw [← mem_rel (h:=h),he,mem_stretch' hd,mem_seg]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [eq_inv_mul_iff_mul_eq₀ hd]
    exact eq_comm
  by_cases hAB : A = 0 ∧ B = 0
  · obtain ⟨rfl,rfl⟩ := hAB
    have hs : S = Check.runs h 1 1 := by
      ext s
      rw [key]
      constructor
      · rintro ⟨i,h1,h2,h3⟩
        obtain rfl : i = 0 := by omega
        have : (s:ℚ) = h := by simpa [sub_eq_zero] using h3
        have : s = h := by exact_mod_cast this
        simp [Check.runs,this]
      · intro h1
        have : s = h := by simpa [Check.runs] using h1
        exact ⟨0,by simp,by simp,by simp [this]⟩
    rw [hs]
    exact Diagram.run_good h Nat.one_pos Nat.one_pos
  obtain ⟨e,hde,hepos⟩ : ∃ e : ℕ, d = e ∧ 0 < e := by
    have hz : ∃ e : ℤ, d = e := by
      have hsite : ∀ i : ℤ, -(A:ℤ) ≤ i → i ≤ B → ∃ s ∈ S, (s:ℚ)-h = d*i := by
        intro i h1 h2
        have h3 : d*(i:ℚ) ∈ rel S h := by
          rw [he,mem_stretch hd]
          exact int_mem_seg.mpr ⟨h1,h2⟩
        obtain ⟨s,hs,h4⟩ := mem_image.mp h3
        exact ⟨s,hs,h4⟩
      by_cases hB : B = 0
      · obtain ⟨s,_,h1⟩ := hsite (-1) (by omega) (by omega)
        exact ⟨(h:ℤ)-s,by push_cast at h1 ⊢; linarith⟩
      · obtain ⟨s,_,h1⟩ := hsite 1 (by omega) (by omega)
        exact ⟨(s:ℤ)-h,by push_cast at h1 ⊢; linarith⟩
    obtain ⟨e,rfl⟩ := hz
    have hp' : 0 < e := by exact_mod_cast hp
    exact ⟨e.toNat,by exact_mod_cast (Int.toNat_of_nonneg hp'.le).symm,by omega⟩
  subst hde
  have key' : ∀ s : ℕ, s ∈ S ↔ ∃ i : ℤ, -(A:ℤ) ≤ i ∧ i ≤ B ∧ (s:ℤ) = h+e*i := by
    intro s
    rw [key]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [sub_eq_iff_eq_add']
    exact_mod_cast Iff.rfl
  have hA : e*A ≤ h := by
    have h1 : (-(A:ℤ):ℚ)*e ∈ rel S h := by
      rw [he,mul_comm,mem_stretch hd]
      exact_mod_cast int_mem_seg.mpr ⟨le_refl (-(A:ℤ)),by omega⟩
    obtain ⟨s,_,h2⟩ := mem_image.mp h1
    have h3 : (s:ℤ) = h-e*A := by
      have : (s:ℚ) = h-e*A := by push_cast at h2; linarith
      exact_mod_cast this
    have h4 : ((e*A : ℕ):ℤ) ≤ h := by push_cast; omega
    exact_mod_cast h4
  have hs : S = Check.runs (h-e*A) e (A+B+1) := by
    ext s
    rw [key']
    unfold Check.runs
    rw [mem_image]
    constructor
    · rintro ⟨i,h1,h2,h3⟩
      refine ⟨(i+A).toNat,mem_range.mpr (by omega),?_⟩
      zify [hA]
      rw [Int.toNat_of_nonneg (by omega),h3]
      ring
    · rintro ⟨j,hj,rfl⟩
      have := mem_range.mp hj
      refine ⟨(j:ℤ)-A,by omega,by omega,?_⟩
      zify [hA]
      ring
  rw [hs]
  exact Diagram.run_good _ hepos (by omega)

/-- Removing a site other than the root leaves a progression: distance at most one. -/
lemma near_site (hh : h ∈ S) (hn : Near (rel S h)) : ∃ s ∈ S, s ≠ h ∧ Good (S.erase s) := by
  obtain ⟨y,hy,h0,hl⟩ := hn
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have hne : s ≠ h := fun he ↦ h0 (by simp [he])
  exact ⟨s,hs,hne,good_of_line (mem_erase.mpr ⟨hne.symm,hh⟩) (rel_erase ▸ hl)⟩

lemma near_far (hh : h ∈ S) (hn : Near (rel S h)) : far S ≤ 1 := by
  obtain ⟨s,hs,_,hg⟩ := near_site hh hn
  refine (far_le_iff ⟨h,hh⟩).mpr ⟨S.erase s,erase_subset _ _,hg,?_⟩
  rw [card_sdiff_of_subset (erase_subset _ _),card_erase_of_mem hs]
  omega

/-! ### Weight -/

/-- Primitive entries with both coordinates nonzero: decidable by `decide`. -/
def Clean (T : Primas) : Prop := ∀ e ∈ T, Int.gcd e.1 e.2.1 = 1 ∧ e.1 ≠ 0 ∧ e.2.1 ≠ 0

lemma multiple_of (hx : x ≠ 0) {u v : ℕ} (hu : (u:ℚ)-h = x) (hv : (v:ℚ)-h = y) {a b : ℤ}
    (hg : Int.gcd a b = 1) (ha : a ≠ 0) (he : x*b = y*a) :
    ∃ d : ℤ, d ≠ 0 ∧ (u:ℤ) = h+d*a ∧ (v:ℤ) = h+d*b := by
  have h1 : ((u:ℤ)-h)*b = ((v:ℤ)-h)*a := by
    rw [← hu,← hv] at he
    exact_mod_cast he
  have h2 : a ∣ ((u:ℤ)-h)*b := ⟨(v:ℤ)-h,by rw [h1]; ring⟩
  obtain ⟨d,hd⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_right h2
  refine ⟨d,?_,by linarith,?_⟩
  · rintro rfl
    apply hx
    rw [← hu]
    have : (u:ℤ)-h = 0 := by simpa using hd
    exact_mod_cast this
  · have h3 : a*(d*b) = a*((v:ℤ)-h) := by
      calc a*(d*b) = (a*d)*b := by ring
        _ = a*((v:ℤ)-h) := by rw [← hd,h1]; ring
    have := mul_left_cancel₀ ha h3
    linarith

lemma prem_le_premium (hT : Clean T) {u v : ℕ} (hu : u ≠ h) :
    prem T ((u:ℚ)-h) ((v:ℚ)-h) ≤ premium T h (u,v) := by
  unfold prem premium
  refine List.sum_le_sum fun e he ↦ ?_
  obtain ⟨h1,h2,h3⟩ := hT e he
  have hx : ((u:ℚ)-h) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hu
  split_ifs with h4 h5 h5
  · exact le_refl _
  · refine absurd ?_ h5
    rcases h4 with h4|h4
    · obtain ⟨d,hd,h6,h7⟩ := multiple_of hx rfl rfl h1 h2 h4
      exact ⟨d,hd,Or.inl ⟨h6,h7⟩⟩
    · obtain ⟨d,hd,h6,h7⟩ := multiple_of hx rfl rfl (Int.gcd_comm _ _ ▸ h1) h3 h4
      exact ⟨d,hd,Or.inr ⟨h6,h7⟩⟩
  · exact Nat.zero_le _
  · exact le_refl _

lemma reach_of_path {d u : ℕ} (hp : Star.path h d S u) :
    ∃ k : ℤ, (u:ℚ)-h = k*d ∧ Reach (rel S h) d k := by
  rcases hp with ⟨k,h1,h2⟩|⟨k,h1,h2⟩
  · refine ⟨-k,?_,fun j hj ↦ ?_⟩
    · have : (u:ℚ)+d*k = h := by exact_mod_cast h1
      push_cast
      linarith
    · obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = -i := ⟨(-j).toNat,by omega⟩
      have h3 : i ≤ k := by omega
      have h4 : d*i ≤ h := (Nat.mul_le_mul_left d h3).trans (by omega)
      have h5 := mem_rel (h:=h).mpr (h2 i h3)
      rw [Nat.cast_sub h4] at h5
      convert h5 using 1
      push_cast
      ring
  · refine ⟨k,?_,fun j hj ↦ ?_⟩
    · have : (h:ℚ)+d*k = u := by exact_mod_cast h1
      push_cast
      linarith
    · obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat,by omega⟩
      have h5 := mem_rel (h:=h).mpr (h2 i (by omega))
      convert h5 using 1
      push_cast
      ring

lemma link_of_witnessed {u v : ℕ} (hw : Star.witnessed h S u v) :
    Link (rel S h) ((u:ℚ)-h) ((v:ℚ)-h) := by
  obtain ⟨P,hP,hg,h1,h2,h3⟩ := hw
  obtain ⟨d,hd⟩ := Star.good_paths hg hP h1
  obtain ⟨k,h4,h5⟩ := reach_of_path (hd u h2)
  obtain ⟨m,h6,h7⟩ := reach_of_path (hd v h3)
  exact ⟨d,k,m,h4,h6,h5,h7⟩

/-- The abstract weight is at most twice the weight at the root. -/
theorem weight_le_root (hT : Clean T) (hh : h ∈ S) :
    weight T (rel S h) ≤ 2*rootWeight T h S := by
  let g : ℕ × ℕ → ℕ := fun p ↦ gain T (rel S h) ((p.1:ℚ)-h) ((p.2:ℚ)-h)
  have h0 := zero_mem_rel hh
  have h1 : weight T (rel S h) = ∑ p ∈ S ×ˢ S, g p := by
    unfold weight
    rw [sum_product]
    conv_lhs => rw [rel,sum_image fun _ _ _ _ he ↦ rel_inj h he]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_image fun _ _ _ _ he ↦ rel_inj h he]
    rfl
  have h2 : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 < p.2), g p = ∑ p ∈ edges S, g p := by
    calc ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 < p.2), g p
        = ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), g p := by
          symm
          refine sum_subset (fun p hp ↦ ?_) (fun p hp hq ↦ ?_)
          · obtain ⟨h3,h4⟩ := mem_filter.mp hp
            exact mem_filter.mpr ⟨h3,by omega⟩
          · obtain ⟨h3,h4⟩ := mem_filter.mp hp
            have h5 : p.1 = p.2 := by
              by_contra hne
              exact hq (mem_filter.mpr ⟨h3,by omega⟩)
            change gain T _ _ _ = 0
            rw [h5]
            exact gain_of_link (link_self h0 (mem_rel.mpr (mem_product.mp h3).2))
      _ = ∑ p ∈ edges S, g p := by
          refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
          · intro p hp
            obtain ⟨h3,h4⟩ := mem_filter.mp hp
            obtain ⟨h5,h6⟩ := mem_product.mp h3
            exact mem_edges.mpr ⟨h6,h5,h4⟩
          · intro p hp
            obtain ⟨h3,h4,h5⟩ := mem_edges.mp hp
            exact mem_filter.mpr ⟨mem_product.mpr ⟨h4,h3⟩,h5⟩
          · exact fun p _ ↦ gain_comm T _ _ _
  have h3 : ∑ p ∈ edges S, g p ≤ rootWeight T h S := by
    unfold rootWeight
    have h4 : ∀ p ∈ edges S, g p ≠ 0 → p ∈ Scale.faults S h ∅ := by
      rintro ⟨u,v⟩ hp h5
      have h6 : ¬ Link (rel S h) ((u:ℚ)-h) ((v:ℚ)-h) := fun hl ↦ h5 (gain_of_link hl)
      obtain ⟨h7,h8,_⟩ := mem_edges.mp hp
      refine mem_filter.mpr ⟨hp,⟨?_,?_,notMem_empty _⟩,fun hw ↦ h6 (link_of_witnessed hw)⟩
      · rintro rfl
        exact h6 (by simpa using link_zero h0 (mem_rel.mpr h8))
      · rintro rfl
        exact h6 (by simpa using (link_zero h0 (mem_rel.mpr h7)).symm)
    refine (sum_le_sum_of_ne_zero h4).trans (sum_le_sum fun p hp ↦ ?_)
    obtain ⟨_,h5,_⟩ := mem_filter.mp hp
    change gain T _ _ _ ≤ _
    unfold gain
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.add_le_add_left (prem_le_premium hT h5.1) 1
  rw [h1,← sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ ↦ p.1 < p.2),h2]
  change ∑ p ∈ edges S, g p + ∑ p ∈ edges S, g p ≤ _
  omega

end Erdos272.Plano.Raiz
