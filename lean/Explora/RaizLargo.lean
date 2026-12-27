import Explora.RaizPaso
import Explora.RaizNumero

/- Links of a loose site with an interval through the root, either alone or with another loose
   site before it. This is the argument of lem:rates with `z` the farthest site. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X : Finset ℚ} {A B D Y Z k : ℕ} {r : Rule} {y z : ℚ}

/-- The weight covers twice what each site pays. -/
lemma two_pull_le (T : Primas) (h0 : (0:ℚ) ∈ X) (hz : z ∈ X) : 2*pull T X z ≤ weight T X := by
  have h1 : pull T X z = ∑ x ∈ X.erase z, gain T X x z := by
    unfold pull
    rw [← add_sum_erase X _ hz,gain_of_link (link_self h0 hz),zero_add]
    exact sum_congr rfl fun x _ ↦ gain_comm T X z x
  have h2 : ∑ x ∈ X.erase z, gain T X x z ≤ ∑ x ∈ X.erase z, pull T X x :=
    sum_le_sum fun x _ ↦ single_le_sum (f:=fun y ↦ gain T X x y) (fun _ _ ↦ Nat.zero_le _) hz
  have h3 : weight T X = pull T X z+∑ x ∈ X.erase z, pull T X x :=
    (add_sum_erase X (fun x ↦ pull T X x) hz).symm
  omega

/-- If the links of `Z` satisfy the criterion, `Z` pays the numerical count. -/
lemma total_le_pull (hX : seg A B ⊆ X) (h : ∀ i : ℤ, i ≠ 0 → -(A:ℤ) ≤ i → i ≤ B →
    Link X (Z:ℚ) i → Z ≤ B+Nat.gcd Z i.natAbs ∨ D ∣ i.natAbs) :
    total r.tab A B D Z ≤ pull r.T X Z := by
  have hpay : ∀ (s : Bool) (j : ℕ), 1 ≤ j → j ≤ (if s = true then B else A) →
      pay r.tab B D Z s j ≤ gain r.T X Z (val (s,j)) := by
    intro s j h1 h2
    unfold pay
    rw [cnd_ite]
    split_ifs with hf
    · obtain ⟨h3,h4⟩ := free_iff.mp hf
      have hn : ¬ Link X (Z:ℚ) (val (s,j)) := by
        intro hl
        cases s
        · have h5 := h (-(j:ℤ)) (by omega) (by simp at h2; omega) (by omega)
            (by rw [val_false] at hl; push_cast; exact hl)
          rw [Int.natAbs_neg,Int.natAbs_natCast] at h5
          rcases h5 with h5|h5
          · omega
          · exact h4 h5
        · have h5 := h (j:ℤ) (by omega) (by omega) (by simp at h2; omega)
            (by rw [val_true] at hl; exact_mod_cast hl)
          rw [Int.natAbs_natCast] at h5
          rcases h5 with h5|h5
          · omega
          · exact h4 h5
      rw [gain_of_not hn]
      have h5 := bonus_le (tab:=r.tab) (true,Z) (s,j)
      rw [val_true] at h5
      change bonus r.tab (true,Z) (s,j)+1 ≤ 1+prem (r.tab.map conv) _ _
      omega
    · exact Nat.zero_le _
  let V1 : Finset ℚ := (Icc 1 B).image fun j : ℕ ↦ (j:ℚ)
  let V2 : Finset ℚ := (Icc 1 A).image fun j : ℕ ↦ -(j:ℚ)
  have hd : Disjoint V1 V2 := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,h1⟩ := mem_image.mp hx'
    have h2 : (0:ℚ) < a := by exact_mod_cast (mem_Icc.mp ha).1
    have h3 : (0:ℚ) ≤ b := Nat.cast_nonneg b
    linarith
  have hV : V1 ∪ V2 ⊆ X := by
    refine union_subset (fun x hx ↦ hX ?_) fun x hx ↦ hX ?_
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have := mem_Icc.mp ha
      exact mem_seg.mpr ⟨a,by omega,by omega,by simp⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have := mem_Icc.mp ha
      exact mem_seg.mpr ⟨-a,by omega,by omega,by simp⟩
  change row _ B+row _ A ≤ _
  rw [row_eq,row_eq]
  calc ∑ j ∈ Icc 1 B, pay r.tab B D Z true j+∑ j ∈ Icc 1 A, pay r.tab B D Z false j
      ≤ ∑ x ∈ V1, gain r.T X Z x+∑ x ∈ V2, gain r.T X Z x := by
        refine Nat.add_le_add ?_ ?_
        · rw [sum_image fun a _ b _ he ↦ by exact_mod_cast he]
          refine sum_le_sum fun j hj ↦ ?_
          have := mem_Icc.mp hj
          have h1 := hpay true j this.1 (by simpa using this.2)
          rwa [val_true] at h1
        · rw [sum_image fun a _ b _ he ↦ by exact_mod_cast neg_injective he]
          refine sum_le_sum fun j hj ↦ ?_
          have := mem_Icc.mp hj
          have h1 := hpay false j this.1 (by simpa using this.2)
          rwa [val_false] at h1
    _ = ∑ x ∈ V1 ∪ V2, gain r.T X Z x := (sum_union hd).symm
    _ ≤ pull r.T X Z := sum_le_sum_of_subset hV

/-- With at most one link, the whole interval pays except for one site. -/
lemma pull_of_one (T : Primas) (hX : seg A B ⊆ X) (w : ℚ)
    (h : ∀ i : ℤ, i ≠ 0 → -(A:ℤ) ≤ i → i ≤ B → Link X z i → (i:ℚ) = w) :
    A+B ≤ pull T X z+1 := by
  have h1 : #(((seg A B).erase 0).erase w) ≤ pull T X z := by
    refine card_le_pull (((erase_subset _ _).trans (erase_subset _ _)).trans hX) fun x hx hl ↦ ?_
    obtain ⟨h2,h3⟩ := mem_erase.mp hx
    obtain ⟨h4,h5⟩ := mem_erase.mp h3
    obtain ⟨i,h6,h7,rfl⟩ := mem_seg.mp h5
    exact h2 (h i (by rintro rfl; simp at h4) h6 h7 hl)
  have h2 := pred_card_le_card_erase (s:=(seg A B).erase 0) (a:=w)
  rw [card_erase_of_mem zero_mem_seg,card_seg] at h2
  omega

/-- Link from a positive site, with positive pitch. -/
lemma pos_pitch (h : Link X z y) (hz : 0 < z) : ∃ d : ℚ, 0 < d ∧ ∃ (k : ℕ) (m : ℤ), 1 ≤ k ∧
    z = k*d ∧ y = m*d ∧ (∀ j : ℕ, j ≤ k → (j:ℚ)*d ∈ X) ∧ Reach X d m := by
  obtain ⟨d,k,m,h1,h2,h3,h4⟩ := h
  wlog hk : 0 < k generalizing d k m
  · have hk0 : k ≠ 0 := by
      rintro rfl
      rw [h1] at hz
      simp at hz
    exact this (-d) (-k) (-m) (by rw [h1]; push_cast; ring) (by rw [h2]; push_cast; ring)
      h3.neg h4.neg (by omega)
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, k = u := ⟨k.toNat,by omega⟩
  have hu : (0:ℚ) < u := by exact_mod_cast hk
  have hz' : (0:ℚ) < u*d := by exact_mod_cast h1 ▸ hz
  exact ⟨d,(mul_pos_iff_of_pos_left hu).mp hz',u,m,by omega,by exact_mod_cast h1,h2,
    fun j hj ↦ by exact_mod_cast h3 j (by omega),h4⟩

lemma nat_of_seg {d : ℚ} (hd : 0 < d) (h : d ∈ seg A B) : ∃ D : ℕ, 0 < D ∧ D ≤ B ∧ d = D := by
  obtain ⟨i,_,h2,rfl⟩ := mem_seg.mp h
  have h3 : 0 < i := by exact_mod_cast hd
  exact ⟨i.toNat,by omega,by omega,by exact_mod_cast (Int.toNat_of_nonneg h3.le).symm⟩

lemma above_of_not {d : ℕ} (h : (d:ℚ) ∉ seg A B) : B < d := by
  by_contra hc
  exact h (mem_seg.mpr ⟨d,by omega,by omega,by simp⟩)

/-- If the path to `Z` runs along the interval, the pitch divides both sites and is large. -/
lemma crit {d : ℚ} {m i : ℤ} (hd : 0 < d) (hk : 1 ≤ k) (hZ : (Z:ℚ) = k*d) (hi : (i:ℚ) = m*d)
    (hs : ∀ j : ℕ, 0 < j → j < k → (j:ℚ)*d ∈ seg A B) : Z ≤ B+Nat.gcd Z i.natAbs := by
  have hZ0 : 0 < Z := by
    have : (0:ℚ) < Z := by
      rw [hZ]
      exact mul_pos (by exact_mod_cast hk) hd
    exact_mod_cast this
  have key : ∀ D : ℕ, d = D → D ∣ Z → D ≤ Nat.gcd Z i.natAbs := by
    rintro D rfl hDZ
    have h1 : i = m*D := by exact_mod_cast hi
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hZ0)
      (Nat.dvd_gcd hDZ (Int.natCast_dvd.mp ⟨m,by rw [h1]; ring⟩))
  rcases Nat.eq_or_lt_of_le hk with rfl|hk1
  · have h1 : d = Z := by rw [hZ]; simp
    exact (key Z h1 (dvd_refl Z)).trans (Nat.le_add_left _ _)
  · obtain ⟨D,hD0,_,rfl⟩ := nat_of_seg hd (by simpa using hs 1 one_pos hk1)
    have h1 : Z = k*D := by exact_mod_cast hZ
    have h2 := hs (k-1) (by omega) (by omega)
    have h3 : (k-1)*D ≤ B := by
      by_contra hc
      have h4 : (((k-1)*D : ℕ):ℚ) ∈ seg A B := by push_cast; exact h2
      obtain ⟨j,_,h5,h6⟩ := mem_seg.mp h4
      have : j = ((k-1)*D : ℕ) := by exact_mod_cast h6
      omega
    have h4 := key D rfl ⟨k,by rw [h1]; ring⟩
    obtain ⟨u,rfl⟩ : ∃ u, k = u+1 := ⟨k-1,by omega⟩
    rw [Nat.add_sub_cancel] at h3
    have : (u+1)*D = u*D+D := by ring
    omega

/-! ### One loose site -/

lemma single_int (h : B < Y) : total r.tab A B 0 Y ≤ pull r.T (insert (Y:ℚ) (seg A B)) Y := by
  refine total_le_pull (subset_insert _ _) fun i _ _ _ hl ↦ Or.inl ?_
  have hY : (0:ℚ) < Y := by exact_mod_cast (Nat.zero_le B).trans_lt h
  obtain ⟨d,hd,k,m,hk,h1,h2,h3,_⟩ := pos_pitch hl hY
  refine crit (A:=A) hd hk h1 h2 fun j hj hjk ↦ ?_
  refine mem_of_mem_insert_of_ne (h3 j hjk.le) fun he ↦ ?_
  rw [h1] at he
  have := mul_right_cancel₀ hd.ne' he
  have : j = k := by exact_mod_cast this
  omega

/-- A site that is not an integer can be linked only to its double. -/
lemma single_frac (hy0 : 0 < y) (hy : ∀ i : ℤ, (i:ℚ) ≠ y) {i : ℤ} (hi : i ≠ 0)
    (hl : Link (insert y (seg A B)) y i) : (i:ℚ) = 2*y := by
  obtain ⟨d,hd,k,m,hk,h1,h2,h3,h4⟩ := pos_pitch hl hy0
  have hin : ∀ x ∈ insert y (seg A B), x ≠ y → ∃ j : ℤ, (j:ℚ) = x := fun x hx hne ↦ by
    obtain ⟨j,_,_,h5⟩ := mem_seg.mp (mem_of_mem_insert_of_ne hx hne)
    exact ⟨j,h5⟩
  have hk1 : k = 1 := by
    by_contra hk1
    obtain ⟨j,h5⟩ := hin _ (h3 1 hk) (by
      rw [h1]
      intro he
      have := mul_right_cancel₀ hd.ne' he
      exact hk1 (by exact_mod_cast this.symm))
    exact hy (k*j) (by rw [h1]; push_cast at h5 ⊢; rw [h5]; ring)
  subst hk1
  obtain rfl : d = y := by rw [h1]; simp
  rcases lt_trichotomy m 0 with hm|rfl|hm
  · obtain ⟨j,h5⟩ := hin _ (h4 (-1) (by omega)) (by push_cast; linarith)
    exact absurd (by push_cast at h5 ⊢; linarith) (hy (-j))
  · exact absurd (by exact_mod_cast (by simpa using h2 : (i:ℚ) = 0)) hi
  · rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl|rfl|hm3
    · exact absurd (by simpa using h2) (hy i)
    · exact_mod_cast h2
    · obtain ⟨a,h5⟩ := hin _ (h4 2 (by omega)) (by push_cast; linarith)
      obtain ⟨b,h6⟩ := hin _ (h4 3 (by omega)) (by push_cast; linarith)
      exact absurd (by push_cast at h5 h6 ⊢; linarith) (hy (b-a))

/-! ### Two loose sites -/

/-- Link of the farthest site, an integer, with another loose site `y` in between. -/
lemma double_int (hB : B < Z) {i : ℤ} (hi : i ≠ 0) (hi1 : -(A:ℤ) ≤ i)
    (hi2 : i ≤ B) (hl : Link (insert (Z:ℚ) (insert y (seg A B))) (Z:ℚ) i) :
    Z ≤ B+Nat.gcd Z i.natAbs ∨
      ∃ D : ℕ, 0 < D ∧ D ∣ Z ∧ D ∣ i.natAbs ∧ y = (Z:ℚ)-D ∧ Z ≤ B+2*D := by
  have hZ : (0:ℚ) < Z := by exact_mod_cast (Nat.zero_le B).trans_lt hB
  obtain ⟨d,hd,k,m,hk,h1,h2,h3,h4⟩ := pos_pitch hl hZ
  have hsite : ∀ j : ℕ, j < k → (j:ℚ)*d ∈ seg A B ∨ (j:ℚ)*d = y := by
    intro j hj
    have h5 := mem_of_mem_insert_of_ne (h3 j hj.le) fun he ↦ by
      rw [h1] at he
      have := mul_right_cancel₀ hd.ne' he
      have : j = k := by exact_mod_cast this
      omega
    exact (mem_insert.mp h5).symm
  by_cases hall : ∀ j : ℕ, 0 < j → j < k → (j:ℚ)*d ∈ seg A B
  · exact Or.inl (crit hd hk h1 h2 hall)
  push Not at hall
  obtain ⟨u,hu0,huk,hu⟩ := hall
  have huy := (hsite u huk).resolve_left hu
  -- two distinct sites of the path cannot both be `y`
  have hother : ∀ j : ℕ, j < k → j ≠ u → (j:ℚ)*d ∈ seg A B := fun j hj hne ↦
    (hsite j hj).resolve_right fun he ↦ hne (by
      have := mul_right_cancel₀ hd.ne' (he.trans huy.symm)
      exact_mod_cast this)
  have hint : ∃ e : ℤ, (e:ℚ) = d := by
    by_cases hu1 : u = 1
    · subst hu1
      rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl|hk3
      · have hm : m < 0 := by
          by_contra hm
          have hiB : (i:ℚ) < Z := by
            have : (i:ℚ) ≤ B := by exact_mod_cast hi2
            have : (B:ℚ) < Z := by exact_mod_cast hB
            linarith
          rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl|rfl|hm2
          · exact hi (by exact_mod_cast (by simpa using h2 : (i:ℚ) = 0))
          · refine hu ?_
            rw [show ((1:ℕ):ℚ)*d = (i:ℚ) by rw [h2]; push_cast; ring]
            exact int_mem_seg.mpr ⟨hi1,hi2⟩
          · have : (2:ℚ) ≤ m := by exact_mod_cast hm2
            have : (2:ℚ)*d ≤ m*d := mul_le_mul_of_nonneg_right this hd.le
            rw [h1,h2] at hiB
            push_cast at hiB
            linarith
        have h5 := h4 (-1) (by omega)
        have h6 : ((-1:ℤ):ℚ)*d ∈ seg A B := by
          refine mem_of_mem_insert_of_ne (mem_of_mem_insert_of_ne h5 ?_) ?_
          · push_cast
            linarith
          · rw [← huy]
            push_cast
            linarith
        obtain ⟨e,_,_,h7⟩ := mem_seg.mp h6
        exact ⟨-e,by push_cast at h7 ⊢; linarith⟩
      · obtain ⟨e,_,_,h5⟩ := mem_seg.mp (hother (k-1) (by omega) (by omega))
        refine ⟨Z-e,?_⟩
        rw [Nat.cast_sub hk] at h5
        push_cast at h5 ⊢
        rw [h5,h1]
        ring
    · obtain ⟨e,_,_,h5⟩ := mem_seg.mp (hother 1 (by omega) (fun h ↦ hu1 h.symm))
      exact ⟨e,by simpa using h5⟩
  obtain ⟨D,hD0,rfl⟩ : ∃ D : ℕ, 0 < D ∧ d = D := by
    obtain ⟨e,rfl⟩ := hint
    have h5 : 0 < e := by exact_mod_cast hd
    exact ⟨e.toNat,by omega,by exact_mod_cast (Int.toNat_of_nonneg h5.le).symm⟩
  have hB' : ∀ j : ℕ, j < k → j ≠ u → j*D ≤ B := by
    intro j hj hne
    by_contra hc
    refine absurd (hother j hj hne) fun h5 ↦ ?_
    obtain ⟨e,_,h6,h7⟩ := mem_seg.mp h5
    have : e = ((j*D : ℕ):ℤ) := by exact_mod_cast h7
    omega
  have huB : B < u*D := above_of_not (A:=A) (by push_cast; exact hu)
  have h1' : Z = k*D := by exact_mod_cast h1
  have hku : k = u+1 := by
    by_contra hne
    have := hB' (u+1) (by omega) (by omega)
    have h5 : (u+1)*D = u*D+D := by ring
    omega
  subst hku
  refine Or.inr ⟨D,hD0,⟨u+1,by rw [h1']; ring⟩,?_,?_,?_⟩
  · have h5 : i = m*D := by exact_mod_cast h2
    exact Int.natCast_dvd.mp ⟨m,by rw [h5]; ring⟩
  · rw [← huy,h1]
    push_cast
    ring
  · have h5 := hB' (u-1) (by omega) (by omega)
    obtain ⟨v,rfl⟩ : ∃ v, u = v+1 := ⟨u-1,by omega⟩
    rw [Nat.add_sub_cancel] at h5
    have : (v+1+1)*D = v*D+2*D := by ring
    omega

/-- If the farthest site is not an integer, it can be linked only to `2y`. -/
lemma double_frac (hz0 : 0 < z) (hz : ∀ i : ℤ, (i:ℚ) ≠ z)
    (hm : ∀ x ∈ insert z (insert y (seg A B)), |x| ≤ z) {i : ℤ} (hi : i ≠ 0) (hi1 : -(A:ℤ) ≤ i)
    (hi2 : i ≤ B) (hl : Link (insert z (insert y (seg A B))) z i) : (i:ℚ) = 2*y := by
  obtain ⟨d,hd,k,m,hk,h1,h2,h3,h4⟩ := pos_pitch hl hz0
  have hsite : ∀ j : ℕ, j < k → (∃ e : ℤ, (e:ℚ) = (j:ℚ)*d) ∨ (j:ℚ)*d = y := by
    intro j hj
    have h5 := mem_of_mem_insert_of_ne (h3 j hj.le) fun he ↦ by
      rw [h1] at he
      have := mul_right_cancel₀ hd.ne' he
      have : j = k := by exact_mod_cast this
      omega
    rcases mem_insert.mp h5 with h5|h5
    · exact Or.inr h5
    · obtain ⟨e,_,_,h6⟩ := mem_seg.mp h5
      exact Or.inl ⟨e,h6⟩
  -- the pitch is not an integer
  have hdint : ∀ e : ℤ, (e:ℚ) ≠ d := fun e he ↦ hz (k*e) (by rw [h1,← he]; push_cast; ring)
  have him : (i:ℚ) ∈ insert z (insert y (seg A B)) :=
    mem_insert_of_mem (mem_insert_of_mem (int_mem_seg.mpr ⟨hi1,hi2⟩))
  have hmk : |m| ≤ k := by
    have h5 := hm _ him
    rw [h1,h2,abs_mul,abs_of_pos hd] at h5
    have h6 := le_of_mul_le_mul_right h5 hd
    exact_mod_cast h6
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hi (by exact_mod_cast (by simpa using h2 : (i:ℚ) = 0))
  have hmk' : m ≠ k ∧ m ≠ -k := by
    constructor <;> rintro rfl
    · exact hz i (by rw [h1,h2]; push_cast; ring)
    · exact hz (-i) (by rw [h1]; push_cast; rw [h2]; push_cast; ring)
  have hm1 : m ≠ 1 ∧ m ≠ -1 := by
    constructor <;> rintro rfl
    · exact hdint i (by rw [h2]; push_cast; ring)
    · exact hdint (-i) (by push_cast; rw [h2]; push_cast; ring)
  have habs := abs_le.mp hmk
  have hk3 : 3 ≤ k := by omega
  have hdy : d = y := by
    rcases hsite 1 (by omega) with ⟨e,h5⟩|h5
    · exact absurd (by simpa using h5) (hdint e)
    · simpa using h5
  have hint : ∀ j : ℕ, j < k → j ≠ 1 → ∃ e : ℤ, (e:ℚ) = (j:ℚ)*d := fun j hj hne ↦
    (hsite j hj).resolve_right fun he ↦ hne (by
      rw [← hdy] at he
      have h5 : (j:ℚ) = 1 := mul_right_cancel₀ hd.ne' (by rw [he,one_mul])
      exact_mod_cast h5)
  have hk4 : k = 3 := by
    by_contra hne
    obtain ⟨a,h5⟩ := hint 2 (by omega) (by omega)
    obtain ⟨b,h6⟩ := hint 3 (by omega) (by omega)
    exact hdint (b-a) (by push_cast at h5 h6 ⊢; linarith)
  subst hk4
  rcases (by omega : m = 2 ∨ m = -2) with rfl|rfl
  · rw [h2,← hdy]
    push_cast
    ring
  · exfalso
    have h5 := h4 (-1) (by omega)
    have h6 : ((-1:ℤ):ℚ)*d ∈ seg A B := by
      refine mem_of_mem_insert_of_ne (mem_of_mem_insert_of_ne h5 ?_) ?_
      · push_cast
        linarith
      · rw [← hdy]
        push_cast
        linarith
    obtain ⟨e,_,_,h7⟩ := mem_seg.mp h6
    exact hdint (-e) (by push_cast at h7 ⊢; linarith)

end Erdos272.Plano.Raiz
