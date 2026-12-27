import Explora.RaizPeso
import Explora.RaizNucleo

/- Meaning of the functions of `RaizNucleo` on a shape `p n`. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X : Finset ℚ} {T : Primas} {c d x y : ℚ} {p n l : List ℕ} {a b i g j k m : ℕ}

/-! ### Basic functions -/

lemma cnd_and {a b : Bool} : cnd a b false = true ↔ a = true ∧ b = true := by
  cases a <;> simp [cnd]

lemma cnd_or {a b : Bool} : cnd a true b = true ↔ a = true ∨ b = true := by
  cases a <;> simp [cnd]

lemma cnd_imp {a b : Bool} : cnd a b true = true ↔ (a = true → b = true) := by
  cases a <;> simp [cnd]

lemma cnd_ite {α : Type} (a : Bool) (x y : α) : cnd a x y = if a = true then x else y := by
  cases a <;> simp [cnd]

lemma ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq

lemma bit_eq (m i : ℕ) : bit m i = m.testBit i := by
  apply Bool.eq_iff_iff.mpr
  unfold bit
  rw [beq_iff,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_iff]
  change 1 &&& (m >>> i) = 1 ↔ _
  rw [Nat.one_and_eq_mod_two,Nat.shiftRight_eq_div_pow]

lemma bit_mask : ∀ {l : List ℕ}, bit (mask l) i = true ↔ i = 0 ∨ i ∈ l := by
  intro l
  rw [bit_eq]
  induction l with
  | nil =>
    change (1:ℕ).testBit i = true ↔ _
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp
  | cons a l ih =>
    change (mask l ||| (1 <<< a)).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_iff,List.mem_cons]
    constructor
    · rintro ((h|h)|h)
      exacts [Or.inl h,Or.inr (Or.inr h),Or.inr (Or.inl h.symm)]
    · rintro (h|h|h)
      exacts [Or.inl (Or.inl h),Or.inr h.symm,Or.inl (Or.inr h)]

lemma len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

lemma every_iff {α : Type} {f : α → Bool} {l : List α} :
    every f l = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [every]
  | cons a l ih =>
    change cnd (f a) (every f l) false = true ↔ _
    rw [cnd_and,ih,List.forall_mem_cons]

lemma run_iff : run m g j = true ↔ ∀ i, 1 ≤ i → i ≤ j → bit m (g*i) = true := by
  induction j with
  | zero => exact ⟨fun _ i h1 h2 ↦ by omega,fun _ ↦ rfl⟩
  | succ j ih =>
    change cnd (bit m (g*(j+1))) (run m g j) false = true ↔ _
    rw [cnd_and,ih]
    constructor
    · rintro ⟨h1,h2⟩ i h3 h4
      rcases Nat.lt_or_ge j i with h5|h5
      · obtain rfl : i = j+1 := by omega
        exact h1
      · exact h2 i h3 h5
    · exact fun h ↦ ⟨h _ (by omega) le_rfl,fun i h1 h2 ↦ h i h1 (by omega)⟩

lemma sites_eq (p n : List ℕ) :
    sites p n = p.map (fun a ↦ (true,a)) ++ n.map (fun a ↦ (false,a)) := by
  induction p with
  | nil =>
    change (List.rec [] (fun a _ r ↦ (false,a)::r) n : List Site) = _
    induction n with
    | nil => rfl
    | cons a n ih => exact congrArg (List.cons (false,a)) ih
  | cons a p ih => exact congrArg (List.cons (true,a)) ih

lemma mem_sites {z : Site} : z ∈ sites p n ↔ (z.1 = true ∧ z.2 ∈ p) ∨ (z.1 = false ∧ z.2 ∈ n) := by
  obtain ⟨s,a⟩ := z
  rw [sites_eq,List.mem_append,List.mem_map,List.mem_map]
  cases s <;> simp

/-! ### Shapes as sets -/

/-- Value of a site. -/
noncomputable def val (z : Site) : ℚ := if z.1 = true then (z.2:ℚ) else -(z.2:ℚ)

lemma val_true (a : ℕ) : val (true,a) = a := ite_eq_left rfl
lemma val_false (a : ℕ) : val (false,a) = -a := ite_eq_right (by simp)

/-- The set of a shape, including the root. -/
noncomputable def sh (p n : List ℕ) : Finset ℚ := insert 0 ((sites p n).map val).toFinset

lemma mem_sh : x ∈ sh p n ↔ x = 0 ∨ (∃ a ∈ p, x = a) ∨ ∃ a ∈ n, x = -a := by
  unfold sh
  rw [mem_insert,List.mem_toFinset,List.mem_map]
  refine or_congr_right ?_
  constructor
  · rintro ⟨⟨s,a⟩,hz,rfl⟩
    rcases mem_sites.mp hz with ⟨h1,h2⟩|⟨h1,h2⟩ <;> cases h1
    · exact Or.inl ⟨a,h2,val_true a⟩
    · exact Or.inr ⟨a,h2,val_false a⟩
  · rintro (⟨a,h,rfl⟩|⟨a,h,rfl⟩)
    · exact ⟨(true,a),mem_sites.mpr (Or.inl ⟨rfl,h⟩),val_true a⟩
    · exact ⟨(false,a),mem_sites.mpr (Or.inr ⟨rfl,h⟩),val_false a⟩

lemma zero_mem_sh : (0:ℚ) ∈ sh p n := mem_insert_self _ _

lemma sh_congr {p' n' : List ℕ} (h1 : ∀ a, a ∈ p ↔ a ∈ p') (h2 : ∀ a, a ∈ n ↔ a ∈ n') :
    sh p n = sh p' n' := by
  ext x
  rw [mem_sh,mem_sh]
  simp only [h1,h2]

lemma sh_swap : stretch (-1) (sh p n) = sh n p := by
  ext x
  rw [mem_stretch' (by norm_num),mem_sh,mem_sh,show (-1:ℚ)⁻¹*x = -x by norm_num]
  constructor
  · rintro (h|⟨a,h,h1⟩|⟨a,h,h1⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr ⟨a,h,by linarith⟩)
    · exact Or.inr (Or.inl ⟨a,h,by linarith⟩)
  · rintro (h|⟨a,h,h1⟩|⟨a,h,h1⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr ⟨a,h,by linarith⟩)
    · exact Or.inr (Or.inl ⟨a,h,by linarith⟩)

/-- Sites are positive and not repeated. -/
structure Valid (p n : List ℕ) : Prop where
  pos : ∀ a ∈ p, 0 < a
  neg : ∀ a ∈ n, 0 < a
  np : p.Nodup
  nn : n.Nodup

lemma Valid.swap (h : Valid p n) : Valid n p := ⟨h.neg,h.pos,h.nn,h.np⟩

lemma Valid.nat_mem (h : Valid p n) : (a:ℚ) ∈ sh p n ↔ a = 0 ∨ a ∈ p := by
  rw [mem_sh]
  constructor
  · rintro (h1|⟨b,h1,h2⟩|⟨b,h1,h2⟩)
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr ((by exact_mod_cast h2 : a = b) ▸ h1)
    · have h3 : (0:ℚ) < b := by exact_mod_cast h.neg b h1
      have h4 : (0:ℚ) ≤ a := Nat.cast_nonneg a
      linarith
  · rintro (h1|h1)
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr (Or.inl ⟨a,h1,rfl⟩)

lemma Valid.neg_mem (h : Valid p n) : (-(a:ℚ)) ∈ sh p n ↔ a = 0 ∨ a ∈ n := by
  rw [← h.swap.nat_mem,← sh_swap (p:=p),mem_stretch' (by norm_num)]
  norm_num

lemma Valid.bit_pos (h : Valid p n) : bit (mask p) a = true ↔ (a:ℚ) ∈ sh p n :=
  bit_mask.trans h.nat_mem.symm

lemma Valid.bit_neg (h : Valid p n) : bit (mask n) a = true ↔ (-(a:ℚ)) ∈ sh p n :=
  bit_mask.trans h.neg_mem.symm

lemma Valid.site_pos (h : Valid p n) {z : Site} (hz : z ∈ sites p n) : 0 < z.2 := by
  rcases mem_sites.mp hz with ⟨_,h1⟩|⟨_,h1⟩
  exacts [h.pos _ h1,h.neg _ h1]

lemma Valid.sites_nodup (h : Valid p n) : (sites p n).Nodup := by
  rw [sites_eq]
  refine List.Nodup.append (h.np.map fun a b he ↦ (Prod.ext_iff.mp he).2)
    (h.nn.map fun a b he ↦ (Prod.ext_iff.mp he).2) ?_
  intro z h1 h2
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h1
  obtain ⟨b,_,h3⟩ := List.mem_map.mp h2
  exact Bool.noConfusion (Prod.ext_iff.mp h3).1

lemma Valid.val_inj (h : Valid p n) {z w : Site} (hz : z ∈ sites p n) (hw : w ∈ sites p n)
    (he : val z = val w) : z = w := by
  have h1 := h.site_pos hz
  have h2 := h.site_pos hw
  obtain ⟨s,a⟩ := z
  obtain ⟨t,b⟩ := w
  have h3 : (0:ℚ) < a := by exact_mod_cast h1
  have h4 : (0:ℚ) < b := by exact_mod_cast h2
  cases s <;> cases t <;> simp only [val_true,val_false] at he
  · have : a = b := by exact_mod_cast neg_injective he
    rw [this]
  · linarith
  · linarith
  · have : a = b := by exact_mod_cast he
    rw [this]

lemma Valid.vals_nodup (h : Valid p n) : ((sites p n).map val).Nodup :=
  h.sites_nodup.map_on fun _ hz _ hw he ↦ h.val_inj hz hw he

lemma Valid.card (h : Valid p n) : #(sh p n) = p.length+n.length+1 := by
  unfold sh
  rw [card_insert_of_notMem,List.toFinset_card_of_nodup h.vals_nodup,sites_eq]
  · simp
  · rw [List.mem_toFinset,List.mem_map]
    rintro ⟨⟨s,a⟩,hz,h1⟩
    have h2 : (0:ℚ) < a := by exact_mod_cast h.site_pos hz
    cases s <;> simp only [val_true,val_false] at h1 <;> linarith

/-! ### Links -/

/-- A stretch traversed from the root leaves in the mask the multiples of any multiple of the
    pitch. -/
lemma Valid.run_of_reach (h : Valid p n) {z : Site} (hz : z ∈ sites p n) {k : ℤ}
    (hk : val z = k*d) (hr : Reach (sh p n) d k) {e f u : ℕ} (he : |d| = e) (hu : e*f*u = z.2) :
    run (cnd z.1 (mask p) (mask n)) (e*f) u = true := by
  rw [run_iff]
  intro i h1 h2
  have h0 : (0:ℚ) < z.2 := by exact_mod_cast h.site_pos hz
  have hu' : (e:ℚ)*f*u = z.2 := by exact_mod_cast hu
  have he0 : (e:ℚ) ≠ 0 := by
    rintro h3
    rw [h3] at hu'
    linarith
  have hfi : (0:ℤ) ≤ f*i ∧ (f*i:ℤ) ≤ f*u :=
    ⟨by positivity,by exact_mod_cast Nat.mul_le_mul_left f h2⟩
  -- `σ` is the sign of the site times that of the pitch
  have key : ∀ σ τ : ℤ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → d = τ*e → val z = σ*z.2 →
      (σ:ℚ)*((e*f*i : ℕ):ℚ) ∈ sh p n := by
    intro σ τ hσ hτ hd hv
    have hτ2 : (τ:ℚ)*τ = 1 := by rcases hτ with rfl|rfl <;> norm_num
    have hk2 : k = σ*τ*(f*u) := by
      have h3 : (k:ℚ)*(τ*e) = σ*(e*f*u) := by rw [← hd,← hk,hv,hu']
      have h4 : (k:ℚ) = σ*τ*(f*u) := by
        refine mul_right_cancel₀ he0 ?_
        calc (k:ℚ)*e = (τ*τ)*(k*e) := by rw [hτ2,one_mul]
          _ = τ*(k*(τ*e)) := by ring
          _ = σ*τ*(f*u)*e := by rw [h3]; ring
      exact_mod_cast h4
    have h5 := hr (σ*τ*(f*i)) (by
      rw [hk2]
      rcases hσ with rfl|rfl <;> rcases hτ with rfl|rfl <;> norm_num <;> omega)
    convert h5 using 1
    rw [hd]
    push_cast
    calc (σ:ℚ)*(e*f*i) = (τ*τ)*(σ*(e*f*i)) := by rw [hτ2,one_mul]
      _ = _ := by ring
  have hd : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ d = τ*e := by
    rcases abs_cases d with ⟨h3,_⟩|⟨h3,_⟩
    · exact ⟨1,Or.inl rfl,by rw [← he,h3]; norm_num⟩
    · exact ⟨-1,Or.inr rfl,by rw [← he,h3]; norm_num⟩
  obtain ⟨τ,h3,h4⟩ := hd
  obtain ⟨s,a⟩ := z
  cases s
  · have h5 := key (-1) τ (Or.inr rfl) h3 h4 (by rw [val_false]; push_cast; ring)
    exact h.bit_neg.mpr (by simpa using h5)
  · have h5 := key 1 τ (Or.inl rfl) h3 h4 (by rw [val_true]; push_cast; ring)
    exact h.bit_pos.mpr (by simpa using h5)

lemma Valid.joined_of_link (h : Valid p n) {z w : Site} (hz : z ∈ sites p n) (hw : w ∈ sites p n)
    (hl : Link (sh p n) (val z) (val w)) : joined (mask p) (mask n) z w = true := by
  obtain ⟨d,k,m,h1,h2,h3,h4⟩ := hl
  have hz0 := h.site_pos hz
  have hw0 := h.site_pos hw
  have habs : ∀ {z : Site}, |val z| = z.2 := by
    rintro ⟨s,a⟩
    cases s
    · rw [val_false,abs_neg,Nat.abs_cast]
    · rw [val_true,Nat.abs_cast]
  have hzv : val z ≠ 0 := by
    intro h5
    have h6 : |val z| = z.2 := habs
    rw [h5,abs_zero] at h6
    have : (0:ℚ) < z.2 := by exact_mod_cast hz0
    linarith
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hzv (by rw [h1]; simp)
  obtain ⟨e,he⟩ : ∃ e : ℕ, |d| = e := by
    have h5 : d ∈ sh p n ∨ -d ∈ sh p n := by
      rcases lt_or_gt_of_ne hk0 with h5|h5
      · exact Or.inr (by simpa using h3 (-1) (by omega))
      · exact Or.inl (by simpa using h3 1 (by omega))
    have h6 : ∀ x ∈ sh p n, ∃ e : ℕ, |x| = e := by
      intro x hx
      rcases mem_sh.mp hx with rfl|⟨a,_,rfl⟩|⟨a,_,rfl⟩
      · exact ⟨0,by simp⟩
      · exact ⟨a,Nat.abs_cast a⟩
      · exact ⟨a,by rw [abs_neg,Nat.abs_cast]⟩
    rcases h5 with h5|h5
    · exact h6 _ h5
    · obtain ⟨e,h7⟩ := h6 _ h5
      exact ⟨e,by rw [← h7,abs_neg]⟩
  have hdiv : ∀ {z : Site} {k : ℤ}, val z = k*d → e ∣ z.2 := by
    intro z k h5
    refine ⟨k.natAbs,?_⟩
    have h6 : (z.2:ℚ) = |(k:ℚ)| * e := by rw [← he,← abs_mul,← h5,habs]
    have h7 : (z.2:ℚ) = e*(k.natAbs:ℚ) := by rw [h6,Nat.cast_natAbs,mul_comm]; push_cast; rfl
    exact_mod_cast h7
  obtain ⟨f,hf⟩ := Nat.dvd_gcd (hdiv h1) (hdiv h2)
  unfold joined
  rw [cnd_and]
  change run _ (Nat.gcd z.2 w.2) (z.2/Nat.gcd z.2 w.2) = true ∧
    run _ (Nat.gcd z.2 w.2) (w.2/Nat.gcd z.2 w.2) = true
  constructor
  · have h5 := Nat.mul_div_cancel' (Nat.gcd_dvd_left z.2 w.2)
    rw [hf] at h5 ⊢
    exact h.run_of_reach hz h1 h3 he h5
  · have h5 := Nat.mul_div_cancel' (Nat.gcd_dvd_right z.2 w.2)
    rw [hf] at h5 ⊢
    exact h.run_of_reach hw h2 h4 he h5

end Erdos272.Plano.Raiz
