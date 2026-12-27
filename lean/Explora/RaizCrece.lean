import Explora.RaizPaga
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Defs

/- A set of up to nine sites, connected through the root, is reached from one site by two kinds of
   moves: adding the first missing multiple, or dividing a pitch by a prime. If the
   catalogue is closed under them, the thresholds hold for every such set. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X C : Finset ℚ} {c d e x y : ℚ} {p n l : List ℕ} {a b g i j k m q s : ℕ}
  {rs : List Rule} {r : Rule} {t : Tree} {F : ℕ → Bool}

/-! ### Functions for the moves -/

lemma first_sound : ∀ (f j : ℕ), j ≤ first m a f j ∧
    ∀ i, j ≤ i → i < first m a f j → bit m (a*i) = true := by
  intro f
  induction f with
  | zero => exact fun j ↦ ⟨le_refl j,fun i h1 h2 ↦ absurd h2 (Nat.not_lt.mpr h1)⟩
  | succ f ih =>
    intro j
    change j ≤ cnd (bit m (a*j)) (first m a f (j+1)) j ∧
      ∀ i, j ≤ i → i < cnd (bit m (a*j)) (first m a f (j+1)) j → bit m (a*i) = true
    rw [cnd_ite]
    split_ifs with h
    · obtain ⟨h1,h2⟩ := ih (j+1)
      refine ⟨by omega,fun i h3 h4 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le h3 with rfl|h5
      · exact h
      · exact h2 i h5 h4
    · exact ⟨le_refl j,fun i h1 h2 ↦ absurd h2 (Nat.not_lt.mpr h1)⟩

lemma grow_sound (h : grow m a F = true) : ∃ j, 1 ≤ j ∧
    (∀ i, 1 ≤ i → i < j → bit m (a*i) = true) ∧ bit m (a*j) ≠ true ∧ F (a*j) = true := by
  unfold grow at h
  rw [cnd_ite] at h
  split_ifs at h with h1
  exact ⟨_,(first_sound 9 1).1,(first_sound 9 1).2,h1,h⟩

lemma mem_mults : b ∈ mults s k l ↔ (∃ j, 1 ≤ j ∧ j ≤ k ∧ b = s*j) ∨ b ∈ l := by
  induction k with
  | zero =>
    exact ⟨Or.inr,fun h ↦ h.resolve_left fun ⟨j,h1,h2,_⟩ ↦ by omega⟩
  | succ k ih =>
    change b ∈ (s*(k+1))::mults s k l ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h|⟨j,h1,h2,h3⟩|h)
      exacts [Or.inl ⟨k+1,by omega,le_rfl,h⟩,Or.inl ⟨j,h1,by omega,h3⟩,Or.inr h]
    · rintro (⟨j,h1,h2,h3⟩|h)
      · rcases Nat.eq_or_lt_of_le h2 with rfl|h4
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨j,h1,by omega,h3⟩)
      · exact Or.inr (Or.inr h)

lemma length_mults : (mults s k l).length = k+l.length := by
  induction k with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change (mults s k l).length+1 = _
    omega

lemma nodup_mults (hs : 0 < s) (hl : l.Nodup) (hd : ∀ j, 1 ≤ j → j ≤ k → s*j ∉ l) :
    (mults s k l).Nodup := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    change ((s*(k+1))::mults s k l).Nodup
    refine List.nodup_cons.mpr ⟨fun h ↦ ?_,ih fun j h1 h2 ↦ hd j h1 (by omega)⟩
    rcases mem_mults.mp h with ⟨j,h1,h2,h3⟩|h1
    · have := Nat.eq_of_mul_eq_mul_left hs h3
      omega
    · exact hd (k+1) (by omega) le_rfl h1

lemma mem_fresh : b ∈ fresh m s k l ↔
    (∃ j, 1 ≤ j ∧ j ≤ k ∧ b = s*j ∧ bit m (s*j) ≠ true) ∨ b ∈ l := by
  induction k with
  | zero =>
    exact ⟨Or.inr,fun h ↦ h.resolve_left fun ⟨j,h1,h2,_⟩ ↦ by omega⟩
  | succ k ih =>
    change b ∈ cnd (bit m (s*(k+1))) (fresh m s k l) ((s*(k+1))::fresh m s k l) ↔ _
    rw [cnd_ite]
    split_ifs with h
    · rw [ih]
      refine or_congr_left ⟨fun ⟨j,h1,h2,h3⟩ ↦ ⟨j,h1,by omega,h3⟩,fun ⟨j,h1,h2,h3,h4⟩ ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le h2 with rfl|h5
      · exact absurd h h4
      · exact ⟨j,h1,by omega,h3,h4⟩
    · rw [List.mem_cons,ih]
      constructor
      · rintro (h1|⟨j,h1,h2,h3⟩|h1)
        exacts [Or.inl ⟨k+1,by omega,le_rfl,h1,h⟩,Or.inl ⟨j,h1,by omega,h3⟩,Or.inr h1]
      · rintro (⟨j,h1,h2,h3,h4⟩|h1)
        · rcases Nat.eq_or_lt_of_le h2 with rfl|h5
          · exact Or.inl h3
          · exact Or.inr (Or.inl ⟨j,h1,by omega,h3,h4⟩)
        · exact Or.inr (Or.inr h1)

lemma nodup_fresh (hs : 0 < s) (hl : l.Nodup) (hd : ∀ b ∈ l, bit m b = true) :
    (fresh m s k l).Nodup := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    change (cnd (bit m (s*(k+1))) (fresh m s k l) ((s*(k+1))::fresh m s k l)).Nodup
    rw [cnd_ite]
    split_ifs with h
    · exact ih
    · refine List.nodup_cons.mpr ⟨fun h1 ↦ ?_,ih⟩
      rcases mem_fresh.mp h1 with ⟨j,h2,h3,h4,_⟩|h2
      · have := Nat.eq_of_mul_eq_mul_left hs h4
        omega
      · exact h (hd _ h2)

lemma scale_eq (q : ℕ) (l : List ℕ) : scale q l = l.map fun a ↦ q*a := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (q*a)) ih

lemma mem_scale : b ∈ scale q l ↔ ∃ a ∈ l, b = q*a := by
  rw [scale_eq,List.mem_map]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ eq_comm

/-! ### One move -/

lemma sub_of (h0 : (0:ℚ) ∈ X) (hp : ∀ a ∈ p, c*(a:ℚ) ∈ X) (hn : ∀ a ∈ n, c*(-(a:ℚ)) ∈ X) :
    stretch c (sh p n) ⊆ X := by
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  rcases mem_sh.mp hw with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
  · simpa using h0
  · exact hp a ha
  · exact hn a ha

lemma pos_mem (hs : stretch c (sh p n) ⊆ X) (ha : a ∈ p) : c*(a:ℚ) ∈ X :=
  hs (mem_image_of_mem _ (mem_sh.mpr (Or.inr (Or.inl ⟨a,ha,rfl⟩))))

lemma neg_mem (hs : stretch c (sh p n) ⊆ X) (ha : a ∈ n) : c*(-(a:ℚ)) ∈ X :=
  hs (mem_image_of_mem _ (mem_sh.mpr (Or.inr (Or.inr ⟨a,ha,rfl⟩))))

/-- What is obtained from each move: the set pays or contains a larger closed shape. -/
def Gains (rs : List Rule) (t : Tree) (X : Finset ℚ) (i : ℕ) : Prop :=
  (∀ r ∈ rs, Pays r X) ∨ ∃ p n c, Fine rs t p n ∧ c ≠ 0 ∧ stretch c (sh p n) ⊆ X ∧ i < #(sh p n)

lemma okay_gains (hr : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k)
    (ht : allTree (entry rs t) t = true) (h9 : #X ≤ 9) (h : okay rs t p n = true)
    (hv : Valid p n) (hc : c ≠ 0) (hs : stretch c (sh p n) ⊆ X) (hi : i < #(sh p n)) :
    Gains rs t X i := by
  have h1 := card_le_card hs
  rw [card_stretch hc] at h1
  have h2 := hv.card
  have h3 : Nat.add (len p) (len n) = p.length+n.length := by rw [len_eq,len_eq]; rfl
  unfold okay at h
  rw [cnd_or,h3,ble_iff,cnd_ite] at h
  rcases h with h|h
  · omega
  split_ifs at h with h4
  · rw [beq_iff] at h4
    have h5 : stretch c (sh p n) = X := eq_of_subset_of_card_le hs (by rw [card_stretch hc]; omega)
    refine Or.inl fun r hm ↦ ?_
    rw [← h5,pays_stretch hc]
    exact hv.pays_of_heavy (hr r hm) hm h
  · obtain ⟨p',n',h5,h6|h6⟩ := known_fine hr ht hv h
    · exact Or.inr ⟨p',n',c,h5,hc,h6 ▸ hs,h6 ▸ hi⟩
    · exact Or.inr ⟨n',p',c,h5.swap,hc,h6 ▸ hs,h6 ▸ hi⟩

/-- Extension move: the pitch of the link is already a site of the shape. -/
lemma step_unit (hr : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k)
    (ht : allTree (entry rs t) t = true) (h0 : (0:ℚ) ∈ X) (h9 : #X ≤ 9) (hF : Fine rs t p n)
    (hc : c ≠ 0) (hs : stretch c (sh p n) ⊆ X) (hb : b ∈ p) {m : ℤ} (hm : Reach X (c*b) m)
    (hy : (m:ℚ)*(c*b) ∉ stretch c (sh p n)) : Gains rs t X #(sh p n) := by
  have hv := hF.valid
  have hb0 := hv.pos b hb
  obtain ⟨h1,h2⟩ := cnd_and.mp (every_iff.mp hF.here b hb)
  obtain ⟨h2,_⟩ := cnd_and.mp h2
  have hcard := hv.card
  rcases lt_trichotomy m 0 with hm0|rfl|hm0
  · obtain ⟨j,h3,h4,h5,h6⟩ := grow_sound h2
    obtain ⟨u,rfl⟩ : ∃ u : ℕ, m = -u := ⟨(-m).toNat,by omega⟩
    have hj : j ≤ u := by
      by_contra hlt
      have h7 := hv.bit_neg.mp (h4 u (by omega) (by omega))
      refine hy ?_
      have h8 : ((-(u:ℤ) : ℤ):ℚ)*(c*b) = c*(-((b*u : ℕ):ℚ)) := by push_cast; ring
      rw [h8]
      exact mem_image_of_mem _ h7
    have hnew : c*(-((b*j : ℕ):ℚ)) ∈ X := by
      have h8 := hm (-(j:ℤ)) (by omega)
      convert h8 using 1
      push_cast
      ring
    have hv' : Valid p ((b*j)::n) := by
      refine ⟨hv.pos,List.forall_mem_cons.mpr ⟨Nat.mul_pos hb0 h3,hv.neg⟩,hv.np,
        List.nodup_cons.mpr ⟨fun h7 ↦ h5 (bit_mask.mpr (Or.inr h7)),hv.nn⟩⟩
    refine okay_gains hr ht h9 h6 hv' hc
      (sub_of h0 (fun a ha ↦ pos_mem hs ha) (List.forall_mem_cons.mpr ⟨hnew,fun a ha ↦ neg_mem hs ha⟩)) ?_
    rw [hv'.card,hcard,List.length_cons]
    omega
  · refine absurd ?_ hy
    simpa using (zero_stretch hc).mpr zero_mem_sh
  · obtain ⟨j,h3,h4,h5,h6⟩ := grow_sound h1
    obtain ⟨u,rfl⟩ : ∃ u : ℕ, m = u := ⟨m.toNat,by omega⟩
    have hj : j ≤ u := by
      by_contra hlt
      have h7 := hv.bit_pos.mp (h4 u (by omega) (by omega))
      refine hy ?_
      have h8 : ((u:ℤ):ℚ)*(c*b) = c*((b*u : ℕ):ℚ) := by push_cast; ring
      rw [h8]
      exact mem_image_of_mem _ h7
    have hnew : c*((b*j : ℕ):ℚ) ∈ X := by
      have h8 := hm (j:ℤ) (by omega)
      convert h8 using 1
      push_cast
      ring
    have hv' : Valid ((b*j)::p) n := by
      refine ⟨List.forall_mem_cons.mpr ⟨Nat.mul_pos hb0 h3,hv.pos⟩,hv.neg,
        List.nodup_cons.mpr ⟨fun h7 ↦ h5 (bit_mask.mpr (Or.inr h7)),hv.np⟩,hv.nn⟩
    refine okay_gains hr ht h9 h6 hv' hc
      (sub_of h0 (List.forall_mem_cons.mpr ⟨hnew,fun a ha ↦ pos_mem hs ha⟩) (fun a ha ↦ neg_mem hs ha)) ?_
    rw [hv'.card,hcard,List.length_cons]
    omega

/-- A stretch of `k` steps occupies `k+1` sites. -/
lemma reach_card (hd : d ≠ 0) (h : Reach X d (k:ℤ)) : k+1 ≤ #X := by
  have h1 : #((range (k+1)).image fun j : ℕ ↦ (j:ℚ)*d) = k+1 := by
    rw [card_image_of_injective,card_range]
    intro i j hij
    exact_mod_cast mul_right_cancel₀ hd hij
  rw [← h1]
  refine card_le_card fun x hx ↦ ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hj
  exact_mod_cast h j (by omega)

/-- Division move: the site `a` is `q` steps away, `q` prime, and the pitch is missing from the shape. -/
lemma step_split (hr : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k)
    (ht : allTree (entry rs t) t = true) (h0 : (0:ℚ) ∈ X) (h9 : #X ≤ 9) (hF : Fine rs t p n)
    (hc : c ≠ 0) (hs : stretch c (sh p n) ⊆ X) (ha : a ∈ p) (hq : q.Prime)
    (he : c*a = q*e) (hm : Reach X e (q:ℤ)) (hy : e ∉ stretch c (sh p n)) :
    Gains rs t X #(sh p n) := by
  have hv := hF.valid
  have ha0 := hv.pos a ha
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hy ((zero_stretch hc).mpr zero_mem_sh)
  have hq8 : q ≤ 8 := by
    have := reach_card he0 hm
    omega
  have hq1 := hq.two_le
  have hmem : q ∈ [2,3,5,7] := by
    interval_cases q <;> first | decide | exact absurd hq (by decide)
  obtain ⟨_,h1⟩ := cnd_and.mp (every_iff.mp hF.here a ha)
  have h2 := every_iff.mp (cnd_and.mp h1).2 q hmem
  have hcard := hv.card
  unfold split at h2
  rw [cnd_ite] at h2
  split_ifs at h2 with h3
  · have h4 : q ∣ a := Nat.dvd_of_mod_eq_zero (beq_iff.mp h3)
    obtain ⟨s,rfl⟩ := h4
    have h5 : Nat.div (q*s) q = s := Nat.mul_div_cancel_left s hq.pos
    have hs0 : 0 < s := Nat.pos_of_mul_pos_left ha0
    have hes : e = c*s := by
      refine mul_left_cancel₀ hq0 ?_
      rw [← he]
      push_cast
      ring
    have hns : bit (mask p) s ≠ true := by
      intro h6
      exact hy (hes ▸ mem_image_of_mem _ (hv.bit_pos.mp h6))
    rw [h5] at h2
    have h6 := (cnd_or.mp h2).resolve_left hns
    have hv' : Valid (fresh (mask p) s (Nat.pred q) p) n := by
      refine ⟨fun b hb ↦ ?_,hv.neg,
        nodup_fresh hs0 hv.np fun b hb ↦ bit_mask.mpr (Or.inr hb),hv.nn⟩
      rcases mem_fresh.mp hb with ⟨j,h7,_,rfl,_⟩|h7
      · exact Nat.mul_pos hs0 h7
      · exact hv.pos b h7
    refine okay_gains hr ht h9 h6 hv' hc (sub_of h0 (fun b hb ↦ ?_) fun b hb ↦ neg_mem hs hb) ?_
    · rcases mem_fresh.mp hb with ⟨j,h7,h8,rfl,_⟩|h7
      · have h9 := hm (j:ℤ) (by rw [Nat.pred_eq_sub_one] at h8; omega)
        convert h9 using 1
        rw [hes]
        push_cast
        ring
      · exact pos_mem hs h7
    · refine card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨fun x hx ↦ ?_,fun h7 ↦ ?_⟩)
      · rcases mem_sh.mp hx with h7|⟨b,h7,h8⟩|h7
        · exact mem_sh.mpr (Or.inl h7)
        · exact mem_sh.mpr (Or.inr (Or.inl ⟨b,mem_fresh.mpr (Or.inr h7),h8⟩))
        · exact mem_sh.mpr (Or.inr (Or.inr h7))
      · refine hns (hv.bit_pos.mpr (h7 (mem_sh.mpr (Or.inr (Or.inl ⟨s,?_,rfl⟩)))))
        refine mem_fresh.mpr (Or.inl ⟨1,le_rfl,?_,(Nat.mul_one s).symm,by rwa [Nat.mul_one]⟩)
        rw [Nat.pred_eq_sub_one]
        omega
  · have h4 : ¬ q ∣ a := fun h5 ↦ h3 (beq_iff.mpr (Nat.mod_eq_zero_of_dvd h5))
    have hc' : c/q ≠ 0 := div_ne_zero hc hq0
    have hv' : Valid (mults a (Nat.pred q) (scale q p)) (scale q n) := by
      refine ⟨fun b hb ↦ ?_,fun b hb ↦ ?_,nodup_mults ha0 ?_ fun j h5 h6 h7 ↦ ?_,?_⟩
      · rcases mem_mults.mp hb with ⟨j,h7,_,rfl⟩|h7
        · exact Nat.mul_pos ha0 h7
        · obtain ⟨u,h8,rfl⟩ := mem_scale.mp h7
          exact Nat.mul_pos hq.pos (hv.pos u h8)
      · obtain ⟨u,h8,rfl⟩ := mem_scale.mp hb
        exact Nat.mul_pos hq.pos (hv.neg u h8)
      · rw [scale_eq]
        exact hv.np.map fun u v h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h
      · obtain ⟨u,_,h8⟩ := mem_scale.mp h7
        rcases hq.dvd_mul.mp (Dvd.intro u h8.symm) with h9|h9
        · exact h4 h9
        · have := Nat.le_of_dvd h5 h9
          rw [Nat.pred_eq_sub_one] at h6
          omega
      · rw [scale_eq]
        exact hv.nn.map fun u v h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h
    have hsub : stretch (c/q) (sh (mults a (Nat.pred q) (scale q p)) (scale q n)) ⊆ X := by
      refine sub_of h0 (fun b hb ↦ ?_) fun b hb ↦ ?_
      · rcases mem_mults.mp hb with ⟨j,h7,h8,rfl⟩|h7
        · have h9 := hm (j:ℤ) (by rw [Nat.pred_eq_sub_one] at h8; omega)
          convert h9 using 1
          have h10 : e = c*a/q := by rw [he]; field_simp
          rw [h10]
          push_cast
          ring
        · obtain ⟨u,h8,rfl⟩ := mem_scale.mp h7
          have h9 := pos_mem hs h8
          convert h9 using 1
          push_cast
          field_simp
      · obtain ⟨u,h8,rfl⟩ := mem_scale.mp hb
        have h9 := neg_mem hs h8
        convert h9 using 1
        push_cast
        field_simp
    have hlen : #(sh (mults a (Nat.pred q) (scale q p)) (scale q n)) = p.length+n.length+q := by
      rw [hv'.card,length_mults,scale_eq,scale_eq,List.length_map,List.length_map,
        Nat.pred_eq_sub_one]
      omega
    have h5 := card_le_card hsub
    rw [card_stretch hc',hlen] at h5
    have h6 := (cnd_or.mp h2).resolve_left fun h7 ↦ by
      rw [ble_iff,len_eq,len_eq] at h7
      change 10 ≤ p.length+n.length+q at h7
      omega
    exact okay_gains hr ht h9 h6 hv' hc' hsub (by rw [hlen,hcard]; omega)

end Erdos272.Plano.Raiz
