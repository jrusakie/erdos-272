import Explora.RejaPoda

/- lem:orders of D. O'Keefe (grids.tex): in a terminal family the traces on the fixed span are
   grids, the order of an intersection is the gcd of the orders, and two primes appear. -/
namespace Erdos272.Reja
open Finset Erdos272.Star
open scoped Classical

variable {n x g k b m z i : ℕ} {T : Family} {A S U : Row}

lemma mem_runs {d : ℕ} : z ∈ Check.runs x d m ↔ ∃ j < m, x+d*j = z := by
  simp only [Check.runs,mem_image,mem_range]

lemma runs_zero : x ∈ Check.runs x g (k+1) := mem_runs.mpr ⟨0,Nat.succ_pos k,by simp⟩

lemma runs_one (hk : 1 ≤ k) : x+g ∈ Check.runs x g (k+1) := mem_runs.mpr ⟨1,by omega,by simp⟩

lemma runs_last : x+g*k ∈ Check.runs x g (k+1) := mem_runs.mpr ⟨k,Nat.lt_succ_self k,rfl⟩

/-- Legal rows through the fixed progression whose shared part is still crooked. -/
structure Terminal (n x g k : ℕ) (T : Family) : Prop where
  legal : IsArithInterSet n T
  gap : 0 < g
  long : 1 ≤ k
  base : ∀ S ∈ T, Check.runs x g (k+1) ⊆ S
  bent : ∀ S ∈ T, ¬ Good (core T (Check.runs x g (k+1)) S)

/-- Layers of the row `S`: those of its intersections with other rows. -/
noncomputable def lay (T : Family) (x g : ℕ) (S : Row) : Finset ℕ :=
  g.divisors.filter fun b ↦ ∃ U ∈ T, U ≠ S ∧ Wu.Layer x g (S ∩ U) b

/-- The order `r_S = lcm D_S`. -/
noncomputable def ord (T : Family) (x g : ℕ) (S : Row) : ℕ := (lay T x g S).lcm id

/-- All the layers of the family. -/
noncomputable def lays (T : Family) (x g : ℕ) : Finset ℕ := T.biUnion (lay T x g)

lemma mem_lay (hg : 0 < g) :
    b ∈ lay T x g S ↔ ∃ U ∈ T, U ≠ S ∧ Wu.Layer x g (S ∩ U) b := by
  rw [lay,mem_filter]
  exact ⟨fun h ↦ h.2,fun h ↦ ⟨Nat.mem_divisors.mpr ⟨by obtain ⟨_,_,_,h⟩ := h; exact h.1,hg.ne'⟩,h⟩⟩

lemma ord_dvd : ord T x g S ∣ g :=
  Finset.lcm_dvd fun _ h ↦ Nat.dvd_of_mem_divisors (mem_filter.mp h).1

lemma lay_ord (h : b ∈ lay T x g S) : b ∣ ord T x g S := Finset.dvd_lcm (f:=id) h

lemma lay_down (hg : 0 < g) (h : b ∈ lay T x g S) (hm : m ∣ b) : m ∈ lay T x g S := by
  obtain ⟨U,hU,hn,hl⟩ := (mem_lay hg).mp h
  exact (mem_lay hg).mpr ⟨U,hU,hn,hl.down hg hm⟩

lemma pow_lcm {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {s : Finset ℕ} (hs : ∀ b ∈ s, 0 < b)
    (h : p^a ∣ s.lcm id) : ∃ b ∈ s, p^a ∣ b := by
  induction s using Finset.induction_on with
  | empty =>
    rw [lcm_empty,Nat.dvd_one] at h
    have := Nat.one_lt_pow ha.ne' hp.one_lt
    omega
  | insert b s _ ih =>
    rw [lcm_insert,lcm_eq_nat_lcm] at h
    have h0 : s.lcm id ≠ 0 := fun h ↦ by
      obtain ⟨c,hc,he⟩ := (Finset.lcm_eq_zero_iff (f:=id)).mp h
      exact (hs c (mem_insert_of_mem hc)).ne' he
    rcases Wu.power_lcm hp (hs b (mem_insert_self _ _)) (Nat.pos_of_ne_zero h0) h with h|h
    · exact ⟨b,mem_insert_self _ _,h⟩
    · obtain ⟨c,hc,h⟩ := ih (fun c hc ↦ hs c (mem_insert_of_mem hc)) h
      exact ⟨c,mem_insert_of_mem hc,h⟩

/-- A layer in the first gap fills the whole span, because the row is a progression. -/
lemma long_layer (hg : 0 < g) (hk : 1 ≤ k) (hU : Good U) (hA : Check.runs x g (k+1) ⊆ U)
    (hb : Wu.Layer x g U b) (hi : i ≤ k*b) : x+g/b*i ∈ U := by
  obtain ⟨r,hr,hp⟩ := Wu.ap_order hg hU (hA runs_zero) (hA (runs_one hk))
  obtain ⟨c,hc⟩ := Nat.div_dvd_div_left hr.1.1 (hr.2 b hb)
  have hd := Wu.pitch_pos hg hr.1.1
  have h1 := Nat.mul_le_mul_left (g/b) hi
  have h2 : g/b*(k*b) = k*g := by rw [Nat.mul_left_comm,Nat.div_mul_cancel hb.1]
  rw [h2] at h1
  rcases hp _ (hA runs_last) with ⟨j,hj,h⟩|⟨j,hj,h⟩
  · rw [Nat.mul_comm g k] at hj
    rw [show g/b*i = 0 by omega,Nat.add_zero]
    simpa using h 0 (Nat.zero_le _)
  · rw [hc,Nat.mul_assoc]
    refine h _ (Nat.le_of_mul_le_mul_left (c:=g/r) ?_ hd)
    rw [← Nat.mul_assoc,← hc,Nat.add_left_cancel hj,Nat.mul_comm g k]
    exact h1

/-- The sites common to two rows are not private. -/
lemma core_meet (hS : S ∈ T) (hU : U ∈ T) (hn : S ≠ U) : S ∩ U = core T A S ∩ core T A U := by
  ext z
  simp only [mem_inter,mem_core]
  exact ⟨fun hz ↦ ⟨⟨hz.1,Or.inr ⟨U,hU,hn.symm,hz.2⟩⟩,hz.2,Or.inr ⟨S,hS,hn,hz.1⟩⟩,
    fun hz ↦ ⟨hz.1.1,hz.2.1⟩⟩

lemma lays_pos : ∀ b ∈ lays T x g, 0 < b := fun _ hb ↦ by
  obtain ⟨S,_,hb⟩ := mem_biUnion.mp hb
  exact Nat.pos_of_mem_divisors (mem_filter.mp hb).1

namespace Terminal
variable (h : Terminal n x g k T)
include h

lemma base_core (hS : S ∈ T) : Check.runs x g (k+1) ⊆ core T (Check.runs x g (k+1)) S :=
  fun _ hz ↦ mem_core.mpr ⟨h.base S hS hz,Or.inl hz⟩

/-- No row is alone. -/
lemma other (hS : S ∈ T) : ∃ U ∈ T, U ≠ S := by
  by_contra! hn
  refine h.bent S hS ?_
  have he : core T (Check.runs x g (k+1)) S = Check.runs x g (k+1) := by
    refine Subset.antisymm (fun z hz ↦ ?_) (h.base_core hS)
    rcases (mem_core.mp hz).2 with hz|⟨U,hU,hne,_⟩
    · exact hz
    · exact (hne (hn U hU)).elim
  rw [he]
  exact Diagram.run_good _ h.gap (Nat.succ_pos k)

lemma shared (hS : S ∈ T) (hz : z ∈ core T (Check.runs x g (k+1)) S) :
    ∃ U ∈ T, U ≠ S ∧ z ∈ S ∩ U := by
  obtain ⟨hz,h1|⟨U,hU,hn,h1⟩⟩ := mem_core.mp hz
  · obtain ⟨U,hU,hn⟩ := h.other hS
    exact ⟨U,hU,hn,mem_inter.mpr ⟨hz,h.base U hU h1⟩⟩
  · exact ⟨U,hU,hn,mem_inter.mpr ⟨hz,h1⟩⟩

lemma base_meet (hS : S ∈ T) (hU : U ∈ T) : Check.runs x g (k+1) ⊆ S ∩ U :=
  subset_inter (h.base S hS) (h.base U hU)

/-- The gcd rule: the intersection of two rows has order `gcd(r_S,r_U)`. -/
lemma principal (hS : S ∈ T) (hU : U ∈ T) (hn : S ≠ U) :
    Wu.Principal x g (S ∩ U) (Nat.gcd (ord T x g S) (ord T x g U)) ∧
    ∀ z ∈ S ∩ U, path x (g/Nat.gcd (ord T x g S) (ord T x g U)) (S ∩ U) z := by
  have hA := h.base_meet hS hU
  obtain ⟨m,hm,hp⟩ := Wu.ap_order h.gap (h.legal.2 hS hU hn)
    (hA runs_zero) (hA (runs_one h.long))
  have h1 : m ∣ ord T x g S := lay_ord ((mem_lay h.gap).mpr ⟨U,hU,hn.symm,hm.1⟩)
  have h2 : m ∣ ord T x g U := lay_ord ((mem_lay h.gap).mpr ⟨S,hS,hn,inter_comm S U ▸ hm.1⟩)
  have hpos : ∀ V : Row, ∀ b ∈ lay T x g V, 0 < b := fun V b hb ↦
    Nat.pos_of_mem_divisors (mem_filter.mp hb).1
  have h3 : Nat.gcd (ord T x g S) (ord T x g U) ∣ m := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p a hpr ha ↦ ?_
    rcases Nat.eq_zero_or_pos a with rfl|ha0
    · rw [pow_zero]; exact one_dvd _
    obtain ⟨b,hb,hbd⟩ := pow_lcm hpr ha0 (hpos S) (ha.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨c,hc,hcd⟩ := pow_lcm hpr ha0 (hpos U) (ha.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨_,_,_,h4⟩ := (mem_lay h.gap).mp (lay_down h.gap hb hbd)
    obtain ⟨_,_,_,h5⟩ := (mem_lay h.gap).mp (lay_down h.gap hc hcd)
    exact hm.2 _ ((h4.mono inter_subset_left).both (h5.mono inter_subset_left))
  have he := Nat.dvd_antisymm (Nat.dvd_gcd h1 h2) h3
  rw [← he]
  exact ⟨hm,hp⟩

lemma gcd_lay (hS : S ∈ T) (hU : U ∈ T) (hn : S ≠ U) :
    Nat.gcd (ord T x g S) (ord T x g U) ∈ lay T x g S :=
  (mem_lay h.gap).mpr ⟨U,hU,hn.symm,(h.principal hS hU hn).1.1⟩

/-- `D_S = {b ∈ D : b ∣ r_S}`. -/
lemma lay_iff (hS : S ∈ T) : b ∈ lay T x g S ↔ b ∈ lays T x g ∧ b ∣ ord T x g S := by
  refine ⟨fun hb ↦ ⟨mem_biUnion.mpr ⟨S,hS,hb⟩,lay_ord hb⟩,fun ⟨hb,hd⟩ ↦ ?_⟩
  obtain ⟨U,hU,hb⟩ := mem_biUnion.mp hb
  by_cases hn : S = U
  · exact hn ▸ hb
  · exact lay_down h.gap (h.gcd_lay hS hU hn) (Nat.dvd_gcd hd (lay_ord hb))

lemma lays_down : ∀ b ∈ lays T x g, ∀ a, a ∣ b → a ∈ lays T x g := fun _ hb _ ha ↦ by
  obtain ⟨S,hS,hb⟩ := mem_biUnion.mp hb
  exact mem_biUnion.mpr ⟨S,hS,lay_down h.gap hb ha⟩

omit h in
lemma closed_sub : ∀ b ∈ lays T x g, b ∣ g := fun _ hb ↦ by
  obtain ⟨S,_,hb⟩ := mem_biUnion.mp hb
  exact Nat.dvd_of_mem_divisors (mem_filter.mp hb).1

/-- Every layer fills the whole span in the intersection of two distinct rows. -/
lemma full (hb : b ∈ lays T x g) : ∃ S ∈ T, ∃ U ∈ T, S ≠ U ∧ Wu.Layer x g (S ∩ U) b ∧
    ∀ i ≤ k*b, x+g/b*i ∈ S ∩ U := by
  obtain ⟨S,hS,hb⟩ := mem_biUnion.mp hb
  obtain ⟨U,hU,hn,hl⟩ := (mem_lay h.gap).mp hb
  exact ⟨S,hS,U,hU,hn.symm,hl,fun i hi ↦ long_layer h.gap h.long (h.legal.2 hS hU hn.symm)
    (h.base_meet hS hU) hl hi⟩

lemma core_board (hS : S ∈ T) : core T (Check.runs x g (k+1)) S ⊆ Icc 1 n :=
  core_sub.trans (mem_powerset.mp (h.legal.1 hS))

/-- At least two primes appear: otherwise the row of smallest order would be a progression. -/
lemma two (hT : T.Nonempty) :
    ∃ p ∈ lays T x g, ∃ r ∈ lays T x g, p.Prime ∧ r.Prime ∧ p ≠ r := by
  by_contra! hn
  obtain ⟨p,hp⟩ : ∃ p, p.Prime ∧ ∀ r ∈ lays T x g, r.Prime → r = p := by
    by_cases h1 : ∃ p ∈ lays T x g, p.Prime
    · obtain ⟨p,h1,h2⟩ := h1
      exact ⟨p,h2,fun r hr hr' ↦ hn r hr p h1 hr' h2⟩
    · push Not at h1
      exact ⟨2,Nat.prime_two,fun r hr hr' ↦ (h1 r hr hr').elim⟩
  have hpos : ∀ S, ord T x g S ≠ 0 := fun S he ↦ by
    have h1 := ord_dvd (T:=T) (x:=x) (g:=g) (S:=S)
    rw [he,zero_dvd_iff] at h1
    exact h.gap.ne' h1
  have hpow : ∀ S ∈ T, ∃ j, ord T x g S = p^j := fun S hS ↦
    ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (hpos S) fun {q} hq hd ↦ by
      obtain ⟨b,hb,hd⟩ := pow_lcm hq one_pos (s:=lay T x g S)
        (fun b hb ↦ Nat.pos_of_mem_divisors (mem_filter.mp hb).1) (by rwa [pow_one])
      rw [pow_one] at hd
      exact hp.2 q (mem_biUnion.mpr ⟨S,hS,lay_down h.gap hb hd⟩) hq⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image T (ord T x g) hT
  have hdiv : ∀ U ∈ T, ord T x g S ∣ ord T x g U := fun U hU ↦ by
    obtain ⟨i,hi⟩ := hpow S hS
    obtain ⟨j,hj⟩ := hpow U hU
    have h1 := hm U hU
    rw [hi,hj] at h1 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.1.one_lt).mp h1)
  have hx : x ∈ core T (Check.runs x g (k+1)) S :=
    h.base_core hS runs_zero
  have hy : x+g ∈ core T (Check.runs x g (k+1)) S :=
    h.base_core hS (runs_one h.long)
  have hd := Wu.pitch_pos h.gap (ord_dvd (T:=T) (x:=x) (S:=S))
  have hall : ∀ z ∈ core T (Check.runs x g (k+1)) S,
      path x (g/ord T x g S) (core T (Check.runs x g (k+1)) S) z := fun z hz ↦ by
    obtain ⟨U,hU,hne,hz⟩ := h.shared hS hz
    have h1 := (h.principal hS hU hne.symm).2 z hz
    rw [Nat.gcd_eq_left (hdiv U hU),core_meet (A:=Check.runs x g (k+1)) hS hU hne.symm] at h1
    exact Wu.path_mono h1 inter_subset_left
  obtain ⟨l,a,hl,_,_,he⟩ := paths_grid (h.core_board hS) hx hy (by have := h.gap; omega) hd hall
  exact h.bent S hS (he.symm ▸ Wu.grid_good hd hl)

/-- **lem:orders**, in the form used by `Rejilla`. -/
theorem closed (hT : T.Nonempty) : Closed g (lays T x g) where
  sub := fun b hb ↦ by
    obtain ⟨S,_,hb⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hb).1
  down := h.lays_down
  two := h.two hT

end Terminal
end Erdos272.Reja
