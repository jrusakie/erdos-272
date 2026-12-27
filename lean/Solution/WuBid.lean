import Solution.WuGap

namespace Erdos272.Wu
open Finset Erdos272.Star
open scoped Classical

variable {F : Family} {x g n z r s u t p : ℕ} {S T U : Row}

def valTwo (r : ℕ) := r.factorization 2

lemma val_le (hd : u ∣ r) (hr : 0 < r) : valTwo u ≤ valTwo r :=
  (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hd hr).ne' hr.ne').mpr hd 2

lemma val_gcd (hr : 0 < r) (hs : 0 < s) (h : valTwo r ≤ valTwo s) :
    valTwo r ≤ valTwo (Nat.gcd r s) := by
  unfold valTwo at *
  rw [Nat.factorization_gcd hr.ne' hs.ne',Finsupp.inf_apply]
  exact le_inf le_rfl h

lemma odd_extension (hr : 0 < r) (hd : u ∣ r) (hu : u ≠ r) (hv : valTwo r ≤ valTwo u) :
    ∃ p, p ∈ oddDivisors (u*p) ∧ u*p ∣ r ∧ u < u*p := by
  obtain ⟨k,hk⟩ := hd
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos ⟨k,hk⟩ hr
  have hk0 : 0 < k := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at hk;omega
  have hk1 : k ≠ 1 := by intro e;rw [e,mul_one] at hk;omega
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hn : p ≠ 2 := by
    intro he
    have hh := Nat.prime_two.factorization_pos_of_dvd hk0.ne' (he ▸ hpk)
    unfold valTwo at hv
    rw [hk,Nat.factorization_mul hu0.ne' hk0.ne',Finsupp.add_apply] at hv
    omega
  have hl := Nat.mul_lt_mul_of_pos_left hp.one_lt hu0
  rw [mul_one] at hl
  refine ⟨p,mem_erase.mpr ⟨hn,hp.mem_primeFactors (dvd_mul_left _ _) (by omega)⟩,?_,hl⟩
  rw [hk]
  exact Nat.mul_dvd_mul_left u hpk

def Bid (F : Family) (x g : ℕ) (S : Row) (z r u : ℕ) : Prop :=
  u ∣ r ∧ valTwo r ≤ valTwo u ∧ ∃ T ∈ F, S ≠ T ∧ z ∈ T ∧ Layer x g T u

lemma path_mono (h : path x g S z) (hs : S ⊆ T) : path x g T z := by
  rcases h with ⟨k,hk,h⟩|⟨k,hk,h⟩
  · exact Or.inl ⟨k,hk,fun i hi ↦ hs (h i hi)⟩
  · exact Or.inr ⟨k,hk,fun i hi ↦ hs (h i hi)⟩

lemma layer_anchors (h : Layer x g S r) : x ∈ S ∧ x+g ∈ S :=
  ⟨by simpa using h.2 0 (Nat.zero_le _),by simpa [Nat.div_mul_cancel h.1] using h.2 _ le_rfl⟩

lemma principal_meet (hg : 0 < g) (ho : Principal x g S r)
    (hu : Good (S ∩ T)) (hd : u ∣ r) (ht : Layer x g T u) :
    ∃ t, u ∣ t ∧ t ∣ r ∧ Layer x g T t ∧ ∀ z ∈ S ∩ T, path x (g/t) S z := by
  have hb := (ho.1.down hg hd).both ht
  obtain ⟨hx,hy⟩ := layer_anchors hb
  obtain ⟨t,he,hp⟩ := ap_order hg hu hx hy
  exact ⟨t,he.2 u hb,ho.2 _ (he.1.mono inter_subset_left),he.1.mono inter_subset_right,
    fun z hz ↦ path_mono (hp z hz) inter_subset_left⟩

lemma winning (hf : IsArithInterSet n F) (hg : 0 < g) (hs : S ∈ F)
    (ho : Principal x g S r) (hz : z ∈ S) (hn : ¬ path x (g/r) S z)
    (he : ∃ t, Bid F x g S z r t) :
    ∃ u p, p ∈ oddDivisors (u*p) ∧ u*p ∣ r ∧ u < u*p ∧ valTwo r ≤ valTwo u ∧
       path x (g/u) S z ∧ ∀ t, Bid F x g S z r t → t ≤ u := by
  let D := (Icc 1 r).filter (Bid F x g S z r)
  have hr := Nat.pos_of_dvd_of_pos ho.1.1 hg
  have hd : ∀ t, t ∈ D ↔ Bid F x g S z r t := by
    intro t
    exact ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hr,Nat.le_of_dvd hr h.1⟩,h⟩⟩
  obtain ⟨t,ht⟩ := he
  have hh : D.Nonempty := ⟨_,(hd _).mpr ht⟩
  let u := D.max' hh
  have hmax : ∀ t, Bid F x g S z r t → t ≤ u := fun t h ↦ le_max' D _ ((hd _).mpr h)
  obtain ⟨hur,hv,T,hT,hne,hzt,hTu⟩ := (hd u).mp (max'_mem D hh)
  obtain ⟨v,h1,h2,h3,h4⟩ := principal_meet hg ho (hf.2 hs hT hne) hur hTu
  have hv0 := Nat.pos_of_dvd_of_pos h2 hr
  have hvu := hmax v ⟨h2,hv.trans (val_le h1 hv0),T,hT,hne,hzt,h3⟩
  have heq : v = u := le_antisymm hvu (Nat.le_of_dvd hv0 h1)
  have hp : path x (g/u) S z := heq ▸ h4 z (mem_inter.mpr ⟨hz,hzt⟩)
  have hn' : u ≠ r := fun e ↦ hn (e ▸ hp)
  obtain ⟨p,hp',hpd,hpu⟩ := odd_extension hr hur hn' hv
  exact ⟨u,p,hp',hpd,hpu,hv,hp,hmax⟩

end Erdos272.Wu
