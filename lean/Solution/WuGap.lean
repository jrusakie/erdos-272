import Solution.WuGrid

namespace Erdos272.Wu
open Finset
open scoped Classical

structure Gap (x g : ℕ) (S : Row) (p c j : ℕ) : Prop where
  hp : p.Prime
  hsmall : p < c.minFac
  hc : 1 < c
  hj : 0 < j
  grid : Layer x g S c
  power : Layer x g S (p^j)
  missing : ¬Layer x g S (p^j*c)

variable {x g p c j k r b : ℕ} {S T : Row}

lemma gap_pair (hg : 0 < g) (hx : x ∈ S) (hy : x+g ∈ S)
    (hn : ¬∃ r, Principal x g S r) :
    ∃ r b, Layer x g S r ∧ Layer x g S b ∧ ¬Layer x g S (Nat.lcm r b) := by
  let D := (Icc 1 g).filter (Layer x g S)
  have he : ∀ t, t ∈ D ↔ Layer x g S t := by
    intro t
    refine ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h.1 hg,Nat.le_of_dvd hg h.1⟩,h⟩⟩
  have hh : D.Nonempty := ⟨1,(he _).mpr (layer_one hx hy)⟩
  let r := D.max' hh
  have hr := (he r).mp (max'_mem D hh)
  by_contra! h
  apply hn
  refine ⟨r,hr,?_⟩
  intro b hb
  have hl := h r b hr hb
  have hu : Nat.lcm r b ≤ r := le_max' D _ ((he _).mpr hl)
  have hv := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hl.1 hg) (Nat.dvd_lcm_left r b)
  have heq : Nat.lcm r b = r := by omega
  exact heq ▸ Nat.dvd_lcm_right r b

lemma power_lcm (hp : p.Prime) (hr : 0 < r) (hb : 0 < b)
    (hd : p^j ∣ Nat.lcm r b) : p^j ∣ r ∨ p^j ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_pos hr hb).ne',
    Nat.factorization_lcm hr.ne' hb.ne',Finsupp.sup_apply] at hd
  rw [hp.pow_dvd_iff_le_factorization hr.ne',hp.pow_dvd_iff_le_factorization hb.ne']
  exact le_max_iff.mp hd

lemma gap_exists (hg : 0 < g) (hx : x ∈ S) (hy : x+g ∈ S)
    (hn : ¬∃ r, Principal x g S r) : ∃ p c j, Gap x g S p c j := by
  obtain ⟨r,b,hr,hb,hl⟩ := gap_pair hg hx hy hn
  have he : ∃ i, i ∣ Nat.lcm r b ∧ ¬ Layer x g S i := ⟨_,dvd_refl _,hl⟩
  let m := Nat.find he
  have hm : m ∣ Nat.lcm r b ∧ ¬Layer x g S m := Nat.find_spec he
  have hm0 := Nat.pos_of_dvd_of_pos hm.1
    (Nat.lcm_pos (Nat.pos_of_dvd_of_pos hr.1 hg) (Nat.pos_of_dvd_of_pos hb.1 hg))
  have hm1 : m ≠ 1 := fun e ↦ hm.2 (e.symm ▸ layer_one hx hy)
  let p := m.minFac
  let j := m.factorization p
  let c := m / p^j
  have hp : p.Prime := Nat.minFac_prime hm1
  have hj : 0 < j := hp.factorization_pos_of_dvd hm0.ne' (Nat.minFac_dvd m)
  have hd : p^j ∣ m := Nat.ordProj_dvd m p
  have hpow : Layer x g S (p^j) := by
    rcases power_lcm hp (Nat.pos_of_dvd_of_pos hr.1 hg) (Nat.pos_of_dvd_of_pos hb.1 hg)
        (dvd_trans hd hm.1) with h|h
    · exact hr.down hg h
    · exact hb.down hg h
  have heq : p^j*c=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hc0 : 0 < c := Nat.ordCompl_pos p hm0.ne'
  have hc1 : c ≠ 1 := by
    intro e
    rw [e,mul_one] at heq
    exact hm.2 (heq ▸ hpow)
  have hcd : c ∣ m := Nat.ordCompl_dvd m p
  have hclt : c < m := by
    have hu := Nat.one_lt_pow hj.ne' hp.one_lt
    have := Nat.mul_lt_mul_of_pos_right hu hc0
    rw [one_mul,heq] at this
    exact this
  have hlc : Layer x g S c := by
    by_contra h
    have hle : m ≤ c := Nat.find_min' he ⟨dvd_trans hcd hm.1,h⟩
    omega
  have hmn : p ≤ c.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hc1).two_le
    (dvd_trans (Nat.minFac_dvd c) hcd)
  have hne : p ≠ c.minFac :=
    fun e ↦ Nat.not_dvd_ordCompl hp hm0.ne' (show p ∣ c by rw [e];exact Nat.minFac_dvd c)
  exact ⟨p,c,j,hp,lt_of_le_of_ne hmn hne,by omega,hj,hlc,hpow,by rw [heq];exact hm.2⟩

lemma Gap.contradiction (h : Gap x g S p c j) (h' : Gap x g T p c k)
    (hg : 0 < g) (hu : Good (S ∩ T)) (hle : j ≤ k) : False := by
  have hc := h.grid.both h'.grid
  have hq := h.power.both (h'.power.down hg (pow_dvd_pow _ hle))
  have hx : x ∈ S ∩ T := by simpa using hc.2 0 (Nat.zero_le _)
  have hy : x+g ∈ S ∩ T := by simpa [Nat.div_mul_cancel hc.1] using hc.2 _ le_rfl
  obtain ⟨u,ho,_⟩ := ap_order hg hu hx hy
  have hcop := h.hp.coprime_iff_not_dvd.mpr (fun hh ↦
    h.hsmall.not_ge (Nat.minFac_le_of_dvd h.hp.two_le hh))
  have ht := (hcop.pow_left j).mul_dvd_of_dvd_of_dvd (ho.2 _ hq) (ho.2 _ hc)
  exact h.missing ((ho.1.down hg ht).mono inter_subset_left)

lemma gap_unique (h : Gap x g S p c j) (h' : Gap x g T p c k)
    (hg : 0 < g) (hu : Good (S ∩ T)) : False := by
  rcases le_total j k with hl|hl
  · exact h.contradiction h' hg hu hl
  · exact h'.contradiction h hg (by rwa [inter_comm]) hl

end Erdos272.Wu
