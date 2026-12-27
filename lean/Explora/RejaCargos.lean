import Explora.RejaCapas
import Explora.RejaElige

/- The charges of a terminal family (lem:grid of D. O'Keefe, grids.tex): each nonprincipal row has
   its missing divisor in `∂D`, and each principal row chooses its units outside its run. -/
namespace Erdos272.Reja
open Finset Erdos272.Star
open scoped Classical

variable {n x g k q b y z : ℕ} {T V : Family} {S U : Row} {ω : ℕ → ℕ} {c : Row → ℕ}

/-- Principal rows: their order is one of their layers. -/
noncomputable def prin (T : Family) (x g : ℕ) : Family := T.filter fun S ↦ ord T x g S ∈ lay T x g S

lemma lcm_lays_dvd : (lays T x g).lcm id ∣ g :=
  Finset.lcm_dvd fun _ hb ↦ by
    obtain ⟨S,_,hb⟩ := mem_biUnion.mp hb
    exact Nat.dvd_of_mem_divisors (mem_filter.mp hb).1

lemma ord_lcm (hS : S ∈ T) : ord T x g S ∣ (lays T x g).lcm id :=
  Finset.lcm_dvd fun _ hb ↦ Finset.dvd_lcm (f:=id) (mem_biUnion.mpr ⟨S,hS,hb⟩)

namespace Terminal

/-- The missing divisor of a nonprincipal row, minimal under divisibility. -/
lemma missing (h : Terminal n x g k T) (hS : S ∈ T) (hn : ord T x g S ∉ lay T x g S) :
    ∃ b ∈ rim (lays T x g), b ∣ ord T x g S := by
  have h0 : ord T x g S ≠ 0 := fun he ↦ by
    have h1 := ord_dvd (T:=T) (x:=x) (g:=g) (S:=S)
    rw [he,zero_dvd_iff] at h1
    exact h.gap.ne' h1
  have h1 : ((ord T x g S).divisors.filter (· ∉ lays T x g)).Nonempty :=
    ⟨_,mem_filter.mpr ⟨Nat.mem_divisors_self _ h0,fun hh ↦ hn ((h.lay_iff hS).mpr ⟨hh,dvd_rfl⟩)⟩⟩
  obtain ⟨b,hb,hm⟩ := exists_min_image _ id h1
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hd := Nat.dvd_of_mem_divisors hb
  refine ⟨b,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans (ord_lcm hS),fun he ↦ ?_⟩,hb',fun a ha ↦ ?_⟩,hd⟩
  · have h2 := lcm_lays_dvd (T:=T) (x:=x) (g:=g)
    rw [he,zero_dvd_iff] at h2
    exact h.gap.ne' h2
  · obtain ⟨h3,h4⟩ := Nat.mem_properDivisors.mp ha
    by_contra ha'
    exact h4.not_ge (hm a (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h3.trans hd,h0⟩,ha'⟩))

/-- A divisor of two orders is a layer. -/
lemma common (h : Terminal n x g k T) (hS : S ∈ T) (hU : U ∈ T) (hn : S ≠ U)
    (h1 : b ∣ ord T x g S) (h2 : b ∣ ord T x g U) : b ∈ lays T x g :=
  h.lays_down _ (mem_biUnion.mpr ⟨S,hS,h.gcd_lay hS hU hn⟩) _ (Nat.dvd_gcd h1 h2)

/-- The nonprincipal rows of `V` cost `q` each, with distinct missing divisors that do not divide
    the orders of the rows outside `V`. -/
lemma rim_charge (h : Terminal n x g k T) (hV : V ⊆ T) (hc : ∀ S ∈ V, c S ≤ q) (R : ℕ → Prop)
    [DecidablePred R]
    (hR : ∀ S ∈ V, ∀ b, b ∣ ord T x g S → b ∉ lays T x g → R b) :
    ∑ S ∈ V.filter (· ∉ prin T x g), c S ≤ q*#((rim (lays T x g)).filter R) := by
  have h1 : ∀ S ∈ V.filter (· ∉ prin T x g), ∃ b ∈ (rim (lays T x g)).filter R, b ∣ ord T x g S := by
    intro S hS
    obtain ⟨hS,hn⟩ := mem_filter.mp hS
    obtain ⟨b,hb,hd⟩ := h.missing (hV hS) fun hh ↦ hn (mem_filter.mpr ⟨hV hS,hh⟩)
    exact ⟨b,mem_filter.mpr ⟨hb,hR S hS b hd (mem_filter.mp hb).2.1⟩,hd⟩
  choose! f hf hd using h1
  refine (sum_le_card_nsmul _ _ q fun S hS ↦ hc S (mem_filter.mp hS).1).trans ?_
  rw [smul_eq_mul,Nat.mul_comm]
  refine Nat.mul_le_mul_left q (card_le_card_of_injOn f hf fun S hS U hU he ↦ ?_)
  by_contra hn
  have h2 := hd U hU
  rw [← he] at h2
  exact (mem_filter.mp (mem_filter.mp (hf S hS)).1).2.1 (h.common (hV (mem_filter.mp hS).1)
    (hV (mem_filter.mp hU).1) hn (hd S hS) h2)

variable (h : Terminal n x g k T)
include h

/-- The grid of a principal row fills the whole span. -/
lemma prin_run (hS : S ∈ prin T x g) {i : ℕ} (hi : i ≤ k*ord T x g S) :
    x+g/ord T x g S*i ∈ core T (Check.runs x g (k+1)) S := by
  obtain ⟨hS,ho⟩ := mem_filter.mp hS
  obtain ⟨U,hU,hn,hl⟩ := (mem_lay h.gap).mp ho
  have h1 := long_layer h.gap h.long (h.legal.2 hS hU hn.symm) (h.base_meet hS hU) hl hi
  rw [core_meet (A:=Check.runs x g (k+1)) hS hU hn.symm] at h1
  exact (mem_inter.mp h1).1

/-- The shared sites outside the principal run are exterior. -/
lemma prin_out (hS : S ∈ prin T x g) (hz : z ∈ core T (Check.runs x g (k+1)) S)
    (hp : ¬ path x (g/ord T x g S) (core T (Check.runs x g (k+1)) S) z) : z < x ∨ x+k*g < z := by
  by_contra! hh
  refine hp (Or.inr ?_)
  have hS' := (mem_filter.mp hS).1
  have hd := Wu.pitch_pos h.gap (ord_dvd (T:=T) (x:=x) (S:=S))
  obtain ⟨U,hU,hn,hz'⟩ := h.shared hS' hz
  obtain ⟨t,ht⟩ := Nat.div_dvd_div_left (ord_dvd (T:=T) (x:=x) (S:=S))
    (Nat.gcd_dvd_left (ord T x g S) (ord T x g U))
  rcases (h.principal hS' hU hn.symm).2 z hz' with ⟨i,hi,_⟩|⟨i,hi,_⟩
  · refine ⟨0,by omega,fun j hj ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero hj]
    exact h.prin_run hS (Nat.zero_le _)
  · rw [ht,Nat.mul_assoc] at hi
    refine ⟨t*i,hi,fun j hj ↦ h.prin_run hS (hj.trans (Nat.le_of_mul_le_mul_left (c:=g/ord T x g S) ?_ hd))⟩
    rw [Nat.mul_left_comm (g/ord T x g S) k,Nat.div_mul_cancel ord_dvd]
    omega

/-- The principal rows of `V` choose `c S` units each. -/
lemma choice (hV : V ⊆ T) (hc : ∀ S ∈ V, c S ≤ q)
    (hk : ∀ S ∈ V, ∀ P ⊆ core T (Check.runs x g (k+1)) S, Check.runs x g (k+1) ⊆ P → Good P →
      c S ≤ ∑ z ∈ core T (Check.runs x g (k+1)) S \ P, ω z) :
    ∃ σ : Row → ℕ → ℕ, Choice x g k q (lays T x g) (V.filter (· ∈ prin T x g))
      (core T (Check.runs x g (k+1))) (ord T x g) σ ω ∧
      ∀ S ∈ V.filter (· ∈ prin T x g), ∑ z ∈ core T (Check.runs x g (k+1)) S, σ S z = c S := by
  have h1 : ∀ S ∈ V.filter (· ∈ prin T x g), ∃ σ : ℕ → ℕ, (∀ z, σ z ≤ ω z) ∧
      (∀ z, σ z ≠ 0 → z ∈ loose (core T (Check.runs x g (k+1)) S) x (g/ord T x g S)) ∧
      ∑ z ∈ core T (Check.runs x g (k+1)) S, σ z = c S := by
    intro S hS
    obtain ⟨hS,hp⟩ := mem_filter.mp hS
    have hd := Wu.pitch_pos h.gap (ord_dvd (T:=T) (x:=x) (S:=S))
    have h0 := Nat.pos_of_dvd_of_pos (ord_dvd (T:=T) (x:=x) (S:=S)) h.gap
    have h2 : x+g/ord T x g S ∈ core T (Check.runs x g (k+1)) S := by
      have := h.prin_run hp (i:=1) (Nat.mul_pos h.long h0)
      rwa [Nat.mul_one] at this
    have h3 : Check.runs x g (k+1) ⊆ axis (core T (Check.runs x g (k+1)) S) x (g/ord T x g S) := by
      intro z hz
      refine mem_filter.mpr ⟨h.base_core (hV hS) hz,Or.inr ?_⟩
      obtain ⟨j,hj,rfl⟩ := mem_runs.mp hz
      have h4 : g/ord T x g S*(ord T x g S*j) = g*j := by
        rw [← Nat.mul_assoc,Nat.div_mul_cancel ord_dvd]
      refine ⟨ord T x g S*j,by rw [h4],fun i hi ↦ h.prin_run hp (hi.trans ?_)⟩
      rw [Nat.mul_comm k]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨σ,h4,h5,h6⟩ := spread ω (loose (core T (Check.runs x g (k+1)) S) x (g/ord T x g S)) (c S)
      (hk S hS _ (axis_sub _ _ _) h3
        (axis_good hd (h.core_board (hV hS)) (h.base_core (hV hS) runs_zero) h2))
    refine ⟨σ,h4,h5,?_⟩
    rw [← h6]
    refine (sum_subset sdiff_subset fun z _ hz ↦ ?_).symm
    by_contra h7
    exact hz (h5 z h7)
  choose! σ h2 h3 h4 using h1
  refine ⟨σ,⟨h.lays_down,lays_pos,fun S hS ↦ ?_,fun S hS U hU hn z hz ↦ ?_,fun S hS z hz h0 ↦ ?_,
    fun S hS z _ ↦ h2 S hS z,fun S hS ↦ (h4 S hS).le.trans (hc S (mem_filter.mp hS).1)⟩,h4⟩
  · obtain ⟨hS,hp⟩ := mem_filter.mp hS
    exact mem_biUnion.mpr ⟨S,hV hS,(mem_filter.mp hp).2⟩
  · have hS := hV (mem_filter.mp hS).1
    have hU := hV (mem_filter.mp hU).1
    rw [← core_meet hS hU hn] at hz ⊢
    exact (h.principal hS hU hn).2 z hz
  · have h5 : ¬ path x (g/ord T x g S) (core T (Check.runs x g (k+1)) S) z := fun hp ↦
      (mem_sdiff.mp (h3 S hS z h0)).2 (mem_filter.mpr ⟨hz,hp⟩)
    exact ⟨h.prin_out (mem_filter.mp hS).2 hz h5,h5⟩

/-- The sites of a layer lie in two rows and, if the layer does not divide the order of `S₀`, outside `S₀`. -/
lemma inner_core (hb : b ∈ lays T x g) (hz : z ∈ inner x g k b) :
    ∃ S ∈ T, ∃ U ∈ T, S ≠ U ∧ z ∈ S ∩ U ∧ (∀ S₀ ∈ T, z ∈ S₀ → b ∣ ord T x g S₀) := by
  obtain ⟨S,hS,U,hU,hn,_,hl⟩ := h.full hb
  have hbg : b ∣ g := (mem_filter.mp ((mem_biUnion.mp hb).choose_spec.2)).1 |> Nat.dvd_of_mem_divisors
  obtain ⟨i,hi,hc,rfl⟩ := mem_inner.mp hz
  have hz' := hl i hi.le
  refine ⟨S,hS,U,hU,hn,hz',fun S₀ hS₀ h0 ↦ ?_⟩
  obtain ⟨W,hW,hne,hzW⟩ : ∃ W ∈ T, S₀ ≠ W ∧ x+g/b*i ∈ W := by
    by_cases he : S₀ = S
    · exact ⟨U,hU,he ▸ hn,(mem_inter.mp hz').2⟩
    · exact ⟨S,hS,he,(mem_inter.mp hz').1⟩
  have h1 := path_dvd ((h.principal hS₀ hW hne).2 _ (mem_inter.mpr ⟨h0,hzW⟩))
  rw [Nat.dist_eq_sub_of_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at h1
  exact (denom_dvd h.gap hbg ((Nat.gcd_dvd_left _ _).trans ord_dvd) hc h1).trans (Nat.gcd_dvd_left _ _)

end Terminal
end Erdos272.Reja
