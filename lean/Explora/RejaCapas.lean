import Explora.RejaOrdenes

/- The layers of the span `[x, x+kg]` (grids.tex of D. O'Keefe): the one of index `b > 1` has `k·φ(b)`
   sites, they are interior, they lie outside `A`, and two distinct layers are disjoint. -/
namespace Erdos272.Reja
open Finset Erdos272.Star
open scoped Classical

variable {x g k b c m z i : ℕ}

/-- Sites of reduced denominator `b` in the span. -/
def inner (x g k b : ℕ) : Row := ((range (k*b)).filter b.Coprime).image fun i ↦ x+g/b*i

lemma coprime_card (b k : ℕ) : #((range (k*b)).filter b.Coprime) = k*b.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : range ((k+1)*b) = range (k*b) ∪ Ico (k*b) (k*b+b) := by
      ext i
      rw [mem_union,mem_range,mem_range,mem_Ico,Nat.succ_mul]
      omega
    rw [h1,filter_union,card_union_of_disjoint,ih,Nat.filter_coprime_Ico_eq_totient,Nat.succ_mul]
    refine disjoint_left.mpr fun i h h' ↦ ?_
    have h2 := mem_range.mp (mem_filter.mp h).1
    have h3 := (mem_Ico.mp (mem_filter.mp h').1).1
    omega

lemma inner_card (hg : 0 < g) (hb : b ∣ g) : #(inner x g k b) = k*b.totient := by
  rw [inner,card_image_of_injective,coprime_card]
  exact fun i j h ↦ Nat.eq_of_mul_eq_mul_left (Wu.pitch_pos hg hb) (Nat.add_left_cancel h)

lemma mem_inner : z ∈ inner x g k b ↔ ∃ i, i < k*b ∧ b.Coprime i ∧ x+g/b*i = z := by
  simp only [inner,mem_image,mem_filter,mem_range,and_assoc]

/-- If a point of reduced denominator `b` lies in the grid of order `m`, then `b ∣ m`. -/
lemma denom_dvd (hg : 0 < g) (hb : b ∣ g) (hm : m ∣ g) (hc : b.Coprime i)
    (hd : g/m ∣ g/b*i) : b ∣ m := by
  have h1 : Nat.gcd g (g/b*i) = g/b := by
    have h2 := Nat.gcd_mul_left (g/b) b i
    rwa [Nat.div_mul_cancel hb,hc.gcd_eq_one,mul_one] at h2
  have h3 : g/m ∣ g/b := h1 ▸ Nat.dvd_gcd (Nat.div_dvd_of_dvd hm) hd
  have h4 := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd hb) h3
  rwa [Nat.div_div_self hb hg.ne',Nat.div_div_self hm hg.ne'] at h4

lemma inner_out (hg : 0 < g) (hb : b ∣ g) (h1 : b ≠ 1) (hz : z ∈ inner x g k b) :
    x < z ∧ z < x+k*g ∧ z ∉ Check.runs x g (k+1) := by
  obtain ⟨i,hi,hc,rfl⟩ := mem_inner.mp hz
  have hd := Wu.pitch_pos hg hb
  have h0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ by
    rw [h,Nat.coprime_zero_right] at hc
    exact h1 hc
  have h2 := Nat.mul_pos hd h0
  have h3 := Nat.mul_lt_mul_of_pos_left hi hd
  rw [Nat.mul_left_comm,Nat.div_mul_cancel hb] at h3
  refine ⟨by omega,by omega,fun h ↦ ?_⟩
  obtain ⟨j,_,hj⟩ := mem_runs.mp h
  refine h1 (Nat.dvd_one.mp (denom_dvd hg hb (one_dvd g) hc ?_))
  rw [Nat.div_one,← Nat.add_left_cancel hj]
  exact dvd_mul_right _ _

lemma inner_disjoint (hg : 0 < g) (hb : b ∣ g) (hc : c ∣ g) (hn : b ≠ c) :
    Disjoint (inner x g k b) (inner x g k c) := by
  refine disjoint_left.mpr fun z h h' ↦ hn ?_
  obtain ⟨i,_,hi,rfl⟩ := mem_inner.mp h
  obtain ⟨j,_,hj,he⟩ := mem_inner.mp h'
  have he := Nat.add_left_cancel he
  exact Nat.dvd_antisymm (denom_dvd hg hb hc hi (he ▸ dvd_mul_right _ _))
    (denom_dvd hg hc hb hj (he ▸ dvd_mul_right _ _))

/-- The layers of `B`, all inside `E` and outside `W`, leave room for `W`. -/
lemma inner_total {ω : ℕ → ℕ} {B : Finset ℕ} {W E : Row} (hg : 0 < g) (hB : ∀ b ∈ B, b ∣ g)
    (hE : ∀ b ∈ B, ∀ z ∈ inner x g k b, z ∈ E ∧ z ∉ W ∧ 1 ≤ ω z) (hW : W ⊆ E) :
    ∑ z ∈ W, ω z + k*∑ b ∈ B, b.totient ≤ ∑ z ∈ E, ω z := by
  have h1 : k*∑ b ∈ B, b.totient ≤ ∑ z ∈ B.biUnion (inner x g k), ω z := by
    rw [mul_sum,sum_biUnion fun b hb c hc hn ↦ inner_disjoint hg (hB b hb) (hB c hc) hn]
    refine sum_le_sum fun b hb ↦ ?_
    rw [← inner_card (x:=x) (k:=k) hg (hB b hb),card_eq_sum_ones]
    exact sum_le_sum fun z hz ↦ (hE b hb z hz).2.2
  refine (Nat.add_le_add_left h1 _).trans ?_
  rw [← sum_union (disjoint_left.mpr fun z hz h ↦ ?_)]
  · refine sum_le_sum_of_subset (union_subset hW fun z hz ↦ ?_)
    obtain ⟨b,hb,hz⟩ := mem_biUnion.mp hz
    exact (hE b hb z hz).1
  · obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
    exact (hE b hb z h).2.1 hz

end Erdos272.Reja
