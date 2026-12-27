import Explora.RaizTasas
import Explora.RaizDoble

/- Counting consequences (eq:rates of `roots.tex` and Γ_k(n) of lem:six:root). The deficient
   pairs are private to each row through the root, so the weights of a family fit
   in the available pairs `Z` plus the excess of the table. -/
namespace Erdos272.Plano
open Finset Intervals Scale
open scoped Classical

variable {C F G : Family} {S : Row} {T : Primas} {n h k d : ℕ} {Z : Finset (ℕ × ℕ)}

/-- Excess according to the position of the root; `excess T n` bounds it for every `h`. -/
def excessAt (T : Primas) (n h : ℕ) : ℕ :=
  (T.map fun e ↦ e.2.2*((h-1)/e.2.1.toNat+(n-h)/e.2.1.toNat)).sum

lemma excessAt_le (T : Primas) (hh : h ∈ Icc 1 n) : excessAt T n h ≤ excess T n := by
  refine List.sum_le_sum fun e _ ↦ Nat.mul_le_mul_left _ ?_
  have h1 := mem_Icc.mp hh
  refine Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right ?_)
  omega

/-- An entry `(a,b)` has at most `⌊(h-1)/b⌋+⌊(n-h)/b⌋` signed multiples on the board. -/
lemma multiples_card {a b : ℤ} (hb : 0 < b) (hh : h ∈ Icc 1 n) (hZ : Z ⊆ edges (Icc 1 n)) :
    #(Z.filter fun p ↦ Multiple h a b p) ≤ (h-1)/b.toNat+(n-h)/b.toNat := by
  obtain ⟨v,rfl⟩ : ∃ v : ℕ, b = v := ⟨b.toNat,(Int.toNat_of_nonneg hb.le).symm⟩
  have hv : 0 < v := by exact_mod_cast hb
  rw [Int.toNat_natCast]
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  have hex : ∀ p ∈ Z.filter (fun p ↦ Multiple h a v p), ∃ d : ℤ, d ≠ 0 ∧
      (((p.1 : ℤ) = h+d*a ∧ (p.2 : ℤ) = h+d*v) ∨ ((p.1 : ℤ) = h+d*v ∧ (p.2 : ℤ) = h+d*a)) :=
    fun p hp ↦ (mem_filter.mp hp).2
  choose! f hf0 hf using hex
  have hL : ∀ u, u*v ≤ h-1 → u ≤ (h-1)/v := fun u ↦ (Nat.le_div_iff_mul_le hv).mpr
  have hR : ∀ u, u*v ≤ n-h → u ≤ (n-h)/v := fun u ↦ (Nat.le_div_iff_mul_le hv).mpr
  generalize (h-1)/v = L at hL ⊢
  generalize (n-h)/v = R at hR ⊢
  have hcard : #((Icc (-(L:ℤ)) (R:ℤ)).erase 0) = L+R := by
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc]
    omega
  rw [← hcard]
  refine card_le_card_of_injOn f (fun p hp ↦ ?_) fun p hp q hq he ↦ ?_
  · obtain ⟨h3,h4,_⟩ := mem_edges.mp (hZ (mem_filter.mp hp).1)
    have h5 := mem_Icc.mp h3
    have h6 := mem_Icc.mp h4
    have h7 : 1 ≤ (h:ℤ)+f p*v ∧ (h:ℤ)+f p*v ≤ n := by
      rcases hf p hp with ⟨_,h8⟩|⟨h8,_⟩ <;> rw [← h8] <;> constructor <;> omega
    refine mem_erase.mpr ⟨hf0 p hp,mem_Icc.mpr ⟨?_,?_⟩⟩
    · rcases le_total 0 (f p) with h8|h8
      · omega
      · obtain ⟨u,hu⟩ : ∃ u : ℕ, f p = -u := ⟨(-f p).toNat,by omega⟩
        rw [hu] at h7 ⊢
        have h9 : u*v ≤ h-1 := by
          have : (u:ℤ)*v ≤ h-1 := by linarith [h7.1]
          zify [h1]
          exact this
        have := hL u h9
        omega
    · rcases le_total 0 (f p) with h8|h8
      · obtain ⟨u,hu⟩ : ∃ u : ℕ, f p = u := ⟨(f p).toNat,by omega⟩
        rw [hu] at h7 ⊢
        have h9 : u*v ≤ n-h := by
          have : (u:ℤ)*v ≤ n-h := by linarith [h7.2]
          zify [h2]
          exact this
        have := hR u h9
        omega
      · omega
  · have h3 := (mem_edges.mp (hZ (mem_filter.mp hp).1)).2.2
    have h4 := (mem_edges.mp (hZ (mem_filter.mp hq).1)).2.2
    have h5 := hf p hp
    have h6 := hf q hq
    rw [he] at h5
    refine Prod.ext ?_ ?_ <;> rcases h5 with ⟨h7,h8⟩|⟨h7,h8⟩ <;> rcases h6 with ⟨h9,h10⟩|⟨h9,h10⟩ <;>
      omega

/-- Sum of premiums over pairs of the board. -/
lemma premium_sum (hT : ∀ e ∈ T, 0 < e.2.1) (hh : h ∈ Icc 1 n) (hZ : Z ⊆ edges (Icc 1 n)) :
    ∑ p ∈ Z, premium T h p ≤ excessAt T n h := by
  induction T with
  | nil => simp [premium,excessAt]
  | cons e T ih =>
    have h1 := ih fun u hu ↦ hT u (List.mem_cons_of_mem _ hu)
    have h2 : ∀ p, premium (e::T) h p = (if Multiple h e.1 e.2.1 p then e.2.2 else 0)+premium T h p :=
      fun p ↦ by simp [premium]
    have h3 : excessAt (e::T) n h = e.2.2*((h-1)/e.2.1.toNat+(n-h)/e.2.1.toNat)+excessAt T n h := by
      simp [excessAt]
    have h4 := multiples_card (a:=e.1) (hT e List.mem_cons_self) hh hZ
    rw [sum_congr rfl fun p _ ↦ h2 p,sum_add_distrib,h3,← sum_filter,sum_const,smul_eq_mul,
      Nat.mul_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h4) h1

/-- The weights of distinct rows through `h` do not overlap: they fit in the available pairs. -/
theorem weights_le (T : Primas) (hf : IsArithInterSet n C) (hc : Centered C h)
    (h3 : ∀ S ∈ C, 3 ≤ #S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    ∑ S ∈ C, rootWeight T h S ≤ ∑ p ∈ Z, (1+premium T h p) := by
  have hl : ∀ S ∈ C, S ∈ longRows C h := fun S hS ↦ mem_filter.mpr ⟨hS,hc S hS,h3 S hS⟩
  unfold rootWeight
  rw [← sum_biUnion]
  · exact sum_le_sum_of_subset (biUnion_subset.mpr hZ)
  · intro S hS R hR hne
    refine disjoint_left.mpr fun p hp hq ↦ hne ?_
    exact exclusive hf (hl S hS) (hl R hR) hp (mem_filter.mp hq).1

/-- **Count at the root**, according to its position: sum of weights ≤ available pairs + excess. -/
theorem root_sum_at (hT : ∀ e ∈ T, 0 < e.2.1) (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C)
    (hc : Centered C h) (h3 : ∀ S ∈ C, 3 ≤ #S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    ∑ S ∈ C, rootWeight T h S ≤ #Z+excessAt T n h := by
  obtain ⟨B,hBd⟩ : ∃ B, B = Z ∩ edges (Icc 1 n) := ⟨_,rfl⟩
  have hB : ∀ S ∈ C, faults S h ∅ ⊆ B := by
    intro S hS p hp
    obtain ⟨h4,h5,h6⟩ := mem_edges.mp (mem_filter.mp hp).1
    have hb := board_sub hf S hS
    exact hBd ▸ mem_inter.mpr ⟨hZ S hS hp,mem_edges.mpr ⟨hb h4,hb h5,h6⟩⟩
  have h4 := weights_le T hf hc h3 hB
  have h5 := premium_sum hT hh (Z:=B) (hBd ▸ inter_subset_right)
  rw [sum_add_distrib,← card_eq_sum_ones] at h4
  have h6 : #B ≤ #Z := hBd ▸ card_le_card inter_subset_left
  omega

/-- **Count at the root**: sum of weights ≤ available pairs + `excess T n`. -/
theorem root_sum (hT : ∀ e ∈ T, 0 < e.2.1) (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C)
    (hc : Centered C h) (h3 : ∀ S ∈ C, 3 ≤ #S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    ∑ S ∈ C, rootWeight T h S ≤ #Z+excess T n :=
  (root_sum_at hT hh hf hc h3 hZ).trans (Nat.add_le_add_left (excessAt_le T hh) _)

/-! ### lem:rates -/

/-- eq:rates for an arbitrary table that guarantees `d`. -/
theorem rate_count (hr : Tasa k d T) (hk : 3 ≤ k) (hT : ∀ e ∈ T, 0 < e.2.1) (hh : h ∈ Icc 1 n)
    (hf : IsArithInterSet n C) (hc : Centered C h) (hC : ∀ S ∈ C, k ≤ #S ∧ ¬ Good S)
    (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) : d*#C ≤ #Z+excess T n := by
  refine le_trans ?_ (root_sum hT hh hf hc (fun S hS ↦ hk.trans (hC S hS).1) hZ)
  rw [Nat.mul_comm,← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun S hS ↦ hr S h (hc S hS) (hC S hS).1 (hC S hS).2

/-- Table of lem:rates for the minimum size `k`. -/
def rateTable : ℕ → Primas
  | 5 => R5 | 6 => R6 | 7 => R7 | 8 => R8 | 9 => R9 | _ => []

/-- **eq:rates**: `d_k·c ≤ Z + E_k` with `d_k = max(3,k-3)`, for `5 ≤ k ≤ 9` and every `n`. -/
theorem rates (h5 : 5 ≤ k) (h9 : k ≤ 9) (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C)
    (hc : Centered C h) (hC : ∀ S ∈ C, k ≤ #S ∧ ¬ Good S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    max 3 (k-3)*#C ≤ #Z+excess (rateTable k) n := by
  obtain rfl|rfl|rfl|rfl|rfl : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  · exact rate_count tasas.cinco (T:=R5) (by decide) (by unfold R5; decide) hh hf hc hC hZ
  · exact rate_count tasas.seis (T:=R6) (by decide) (by unfold R6; decide) hh hf hc hC hZ
  · exact rate_count tasas.siete (T:=R7) (by decide) (by unfold R7; decide) hh hf hc hC hZ
  · exact rate_count tasas.ocho (T:=R8) (by decide) (by unfold R8; decide) hh hf hc hC hZ
  · exact rate_count tasas.nueve (T:=R9) (by decide) (by unfold R9; decide) hh hf hc hC hZ

/-- `E_9 ≤ 5(n-1)/2`. -/
lemma excess_nine (n : ℕ) : 2*excess R9 n ≤ 5*(n-1) := by
  have h1 : excess R9 n = 2*((n-1)/4)+(2*((n-1)/7)+(4*((n-1)/6)+(2*((n-1)/8)+(1*((n-1)/9)+
      (3*((n-1)/10)+(3*((n-1)/12)+(1*((n-1)/14)+(1*((n-1)/18)+0)))))))) := rfl
  rw [h1]
  linarith [Nat.div_mul_le_self (n-1) 4,Nat.div_mul_le_self (n-1) 7,Nat.div_mul_le_self (n-1) 6,
    Nat.div_mul_le_self (n-1) 8,Nat.div_mul_le_self (n-1) 9,Nat.div_mul_le_self (n-1) 10,
    Nat.div_mul_le_self (n-1) 12,Nat.div_mul_le_self (n-1) 14,Nat.div_mul_le_self (n-1) 18]

/-! ### lem:five:tariff and lem:six:root -/

/-- `(k-3)·Σ min(2,δ) ≤ Z + Γ_k(n)`. The family may also contain genuine rows. -/
theorem raiz_count (hr : RaizTodo k T) (hk : 3 ≤ k) (hT : ∀ e ∈ T, 0 < e.2.1) (hh : h ∈ Icc 1 n)
    (hf : IsArithInterSet n C) (hc : Centered C h) (hC : ∀ S ∈ C, k ≤ #S)
    (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) : (k-3)*mass 2 C ≤ #Z+excess T n := by
  refine le_trans ?_ (root_sum hT hh hf hc (fun S hS ↦ hk.trans (hC S hS)) hZ)
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun S hS ↦ hr S h (hc S hS) (hC S hS)

/-- `2c + (k-4)·Σ min(2,δ) ≤ Z + Γ_k(n)` for crooked rows. -/
theorem fuerte_count (hr : FuerteTodo k T) (hk : 3 ≤ k) (hT : ∀ e ∈ T, 0 < e.2.1)
    (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C) (hc : Centered C h)
    (hC : ∀ S ∈ C, k ≤ #S ∧ ¬ Good S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    2*#C+(k-4)*mass 2 C ≤ #Z+excess T n := by
  refine le_trans ?_ (root_sum hT hh hf hc (fun S hS ↦ hk.trans (hC S hS).1) hZ)
  unfold mass
  rw [mul_sum,Nat.mul_comm 2,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun S hS ↦ hr S h (hc S hS) (hC S hS).1 (hC S hS).2

/-- Table of lem:five:tariff and lem:six:root for the minimum size `k`. -/
def rootTable : ℕ → Primas
  | 5 => T5 | 6 => T6 | 7 => T7 | 8 => T8 | 9 => T9 | _ => []

/-- **lem:six:root, count**, for `5 ≤ k ≤ 9` and every `n`. -/
theorem raiz_mass (h5 : 5 ≤ k) (h9 : k ≤ 9) (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C)
    (hc : Centered C h) (hC : ∀ S ∈ C, k ≤ #S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    (k-3)*mass 2 C ≤ #Z+excess (rootTable k) n := by
  obtain rfl|rfl|rfl|rfl|rfl : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  · exact raiz_count (T:=T5) raiz_cinco_todo (by decide) (by unfold T5; decide) hh hf hc hC hZ
  · exact raiz_count (T:=T6) raiz_seis (by decide) (by unfold T6 T7; decide) hh hf hc hC hZ
  · exact raiz_count (T:=T7) raiz_siete (by decide) (by unfold T7; decide) hh hf hc hC hZ
  · exact raiz_count (T:=T8) raiz_ocho (by decide) (by unfold T8; decide) hh hf hc hC hZ
  · exact raiz_count (T:=T9) raiz_nueve (by decide) (by unfold T9; decide) hh hf hc hC hZ

/-- lem:five:tariff, count: `2c + Σ min(2,δ) ≤ Z + Γ_5(n)`. -/
theorem cinco_mass (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C) (hc : Centered C h)
    (hC : ∀ S ∈ C, 5 ≤ #S ∧ ¬ Good S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    2*#C+mass 2 C ≤ #Z+excess T5 n := by
  simpa using fuerte_count raiz_cinco (by decide) (by unfold T5; decide) hh hf hc hC hZ

/-- Strong form with `k = 6`: `2c + 2·Σ min(2,δ) ≤ Z + Γ_6(n)`. -/
theorem seis_mass (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C) (hc : Centered C h)
    (hC : ∀ S ∈ C, 6 ≤ #S ∧ ¬ Good S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    2*#C+2*mass 2 C ≤ #Z+excess T6 n :=
  fuerte_count raiz_seis_fuerte (by decide) (by unfold T6 T7; decide) hh hf hc hC hZ

/-- Strong form with `k = 7`: `2c + 3·Σ min(2,δ)`, with the table `T₇⁺`. -/
theorem siete_mass (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C) (hc : Centered C h)
    (hC : ∀ S ∈ C, 7 ≤ #S ∧ ¬ Good S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    2*#C+3*mass 2 C ≤ #Z+excess T7p n :=
  fuerte_count raiz_siete_fuerte (by decide) (by unfold T7p T7; decide) hh hf hc hC hZ

/-- Optional unit of lem:five:tariff: four per crooked row, except for those of size five with four
    sites in progression through the root, which pay three. -/
theorem cinco_opcional_count (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C) (hc : Centered C h)
    (hC : ∀ S ∈ C, 5 ≤ #S ∧ ¬ Good S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    4*#C ≤ #Z+excess (T5++X5) n+
      #(C.filter fun S ↦ #S = 5 ∧ ∃ A ⊆ S, h ∈ A ∧ #A = 4 ∧ Good A) := by
  have h1 := root_sum (T:=T5++X5) (by unfold T5 X5; decide) hh hf hc
    (fun S hS ↦ (by decide : 3 ≤ 5).trans (hC S hS).1) hZ
  refine le_trans ?_ (Nat.add_le_add_right h1 _)
  rw [card_filter,← sum_add_distrib,Nat.mul_comm,← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun S hS ↦ ?_
  obtain ⟨h2,h3⟩ := cinco_opcional S h (hc S hS) (hC S hS).1 (hC S hS).2
  split_ifs with h4
  · omega
  · exact h3 fun h5 A hA h6 h7 h8 ↦ h4 ⟨h5,A,hA,h6,h7,h8⟩

/-! ### Available pairs -/

/-- Pairs exterior to the root that lie in no row of `G`. -/
noncomputable def avail (n h : ℕ) (G : Family) : Finset (ℕ × ℕ) :=
  edges (outside n h) \ G.biUnion edges

/-- The rows of `C` can be deficient only at pairs that lie in no other rows through the root. -/
lemma faults_avail (hf : IsArithInterSet n F) (hC : C ⊆ longRows F h) (hG : G ⊆ longRows F h)
    (hd : Disjoint C G) : ∀ S ∈ C, faults S h ∅ ⊆ avail n h G := by
  intro S hS p hp
  obtain ⟨h1,⟨h2,h3,_⟩,_⟩ := mem_filter.mp hp
  obtain ⟨h4,h5,h6⟩ := mem_edges.mp h1
  have hb := board_sub hf S (long_sub _ _ (hC hS))
  refine mem_sdiff.mpr ⟨mem_edges.mpr ⟨mem_erase.mpr ⟨h2,hb h4⟩,mem_erase.mpr ⟨h3,hb h5⟩,h6⟩,
    fun h7 ↦ ?_⟩
  obtain ⟨R,hR,h8⟩ := mem_biUnion.mp h7
  exact disjoint_left.mp hd hS (exclusive hf (hC hS) (hG hR) hp h8 ▸ hR)

/-- Available pairs plus exterior pairs already occupied: `C(n-1,2)`. -/
lemma avail_card (hh : h ∈ Icc 1 n) (G : Family) :
    #(avail n h G)+#(edges (outside n h) ∩ G.biUnion edges) = (n-1).choose 2 := by
  rw [avail,card_sdiff_add_card_inter,Scale.edges_exact,outside_card hh]

/-- lem:double with the closed excess `⌊3(n-1)/4⌋`. -/
theorem doble_cerrado (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n C) (hc : Centered C h)
    (hC : ∀ S ∈ C, 4 ≤ #S ∧ ¬ Good S) (hZ : ∀ S ∈ C, faults S h ∅ ⊆ Z) :
    2*#C ≤ #Z+3*(n-1)/4 := by
  have h1 := doble n h C Z hh hf hc hC hZ
  have := mem_Icc.mp hh
  omega

end Erdos272.Plano

#print axioms Erdos272.Plano.weights_le
#print axioms Erdos272.Plano.root_sum
#print axioms Erdos272.Plano.rates
#print axioms Erdos272.Plano.raiz_mass
#print axioms Erdos272.Plano.siete_mass
#print axioms Erdos272.Plano.cinco_opcional_count
#print axioms Erdos272.Plano.faults_avail
#print axioms Erdos272.Plano.doble_cerrado
