import Solution.ExactPrice

namespace Erdos272.Balance
open Finset Intervals Erdos272.Star Scale Claims Lanes
open scoped Classical
variable {F H : Family} {n h x y z d c a b u i j r s : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}
variable {P Q : ℕ → Prop}

variable {f : ℕ → ℕ}

def PointCost (a b i j u r : ℕ) : Prop :=
  ∀ l ≤ i, ∀ k ≤ j, u < k → premium a b l k u ≤ r

def spot (a b i j u : ℕ) :=
  high (fun l ↦ high (fun k ↦ if u ≤ k then detail a b l (k+1) u else 0) j) (i+1)

lemma at_spot (a b i j u : ℕ) : PointCost a b i j u (spot a b i j u) := by
  intro l hl k hk hw
  rw [← detail_correct a b l hw]
  rcases k with _|k
  · omega
  let f := fun l k ↦ if u ≤ k then detail a b l (k+1) u else 0
  have he : f l k = detail a b l (k+1) u := ite_eq_left (show u ≤ k by omega)
  rw [← he]
  exact (high_ge (f l) (show k < j by omega)).trans
    (high_ge (fun x ↦ high (f x) j) (show l < i+1 by omega))

def SpotCosts (n h c a b : ℕ) (f : ℕ → ℕ) (P Q : ℕ → Prop) : Prop :=
  ∀ d ∈ segment n, P d → Q d → PointCost a b ((h-1)/d) ((n-h)/d) ((c-h-1)/d) (f d)

lemma spot_charge (hh : h ∈ Icc 1 n) (hc : Cut (longRows F h) (reserved (Omits F h)) h c)
    (hP : Test (longRows F h) h P) (hQ : Test (longRows F h) h Q)
    (hd : 0 < d) (hcst : P d → Q d → PointCost a b ((h-1)/d) ((n-h)/d) ((c-h-1)/d) r) :
    (a+b)*#(cells n h (centerAP F h) d) + a*#(cells n h (straight F h) d) ≤
      (a+b)*#(pot F h P Q d) + r := by
  let D := cells n h (centerAP F h) d
  let l := leftSize D
  let k := rightSize D
  rcases D.eq_empty_or_nonempty with h0|hne
  · have he : cells n h (straight F h) d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j⟩ hp
      obtain ⟨hl,hr,ht,hs⟩ := (mem_cells hd).mp hp
      have hu : (i,j) ∈ D := (mem_cells hd).mpr ⟨hl,hr,ht,st_sub _ _ hs⟩
      exact notMem_empty _ (h0 ▸ hu)
    change (a+b)*#D+_ ≤ _
    simp [he,h0]
  have hh1 := hc.right
  let u := (c-h-1)/d
  have hu : h+d*u < c := by have := Nat.mul_div_le (c-h-1) d;unfold u;omega
  have hu' : c ≤ h+d*(u+1) := by have := Nat.lt_mul_div_succ (c-h-1) hd;unfold u;omega
  have ha := reach_cell (n:=n) hc (cap_sub _ _) hd hu (long_size _ _)
  have he : ∀ p ∈ D, u < p.2 := fun _ hp ↦ (ha _ hp).1
  have h1 := (cut_revenue n hc (cap_sub _ _) hd hu hu' he).trans (card_le_card (pot_mem hP hQ hd hne))
  have h2 := supply_extend ha
  have h3 := card_le_card (straight_plot hd he)
  have h4 : u < k := by
    obtain ⟨p,hp⟩ := hne
    exact (he _ hp).trans_le (le_sup (f:=Prod.snd) hp)
  obtain ⟨hl,hk⟩ := cells_bound (H:=centerAP F h) hh hd
  obtain ⟨⟨l',k'⟩,hp⟩ := hne
  obtain ⟨hl',_,_,hs⟩ := (mem_cells hd).mp hp
  have hL := cap_sub _ _ hs
  obtain ⟨x,hx,_,hx'⟩ := hP.contact _ hL
  obtain ⟨y,hy,_,hy'⟩ := hQ.contact _ hL
  have h5 := hcst (hP.down (grid_dvd hl' hx) hx') (hQ.down (grid_dvd hl' hy) hy') l hl k hk h4
  rw [premium,Nat.sub_le_iff_le_add,output] at h5
  unfold k l D u at *
  linarith only [Nat.mul_le_mul_left (a+b) h1,Nat.mul_le_mul_left (a+b) h2,Nat.mul_le_mul_left a h3,h5]

theorem spot_rate (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hc : Cut (longRows F h) (reserved (Omits F h)) h c)
    (hP : Test (longRows F h) h P) (hQ : Test (longRows F h) h Q)
    (hcst : SpotCosts n h c a b f P Q) :
    Rate h F P Q a b (∑ d ∈ segment n, f d) := by
  have he := sum_le_sum (s:=segment n) (fun d hd ↦
    spot_charge hh hc hP hQ (mem_Icc.mp hd).1 (hcst d hd))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at he
  exact ((Nat.add_le_add (Nat.mul_le_mul_left (a+b)
    (cap_cover hf (h:=h) (Subset.refl (centerAP F h))))
    (Nat.mul_le_mul_left a (cap_cover hf (st_sub F h)))).trans he).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_pot _ _ _ _ _)) _)

end Erdos272.Balance
