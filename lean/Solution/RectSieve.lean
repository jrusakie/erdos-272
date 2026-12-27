import Solution.Rectangle

namespace Erdos272.Star
namespace RectSieve
open Finset

private def tile (a b d : ℕ) : Finset (ℕ × ℕ) :=
  (segment (a/d) ×ˢ segment (b/d)).image fun p ↦ (d*p.1,d*p.2)

private lemma tile_card (a b d : ℕ) : #(tile a b d) ≤ a/d*(b/d) := by
  apply card_image_le.trans
  rw [card_product,segment_card,segment_card]

private lemma divides {a b d x y : ℕ} (ix : x ∈ segment a) (iy : y ∈ segment b)
    (hd : 0 < d) (hx : d ∣ x) (hy : d ∣ y) : (x,y) ∈ tile a b d := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨hi,h1⟩ := mem_Icc.mp ix
  obtain ⟨hj,h2⟩ := mem_Icc.mp iy
  refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨?_,?_⟩,rfl⟩
  · exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hi,
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h1)⟩
  · exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hj,
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h2)⟩

def terms (a : ℕ) := (a+1)/2 - 5

private lemma cover (a b : ℕ) :
    bad a b ⊆ (tile a b 2 ∪ tile a b 3) ∪ (tile a b 5 ∪ tile a b 7) ∪
      (range (terms a)).biUnion (fun i ↦ tile a b (2*(i+5)+1)) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,hn⟩ := mem_bad.mp h
  change ¬x.gcd y = 1 at hn
  have hpos := Nat.gcd_pos_of_pos_left y hx.1
  have hle := Nat.le_of_dvd hx.1 (Nat.gcd_dvd_left x y)
  have he : ∀ d : ℕ, 0 < d → d ∣ x.gcd y → (x,y) ∈ tile a b d :=
    fun d hd hdiv ↦ divides (mem_Icc.mpr hx) (mem_Icc.mpr hy) hd
      (hdiv.trans (Nat.gcd_dvd_left x y)) (hdiv.trans (Nat.gcd_dvd_right x y))
  simp only [mem_union,mem_biUnion,mem_range]
  by_cases h2 : 2 ∣ x.gcd y
  · exact Or.inl (Or.inl (Or.inl (he _ (by decide) h2)))
  by_cases h3 : 3 ∣ x.gcd y
  · exact Or.inl (Or.inl (Or.inr (he _ (by decide) h3)))
  by_cases h5 : 5 ∣ x.gcd y
  · exact Or.inl (Or.inr (Or.inl (he _ (by decide) h5)))
  by_cases h7 : 7 ∣ x.gcd y
  · exact Or.inl (Or.inr (Or.inr (he _ (by decide) h7)))
  have h11 : 11 ≤ x.gcd y := by
    by_contra! hlo
    generalize x.gcd y = g at hpos hn h2 h3 h5 h7 hlo
    interval_cases g <;> solve | norm_num at hn | norm_num at h2 | norm_num at h3 | norm_num at h5 | norm_num at h7
  right
  refine ⟨x.gcd y / 2 - 5,by unfold terms; omega,?_⟩
  rw [show 2*(x.gcd y / 2 - 5+5)+1 = x.gcd y by omega]
  exact he _ hpos dvd_rfl

def count (a b d : ℕ) := (a/d)*(b/d)
def tail (a b k : ℕ) := ∑ i ∈ range k, count a b (2*(i+5)+1)

private lemma sieve (a b : ℕ) : #(bad a b) ≤ count a b 2 + count a b 3 +
    (count a b 5 + count a b 7) + tail a b (terms a) := by
  apply (card_le_card (cover a b)).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ((card_union_le _ _).trans ?_) (card_biUnion_le.trans ?_)
  · exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (tile_card _ _ _)
      (tile_card _ _ _))) ((card_union_le _ _).trans (Nat.add_le_add (tile_card _ _ _)
      (tile_card _ _ _)))
  · exact sum_le_sum fun _ _ ↦ tile_card _ _ _

private lemma tail_term (a b j : ℕ) :
    4*j*(j+1)*count a b (2*j+1) ≤ a*b := by
  apply (Nat.mul_le_mul_right _ (show 4*j*(j+1) ≤ (2*j+1)^2 by nlinarith)).trans
  have h := Nat.mul_le_mul (Nat.mul_div_le a (2*j+1)) (Nat.mul_div_le b (2*j+1))
  unfold count
  rw [show (2*j+1)^2*(a/(2*j+1)*(b/(2*j+1))) =
    ((2*j+1)*(a/(2*j+1)))*((2*j+1)*(b/(2*j+1))) by ring]
  exact h

lemma tel (a b k : ℕ) : 20*(k+5)*tail a b k ≤ k*(a*b) := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    rw [show tail a b (k+1) = tail a b k + count a b (2*(k+5)+1) from sum_range_succ _ _]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+5 by omega)
    have h := Nat.mul_le_mul_left (k+6) ih
    have e := Nat.mul_le_mul_left 5 (tail_term a b (k+5))
    nlinarith only [h,e]

def base (a : ℕ) := 210*(a/2)+140*(a/3)+84*(a/5)+60*(a/7)
def scale (a : ℕ) := 420*(terms a+5)
def cost (a : ℕ) := (terms a+5)*2*base a+42*terms a*a

lemma price (a b : ℕ) : scale a * (2 * #(bad a b)) ≤ b * cost a := by
  have c (d : ℕ) : d*count a b d ≤ (a/d)*b := by
    rw [count,← mul_assoc,mul_comm d,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have h : 420*(count a b 2 + count a b 3 + (count a b 5 + count a b 7)) ≤ base a*b := by
    unfold base
    nlinarith only [c 2,c 3,c 5,c 7]
  apply (Nat.mul_le_mul_left (scale a) (Nat.mul_le_mul_left 2 (sieve a b))).trans
  have h1 := Nat.mul_le_mul_left (2*(terms a+5)) h
  have h2 := Nat.mul_le_mul_left 42 (tel a b (terms a))
  unfold scale cost
  nlinarith only [h1,h2]

def cutoff (a : ℕ) := if a = 4 then 6 else if a = 6 then 15 else a

lemma uniform (a : ℕ) : 18*cost a ≤ 17*scale a*a := by
  have h : 18*(2*base a+42*a) ≤ 17*420*a := by
    unfold base
    omega
  have h1 := Nat.mul_le_mul_left (terms a+5) h
  unfold cost scale
  nlinarith only [h1,Nat.zero_le a]

lemma small (a : ℕ) (ha : 1 ≤ a) (hs : a < 36) :
    cost a + scale a ≤ scale a*a ∧
    cutoff a * (cost a + scale a) + scale a*a ≤ scale a*(a*cutoff a + 2) := by
  interval_cases a <;> decide +kernel

lemma estimate (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hcut : cutoff a ≤ b) :
    2 * #(bad a b) + a + b ≤ a*b+2 := by
  have hs : 0 < scale a := by unfold scale; omega
  have hp := price a b
  apply Nat.le_of_mul_le_mul_left _ hs
  by_cases h : a < 36
  · obtain ⟨hl,hr⟩ := small _ ha h
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hcut
    have hc := Nat.mul_le_mul_left u hl
    rw [hu] at hp ⊢
    nlinarith only [hr,hc,hp]
  · have h1 := Nat.mul_le_mul_left b (uniform a)
    have h2 : 18*(a+b) ≤ a*b := by nlinarith
    have h3 := Nat.mul_le_mul_left (scale a) h2
    nlinarith only [hp,h1,h3,Nat.zero_le (scale a)]

lemma ordered (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * #(bad a b) + a + b ≤ a*b+2 := by
  by_cases h : cutoff a ≤ b
  · exact estimate a b ha hab h
  unfold cutoff at h
  split at h
  · next he =>
    subst a
    interval_cases b <;> decide +kernel
  · split at h
    · next he =>
      subst a
      interval_cases b <;> decide +kernel
    · omega

end RectSieve

open Finset

/-- Sharp at (2,2), (4,4), (4,6), (6,6), among other rectangles. -/
theorem rectangular_sieve (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * #(bad a b) + a + b ≤ a*b+2 := by
  rcases le_total a b with h|h
  · exact RectSieve.ordered a b ha h
  · have he : #(bad a b) ≤ #(bad b a) := by
      apply card_le_card_of_injOn Prod.swap
      · rintro ⟨k,l⟩ hk
        obtain ⟨h1,h2,h3⟩ := mem_bad.mp hk
        exact mem_bad.mpr ⟨h2,h1,fun h ↦ h3 h.symm⟩
      · exact fun _ _ _ _ eq ↦ congrArg Prod.swap eq
    have ht := RectSieve.ordered b a hb h
    rw [Nat.mul_comm b a] at ht
    omega

end Erdos272.Star
