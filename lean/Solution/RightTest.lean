import Solution.Account
namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F : Family} {n h t x y e : ℕ}

lemma omitter_cost (hn : 10000000000 ≤ n) (hf : IsArithInterSet n F)
    (hm : Meets F) (hh : h ∈ Icc 1 n) (ht : 77*n ≤ 1000*t)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) :
    #(Omits F h) ≤ #(stray (Omits F h)) + #(reserved (Omits F h)) + 352*n := by
  have hs : Omits F h ⊆ stray (Omits F h) ∪ ordinaryRows (Omits F h) ∪ Omits (crooked F) h := by
    intro S hS
    by_cases h : Ordinary S
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hS,h⟩))
    by_cases hg : Good S
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hS,hg,h⟩))
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h1,hg⟩,h2⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le (stray (Omits F h)) (ordinaryRows (Omits F h))
  have := few_crooked hf hl (by omega) ht
  have := ordinary_price hf hm hh
  omega

lemma necessary_rows (hn : 10000000000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) (ht : 77*n ≤ 1000*t)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (hs : (Omits F h).Nonempty) :
    #(unused n h F) ≤ #(stray (Omits F h)) + #(high F h) + 353*n := by
  have hm := strict_meets (by omega) hf hst
  have := root_partition hf hm hs
  have := rooted_size F hf h
  have := unused_size hf hm hh
  have := omitter_cost hn hf hm hh ht hl
  have he := card_le_card (show leaves n h F ⊆ outside n h from filter_subset _ _)
  rw [outside_card hh] at he
  have := Nat.choose_le_choose 2 (Nat.sub_le n 1)
  unfold erdos_272.answer at hst
  omega

def GridPayment (n : ℕ) (F : Family) (h e : ℕ) :=
  6*#(straight F h) ≤ 5*#(usable F h e) + 50000*allowance n

lemma needed_saving (hn : 10000000000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) (ht : 77*n ≤ 1000*t)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (hs : (Omits F h).Nonempty)
    (ho : Oriented F h) (he : Branch F h e) (hpay : GridPayment n F h e) :
    #(unused n h F) + 4*#(barred n h e F) ≤
      6*#(stray (Omits F h)) + 52142*allowance n := by
  have := necessary_rows hn hf hst hh ht hl hs
  have := irregular_cost hf (strict_meets (by omega) hf hst) he ho
  have := rare_count hh
  have := high_split F h
  have := allowance_large n
  unfold GridPayment at hpay
  omega

theorem right_failure (hn : 10000000000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (ht : 77*n ≤ 1000*t) (ht' : 1000*t < 501*n)
    (hs : ∃ S ∈ Omits F h, #S=t+3) (hx : x=shortSide n h)
    (ho : Oriented F h) (he : Branch F h e) (hpay : GridPayment n F h e) :
    2000 * saving e n x t < 2000*6*extra e n x t + 24*M*n^2 := by
  have hm := strict_meets (by omega) hf hst
  have h1 := saving_bound (by omega) hf hm hh ho he (by omega : t+4 ≤ n) hx hs
  have h2 := extra_bound (by omega) hf hm hh hl ht hx he
  have h3 := needed_saving hn hf hst hh ht hl ⟨hs.choose,hs.choose_spec.1⟩ ho he hpay
  have ha := Nat.mul_lt_mul_of_pos_left (allowance_small hn) M_pos
  linarith only [h1,h2,Nat.mul_le_mul_left M h3,ha,
    Nat.mul_le_mul_left M (allowance_large n),Nat.zero_le (M*allowance n)]

theorem oriented_close (hn : 10000000000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (ht : 77*n ≤ 1000*t) (ht' : 1000*t < 501*n)
    (hs : ∃ S ∈ Omits F h, #S=t+3)
    (ho : Oriented F h) (he : Branch F h e) (hpay : GridPayment n F h e) : False :=
  scalar_close (shortSide n h) (by omega) ht ht' he.1
    (left_failure hn hf hst hh hl ht ht' hs rfl)
    (right_failure hn hf hst hh hl ht ht' hs rfl ho he hpay)

end Erdos272.Scale
