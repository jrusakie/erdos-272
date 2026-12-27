import Solution.CrossBox

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e D N : ℕ} {S T : Row}

def bill (N m : ℕ) := ((N+1)/m-1)*((N+1)/m-2)/2

def limit (N D m : ℕ) :=
  let q := N/4
  let r := bill N m
  let b := 1 + max q (r + q/m)
  min (b+1) (max b (r + q + if D=2 ∨ m=3 then 1 else 0))

lemma bill_eq (hn : 1 ≤ n) (m : ℕ) : bill (n-1) m = rate n m := by
  rw [bill,Nat.sub_add_cancel hn,rate,Nat.choose_two_right,Nat.sub_sub]

lemma limit_mono (D m : ℕ) : Monotone (fun N ↦ limit N D m) := by
  intro a b hab
  have he := Nat.div_le_div_right (c:=m) (show a+1 ≤ b+1 by omega)
  have hu : bill a m ≤ bill b m := Nat.div_le_div_right
    (Nat.mul_le_mul (Nat.sub_le_sub_right he _) (Nat.sub_le_sub_right he _))
  have hv := Nat.div_le_div_right (c:=m) (show a/4 ≤ b/4 by omega)
  change limit a D m ≤ limit b D m
  unfold limit
  dsimp only
  omega

lemma Dual.sharp_three (c : Dual n h x y F) (ht : Test (longRows F h) h (skip 3)) :
    rate n 3 + (n-1)/4 + 1 < #(goodRows F h) := by
  have := c.room (peak_bound c.board c.legal c.strict ht ht)
  have := one_loss c.board (by decide : 0 < 3)
  have he : peaks n h F (longRows F h) (skip 3) (skip 3) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd,hf,hno⟩ := mem_filter.mp hd
    have hu := (mem_filter.mp hd).2
    have hl := (window_lim c.legal (long_sub _ _ hu)).1
    obtain ⟨i,hi,_,hp⟩ := ht.contact _ hu
    have hn := ht.down (grid_dvd (show d*2 < h by omega) hi) hp
    apply hno
    unfold skip at hn ⊢
    omega
  have := card_eq_zero.mpr he
  omega

def totalCap (N D : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => cap N D d + totalCap N D ds

lemma total_mono (D : ℕ) (ds : List ℕ) : Monotone (fun N ↦ totalCap N D ds) := by
  intro a b hab
  change totalCap a D ds ≤ totalCap b D ds
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [totalCap,totalCap]
    exact Nat.add_le_add (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.div_le_div_right (Nat.sub_le_sub_right hab _)) _) _)) ih

lemma Dual.total (c : Dual n h x y F) (ds : List ℕ) (hp : ∀ d ∈ ds, 0 < d) :
    #(ds.toFinset.biUnion fun d ↦ (box n x y d).image (extend x y d)) ≤ totalCap (n-1) (y-x) ds := by
  induction ds with
  | nil => simp [totalCap]
  | cons d ds ih =>
    rw [List.toFinset_cons,biUnion_insert,totalCap]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (c.boxSize (hp d (by simp)))) (ih (fun _ hd ↦ hp _ (List.mem_cons_of_mem _ hd))))

lemma Dual.fail (c : Dual n h x y F) (ho : displaced F h x (y-x))
    (hm : m ∈ steps F h (y-x)) (ds : List ℕ) (hp : ∀ d ∈ ds, 0 < d)
    (hy : y-x ∈ ds) (hs : ∀ d ∈ steps F h (y-x), d ∈ ds) :
    limit (n-1) (y-x) m < totalCap (n-1) (y-x) ds := by
  let Z := ds.toFinset.biUnion fun d ↦ (box n x y d).image (extend x y d)
  have he : insert ({x,y} : Row) (goodRows F h) ⊆ Z := by
    refine insert_subset (mem_biUnion.mpr ⟨y-x,List.mem_toFinset.mpr hy,c.shortest⟩) ?_
    intro S hS
    obtain ⟨d,hd,hr⟩ := mem_biUnion.mp (c.cover hS)
    exact mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr (hs _ hd),c.in_box (hp _ (hs _ hd)) hr⟩
  have ht := (card_le_card he).trans (c.total ds hp)
  have h1 := c.count
  have h2 := c.one (hp _ (hs _ hm)) (c.test ho hm)
  unfold limit
  rw [bill_eq c.npos]
  dsimp only
  by_cases hu : ({x,y} : Row) ∈ Omits F h
  · have hh := c.sharp (hp _ (hs _ hm)) (c.test ho hm) hu
    have hc := (card_le_card (subset_insert ({x,y} : Row) (goodRows F h))).trans ht
    by_cases h3 : m = 3
    · subst m
      have := c.sharp_three (c.test ho hm)
      split_ifs at * <;> omega
    split_ifs at * <;> omega
  rw [card_insert_of_notMem (show ({x,y} : Row) ∉ goodRows F h from fun h ↦ hu (mem_filter.mp h).1)] at ht
  omega

end Erdos272.Cross
