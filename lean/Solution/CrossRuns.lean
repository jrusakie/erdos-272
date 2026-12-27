import Solution.CrossFees

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e D : ℕ} {S T : Row}

noncomputable def rows (F : Family) (h d : ℕ) :=
  (goodRows F h).filter (fun S ↦ ∃ a, S = Check.runs a d #S)
noncomputable def steps (F : Family) (h D : ℕ) :=
  (segment D).filter (fun d ↦ (rows F h d).Nonempty)

def displaced (F : Family) (h x D : ℕ) :=
  ∀ d ∈ steps F h D, x%d ≠ h%d

lemma Dual.touch (c : Dual n h x y F) (hs : S ∈ rows F h d) :
    x ∈ S ∧ y ∈ S ∧ 2 ≤ #S ∧ S ⊆ Icc 1 n := by
  have ha := (mem_filter.mp (mem_filter.mp hs).1).1
  have hb := all_leaves (n:=n) c.meet ha
  exact ⟨hb c.left,hb c.right,c.pair.trans (card_le_card hb),board_sub c.legal _ (omit_sub _ _ ha)⟩

lemma Dual.dvd (c : Dual n h x y F) (hd : 0 < d) (hs : S ∈ rows F h d) : d ∣ y-x := by
  obtain ⟨hx,hy,_⟩ := c.touch hs
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  exact (Check.segment_iff hd (ha.le hx) (ha.le hy) c.order.le le_rfl).mp (ha.le hy)

lemma Dual.factor (c : Dual n h x y F) (hd : d ∈ steps F h (y-x)) : d ∣ y-x :=
  (mem_filter.mp hd).2.elim (fun _ hs ↦ c.dvd (mem_Icc.mp (mem_filter.mp hd).1).1 hs)

lemma Dual.cover (c : Dual n h x y F) :
    goodRows F h ⊆ (steps F h (y-x)).biUnion (rows F h) := by
  intro S hs
  obtain ⟨ht,hg⟩ := mem_filter.mp hs
  obtain ⟨a,d,hd,ha⟩ := Check.run_set (c.pair.trans (card_le_card (all_leaves c.meet ht))) hg
  have hu : S ∈ rows F h d := mem_filter.mpr ⟨hs,a,ha⟩
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt c.order) (c.dvd hd hu)
  exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,he⟩,_,hu⟩,hu⟩

lemma Dual.occurs (c : Dual n h x y F) : (steps F h (y-x)).Nonempty := by
  obtain ⟨S,hs⟩ := card_pos.mp ((Nat.zero_le _).trans_lt c.count)
  obtain ⟨d,hd,_⟩ := mem_biUnion.mp (c.cover hs)
  exact ⟨_,hd⟩

lemma Dual.test (c : Dual n h x y F) (ho : displaced F h x (y-x)) (hd : d ∈ steps F h (y-x)) :
    Test (longRows F h) h (skip d) := by
  refine ⟨fun _ _ h1 h2 h3 ↦ h2 (h3.trans h1),?_⟩
  obtain ⟨S,hs⟩ := (mem_filter.mp hd).2
  have ht := (mem_filter.mp (mem_filter.mp hs).1).1
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  have hx : ∀ i ∈ S, i%d=a%d := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show i ∈ Check.runs a d #S from ha.le hi)
    rw [Nat.add_mul_mod_self_left]
  intro R hr
  obtain ⟨z,hz⟩ := c.meet R (long_sub _ _ hr) _ (omit_sub _ _ ht)
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  have he : z%d ≠ h%d := fun h1 ↦ ho d hd
    (((hx x (c.touch hs).1).trans (hx z hz').symm).trans h1)
  exact ⟨z,hz,fun h2 ↦ he (congrArg (·%d) h2),fun h2 ↦ he (residue_iff.mpr h2)⟩

lemma displaced.nonunit (ho : displaced F h x D) (hd : d ∈ steps F h D) : 2 ≤ d := by
  have := (mem_Icc.mp (mem_filter.mp hd).1).1
  by_contra! h
  exact ho d hd (by rw [show d=1 by omega];omega)

lemma Dual.straddled (c : Dual n h x y F) (hx : x < h) (hy : h < y) : displaced F h x (y-x) := by
  intro d hd he
  obtain ⟨hd,⟨S,hs⟩⟩ := mem_filter.mp hd
  obtain ⟨hx',hy',_⟩ := c.touch hs
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  have hu := (Check.segment_iff (mem_Icc.mp hd).1 (ha.le hx') (ha.le hy') hx.le hy.le).mpr
    ((Nat.modEq_iff_dvd' hx.le).mp he)
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).2 (ha.ge hu)

end Erdos272.Cross
