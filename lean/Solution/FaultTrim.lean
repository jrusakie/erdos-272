import Solution.BillRates

/- With at most two surviving faults a prescribed interval can only
   account for a single additional faulty pair. -/
namespace Erdos272.Faults
open Finset Intervals Erdos272.Star Scale Balance
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p q : Pair} {D : Finset Pair}

lemma extremal (hc : protectedCut H D h) (hs : S ∈ H) (hh : 0 < h)
    (hu : #(faults S h D) ≤ 2) (hp : p ∈ faults S h ∅) (hd : p ∈ D)
    (hq : q ∈ faults S h D) : p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
  rcases hc with rfl|⟨c,hc⟩
  · exact (notMem_empty _ hd).elim
  rcases p with ⟨x,y⟩
  obtain ⟨he,_,hw⟩ := mem_filter.mp hp
  obtain ⟨a,hxa,hay,ha⟩ := first_fault hc hs hh hd he hw
  obtain ⟨b,hxb,_,hb⟩ := last_fault hc hs hd he hw
  have hn : (x,a) ≠ (b,y) := fun h ↦ hxb.ne (congrArg Prod.fst h)
  have heq : ({(x,a),(b,y)} : Finset Pair) = faults S h D :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by simpa [hn] using hu)
  rw [← heq] at hq
  rcases mem_insert.mp hq with rfl|hq
  · exact ⟨le_rfl,hay.le⟩
  · rw [mem_singleton.mp hq]
    exact ⟨hxb.le,le_rfl⟩

lemma one_trim (hc : protectedCut H D h) (hs : S ∈ H) (hh : 0 < h)
    (hu : #(faults S h D) ≤ 2) : #(faults S h ∅ ∩ D) ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  have hl (p q : Pair) (hp : p ∈ faults S h ∅ ∩ D) (hq : q ∈ faults S h ∅ ∩ D) :
      p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
    obtain ⟨hp,hd⟩ := mem_inter.mp hp
    obtain ⟨hq,hq'⟩ := mem_inter.mp hq
    have hu' (q : Pair) (h : q ∈ faults S h D) := extremal hc hs hh hu hp hd h
    rcases hc with rfl|⟨c,hc⟩
    · exact (notMem_empty _ hd).elim
    rcases q with ⟨x,y⟩
    obtain ⟨he,_,hw⟩ := mem_filter.mp hq
    obtain ⟨a,_,_,ha⟩ := first_fault hc hs hh hq' he hw
    obtain ⟨b,_,_,hb⟩ := last_fault hc hs hq' he hw
    exact ⟨(hu' _ ha).1,(hu' _ hb).2⟩
  exact Prod.ext (le_antisymm (hl p q hp hq).1 (hl q p hq hp).1)
    (le_antisymm (hl q p hq hp).2 (hl p q hp hq).2)

lemma four_to_three (hc : protectedCut H D h) (hs : S ∈ H) (hh : 0 < h)
    (hu : #(faults S h D) ≤ 2) : #(faults S h ∅) ≤ 3 := by
  have he : faults S h ∅ ⊆ faults S h D ∪ (faults S h ∅ ∩ D) := by
    intro p hp
    by_cases hd : p ∈ D
    · exact mem_union_right _ (mem_inter.mpr ⟨hp,hd⟩)
    obtain ⟨he,⟨h1,h2,_⟩,hw⟩ := mem_filter.mp hp
    exact mem_union_left _ (mem_filter.mpr ⟨he,⟨h1,h2,hd⟩,hw⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add hu (one_trim hc hs hh hu)))

end Erdos272.Faults
