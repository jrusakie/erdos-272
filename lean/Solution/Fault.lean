import Solution.Barred

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

def arc (x y : ℕ) : Pair := (min x y,max x y)
def scaledPair (h : ℕ) (p : Pair) : Prop :=
  Nat.dist h p.1 ∣ Nat.dist h p.2 ∨ Nat.dist h p.2 ∣ Nat.dist h p.1
noncomputable def rare (n h : ℕ) :=
  (edges (outside n h)).filter (scaledPair h)

noncomputable def faults (S : Row) (h : ℕ) (D : Finset Pair) :=
  (edges S).filter fun p ↦ allowed h D p ∧ ¬ witnessed h S p.1 p.2

def protectedCut (H : Family) (D : Finset Pair) (h : ℕ) : Prop :=
  D = ∅ ∨ ∃ c, Cut H D h c

lemma protected_of (hf : IsArithInterSet n F) (hm : Meets F) (ho : Oriented F h) :
    protectedCut (longRows F h) (reserved (Omits F h)) h := by
  rcases ho with hR|h0
  · exact Or.inr (cut_exists hf hm hR)
  · exact Or.inl (no_reserve h0)

lemma arc_comm (x y : ℕ) : arc x y = arc y x := by rw [arc,arc,min_comm,max_comm]
lemma arc_eq (h : x ≤ y) : arc x y = (x,y) := by rw [arc,min_eq_left h,max_eq_right h]

lemma arc_mem (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : arc x y ∈ edges S := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [arc_eq h.le];exact mem_edges.mpr ⟨hx,hy,h⟩
  · rw [arc_comm,arc_eq h.le];exact mem_edges.mpr ⟨hy,hx,h⟩

lemma arc_inj (h : arc x y = arc z u) : (x=z ∧ y=u) ∨ (x=u ∧ y=z) := by
  simp only [arc,Prod.mk.injEq] at h
  omega

lemma arc_div (hd : Nat.dist h x ∣ Nat.dist h y) : scaledPair h (arc x y) := by
  rcases le_total x y with h|h
  · rw [arc_eq h];exact Or.inl hd
  · rw [arc_comm,arc_eq h];exact Or.inr hd

lemma witness_swap (hw : witnessed h S x y) : witnessed h S y x := by
  obtain ⟨A,ha,hg,hh,hx,hy⟩ := hw
  exact ⟨A,ha,hg,hh,hy,hx⟩

lemma arc_fault (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hx0 : x ≠ h) (hy0 : y ≠ h)
    (hu : arc x y ∉ D) (hw : ¬ witnessed h S x y) : arc x y ∈ faults S h D := by
  have hp := arc_mem hx hy hxy
  rcases le_total x y with hb|hb
  · rw [arc_eq hb] at hu hp ⊢
    exact mem_filter.mpr ⟨hp,⟨hx0,hy0,hu⟩,hw⟩
  · rw [arc_comm,arc_eq hb] at hu hp ⊢
    exact mem_filter.mpr ⟨hp,⟨hy0,hx0,hu⟩,fun ha ↦ hw (witness_swap ha)⟩

lemma shared_witness (hf : IsArithInterSet n F) (hs : S ∈ longRows F h) (ht : T ∈ longRows F h)
    (hne : S ≠ T) (hp : (x,y) ∈ edges S) (hp' : (x,y) ∈ edges T) :
    witnessed h S x y := by
  obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
  obtain ⟨hx',hy',_⟩ := mem_edges.mp hp'
  exact ⟨S ∩ T,inter_subset_left,hf.2 (long_sub _ _ hs) (long_sub _ _ ht) hne,
    mem_inter.mpr ⟨long_center _ _ _ hs,long_center _ _ _ ht⟩,mem_inter.mpr ⟨hx,hx'⟩,
    mem_inter.mpr ⟨hy,hy'⟩⟩

lemma exclusive (hf : IsArithInterSet n F) (hs : S ∈ longRows F h) (ht : T ∈ longRows F h)
    (hp : p ∈ faults S h D) (hp' : p ∈ edges T) : S=T := by
  rcases p with ⟨x,y⟩
  obtain ⟨he,_,hn⟩ := mem_filter.mp hp
  exact by_contra (fun hne ↦ hn (shared_witness hf hs ht hne he hp'))

lemma faults_outside (hs : S ⊆ Icc 1 n) (hp : p ∈ faults S h D) :
    p ∈ edges (outside n h) := by
  rcases p with ⟨x,y⟩
  obtain ⟨he,⟨hx,hy,_⟩,_⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,h3⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨mem_erase.mpr ⟨hx,hs h1⟩,mem_erase.mpr ⟨hy,hs h2⟩,h3⟩

lemma actual_row (hp : (x,y) ∈ actual n h F) :
    ({h,x,y} : Row) ∈ longRows F h ∧ #({h,x,y} : Row) = 3 := by
  obtain ⟨he,hr⟩ := mem_filter.mp hp
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  have hc : #({h,x,y} : Row) = 3 := by
    simp [hxy.ne,(mem_erase.mp hx).1.symm,(mem_erase.mp hy).1.symm]
  exact ⟨mem_filter.mpr ⟨hr,mem_insert_self _ _,hc.ge⟩,hc⟩

lemma faults_unused (hf : IsArithInterSet n F) (hs : S ∈ longRows F h) (hl : 4 ≤ #S)
    (hp : p ∈ faults S h (reserved (Omits F h))) : p ∈ unused n h F := by
  refine mem_sdiff.mpr ⟨faults_outside (board_sub hf _ (long_sub _ _ hs)) hp,?_⟩
  intro hu
  rcases p with ⟨x,y⟩
  obtain ⟨he,ha,_⟩ := mem_filter.mp hp
  have ht := (mem_union.mp hu).resolve_right ha.2.2
  obtain ⟨ht',htc⟩ := actual_row ht
  have he' : (x,y) ∈ edges ({h,x,y} : Row) :=
    mem_edges.mpr ⟨by simp,by simp,(mem_edges.mp he).2.2⟩
  have := exclusive hf hs ht' hp he'
  rw [this,htc] at hl
  omega

end Erdos272.Scale
