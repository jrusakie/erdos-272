import Solution.Primitive

namespace Erdos272.Claims
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d : ℕ} {S T : Row} {p : Pair}

def firstOffset (S : Row) (h x : ℕ) :=
  x ∈ S ∧ x ≠ h ∧ ∀ z ∈ S, z ≠ h → Nat.dist h z ∣ Nat.dist h x → Nat.dist h x ≤ Nat.dist h z

lemma initial_offset (hu : ∃ x ∈ S, ¬ d ∣ Nat.dist h x) :
    ∃ x, firstOffset S h x ∧ ¬ d ∣ Nat.dist h x := by
  let V := S.filter fun x ↦ ¬ d ∣ Nat.dist h x
  obtain ⟨x,hx,hmin⟩ := exists_min_image V (Nat.dist h) (by
    obtain ⟨y,hy⟩ := hu
    exact ⟨y,mem_filter.mpr hy⟩)
  obtain ⟨hs,hn⟩ := mem_filter.mp hx
  refine ⟨x,⟨hs,?_,?_⟩,hn⟩
  · intro he
    simp [he] at hn
  · exact fun z hz _ hd ↦ hmin z (mem_filter.mpr ⟨hz,fun h ↦ hn (h.trans hd)⟩)

lemma unmatched (hx : firstOffset S h x) (hy : y ∈ S)
    (hd : ¬ Nat.dist h x ∣ Nat.dist h y) : arc x y ∈ faults S h ∅ := by
  have hy0 : y ≠ h := by intro he;simp [he] at hd
  have hxy : x ≠ y := by intro he;simp [he] at hd
  refine arc_fault hx.1 hy hxy hx.2.1 hy0 (notMem_empty _) ?_
  rintro ⟨A,hA,hgA,hhA,hxA,hyA⟩
  obtain ⟨d,hp⟩ := good_paths hgA hA hhA
  obtain ⟨hd0,v,hv,heq⟩ := path_step (hp _ hxA) hx.2.1
  have hv0 : v ≠ h := by intro he;rw [he,Nat.dist_self] at heq;omega
  have hle := hx.2.2 _ hv hv0 (heq.symm ▸ path_divides (hp _ hxA))
  have hre := Nat.le_of_dvd (Nat.dist_pos_of_ne hx.2.1.symm) (path_divides (hp _ hxA))
  have hdx : d = Nat.dist h x := by omega
  exact hd (hdx ▸ path_divides (hp _ hyA))

lemma other_point (hh : h ∈ S) (hx : x ∈ S) (hx0 : x ≠ h) (hs : 3 ≤ #S) :
    ∃ y ∈ S, y ≠ h ∧ x ≠ y := by
  have ht := mem_erase.mpr ⟨hx0,hx⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #((S.erase h).erase x) by
    rw [card_erase_of_mem ht,card_erase_of_mem hh];omega)
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,hyx.symm⟩

lemma debt_three (hh : h ∈ S) (hs : 3 ≤ #S) (hu : ¬ feasible h S) :
    3 ≤ #(faults S h ∅) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(S.erase h) by rw [card_erase_of_mem hh];omega)
  obtain ⟨hv0,hv⟩ := mem_erase.mp hv
  obtain ⟨x,hx,_⟩ := initial_offset (h:=h) (S:=S) (d:=0)
    ⟨v,hv,fun hd ↦ (Nat.dist_pos_of_ne hv0.symm).ne' (zero_dvd_iff.mp hd)⟩
  obtain ⟨a,ha,ha0,hxa⟩ := other_point hh hx.1 hx.2.1 hs
  have hne : ∃ y ∈ S, ¬ Nat.dist h x ∣ Nat.dist h y := by
    by_contra! h
    exact hu (feasible_of hx.1 ha hx.2.1 ha0 hxa (fun z hz ↦ (Nat.gcd_dvd_left _ _).trans (h z hz)))
  obtain ⟨y,hy,hxy⟩ := initial_offset hne
  have hxy' : x ≠ y := by intro he;simp [he] at hxy
  have he : ¬ ∀ z ∈ S, (Nat.dist h x).gcd (Nat.dist h y) ∣ Nat.dist h z :=
    fun ht ↦ hu (feasible_of hx.1 hy.1 hx.2.1 hy.2.1 hxy' ht)
  push Not at he
  obtain ⟨z,hz,hz'⟩ := he
  have hxz : ¬ Nat.dist h x ∣ Nat.dist h z := fun ht ↦ hz' ((Nat.gcd_dvd_left _ _).trans ht)
  have hyz : ¬ Nat.dist h y ∣ Nat.dist h z := fun ht ↦ hz' ((Nat.gcd_dvd_right _ _).trans ht)
  have hxz' : x ≠ z := by intro he;simp [he] at hxz
  have hyz' : y ≠ z := by intro he;simp [he] at hyz
  have h1 : arc x y ≠ arc x z := fun he ↦ by have := arc_inj he;omega
  have h2 : arc x y ≠ arc y z := fun he ↦ by have := arc_inj he;omega
  have h3 : arc x z ≠ arc y z := fun he ↦ by have := arc_inj he;omega
  let U := ({arc x y,arc x z,arc y z} : Finset Pair)
  have hsub : U ⊆ faults S h ∅ := insert_subset (unmatched hx hy.1 hxy)
    (insert_subset (unmatched hx hz hxz) (singleton_subset_iff.mpr (unmatched hy hz hyz)))
  have heq : #U = 3 := by simp [U,h1,h2,h3]
  rw [← heq]
  exact card_le_card hsub

end Erdos272.Claims

