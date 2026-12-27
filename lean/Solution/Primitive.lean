import Solution.FreePitch

namespace Erdos272.Claims
open Finset Intervals Erdos272.Star Scale Lanes
open scoped Classical

variable {F H : Family} {n h x y z d i j : ℕ} {S T : Row} {p : Pair}

/-- An exterior pair supports S if it occurs in S and its pitch
    divides every distance from the root to a point of S. -/
def support (h : ℕ) (S : Row) (p : Pair) : Prop :=
  p ∈ edges S ∧ p.1 ≠ h ∧ p.2 ≠ h ∧ ∀ x ∈ S, pitch h p ∣ Nat.dist h x

noncomputable def grants (H : Family) (h : ℕ) :=
  (shadow H).filter fun p ↦ ∃ S ∈ H, support h S p

noncomputable def visible (H : Family) (h : ℕ) :=
  (shadow H).filter fun p ↦ p.1 ≠ h ∧ p.2 ≠ h

lemma grant_iff : p ∈ grants H h ↔ ∃ S ∈ H, support h S p := by
  refine ⟨fun hp ↦ (mem_filter.mp hp).2,?_⟩
  rintro ⟨S,hs,hp⟩
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hs,hp.1⟩,S,hs,hp⟩

lemma grant_sub (H : Family) (h : ℕ) : grants H h ⊆ visible H h := by
  intro p hp
  obtain ⟨S,hs,he,hx,hy,_⟩ := grant_iff.mp hp
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hs,he⟩,hx,hy⟩

def feasible (h : ℕ) (S : Row) := ∃ p, support h S p

lemma arc_pitch (h x y : ℕ) : pitch h (arc x y) = (Nat.dist h x).gcd (Nat.dist h y) := by
  rcases le_total x y with hl|hl
  · rw [arc_eq hl];rfl
  · rw [arc_comm,arc_eq hl];exact Nat.gcd_comm _ _

lemma feasible_of (hx : x ∈ S) (hy : y ∈ S) (hx0 : x ≠ h) (hy0 : y ≠ h) (hxy : x ≠ y)
    (hu : ∀ z ∈ S, (Nat.dist h x).gcd (Nat.dist h y) ∣ Nat.dist h z) : feasible h S := by
  refine ⟨arc x y,arc_mem hx hy hxy,?_,?_,?_⟩
  · simp only [arc,min_def];split <;> assumption
  · simp only [arc,max_def];split <;> assumption
  rw [arc_pitch]
  exact hu

lemma supported_fault (hb : S ⊆ Icc 1 n) (hh : h ∈ S) (hg : ¬ Good S)
    (hu : feasible h S) : ∃ p ∈ faults S h ∅, support h S p := by
  obtain ⟨⟨x,y⟩,he,hx0,hy0,hu⟩ := hu
  obtain ⟨hx,hy,_⟩ := mem_edges.mp he
  by_cases hw : witnessed h S x y
  · obtain ⟨A,hA,hgA,hhA,hxA,hyA⟩ := hw
    obtain ⟨d,hp⟩ := good_paths hgA hA hhA
    obtain ⟨_,w,hw,heq⟩ := path_step (hp _ hxA) hx0
    have hd : d ∣ pitch h (x,y) := Nat.dvd_gcd (path_divides (hp _ hxA)) (path_divides (hp _ hyA))
    have hall : ∀ z ∈ S, Nat.dist h w ∣ Nat.dist h z :=
      fun z hz ↦ heq.symm ▸ hd.trans (hu z hz)
    have hw0 : w ≠ h := by
      have := (path_step (hp _ hxA) hx0).1
      intro eq
      rw [eq,Nat.dist_self] at heq
      omega
    obtain ⟨z,hz,hz0,hwz,hn⟩ := obstruction hb hh hw hw0 hg
    have hn' : ¬ witnessed h S w z := by
      rintro ⟨A',hA',hgA',hhA',hwA',hzA'⟩
      obtain ⟨t,ht⟩ := good_paths hgA' hA' hhA'
      obtain ⟨_,v,hv,hv'⟩ := path_step (ht _ hwA') hw0
      have ht' := Nat.dvd_antisymm (path_divides (ht _ hwA')) ((hall _ hv).trans (dvd_of_eq hv'))
      exact hn (ht' ▸ ht _ hzA')
    have hf := arc_fault hw hz hwz hw0 hz0 (notMem_empty _) hn'
    obtain ⟨he',⟨hu',hv',_⟩,_⟩ := mem_filter.mp hf
    refine ⟨_,hf,he',hu',hv',?_⟩
    rw [arc_pitch]
    exact fun z hz ↦ (Nat.gcd_dvd_left _ _).trans (hall z hz)
  exact ⟨(x,y),mem_filter.mpr ⟨he,⟨hx0,hy0,notMem_empty _⟩,hw⟩,he,hx0,hy0,hu⟩

end Erdos272.Claims

