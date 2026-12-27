import Solution.FaultDegree
import Solution.Consecutive

namespace Erdos272.Faults
open Finset Intervals Erdos272.Star Scale Balance
open scoped Classical
variable {F H : Family} {n b h x y z u d i j c e w : ℕ} {S T : Row} {p q : Pair} {D : Finset Pair}

structure Few (H : Family) (S : Row) (h x d : ℕ) (D : Finset Pair) : Prop where
  cut : protectedCut H D h
  mem : S ∈ H
  root : h ∈ S
  positive : 0 < h
  size : 5 ≤ #S
  two : #(faults S h D) ≤ 2
  chosen : x ∈ S
  different : x ≠ h
  dist : d = Nat.dist h x
  least : ∀ z ∈ S, z ≠ h → d ≤ Nat.dist h z

namespace Few
variable (a : Few H S h x d D)
include a

lemma off (hy : y ∈ loose S h d) : y ≠ h ∧ x ≠ y ∧ ¬ path h d S y := by
  obtain ⟨hy,hp⟩ := mem_sdiff.mp hy
  have hn : ¬ path h d S y := fun h ↦ hp (mem_filter.mpr ⟨hy,h⟩)
  refine ⟨?_,?_,hn⟩
  · intro he
    subst y
    exact hn (path_self a.root _)
  · intro he
    subst y
    exact hn (a.dist.symm ▸ path_one a.root a.chosen)

lemma star_fault (hy : y ∈ loose S h d) : arc x y ∈ faults S h ∅ := by
  obtain ⟨hy0,hxy,hp⟩ := a.off hy
  refine arc_fault a.chosen (mem_sdiff.mp hy).1 hxy a.different hy0 (notMem_empty _) ?_
  rintro ⟨A,ha,hA,hh,hx,hy⟩
  obtain ⟨r,hpaths⟩ := good_paths hA ha hh
  have he := nearest a.different (fun z hz hne ↦ a.dist ▸ a.least z hz hne) (hpaths _ hx)
  exact hp ((he.trans a.dist.symm) ▸ hpaths _ hy)

lemma off_size : #(loose S h d) ≤ 2 :=
  degree_two a.cut a.mem a.positive a.two (fun _ hz ↦ a.star_fault hz)

lemma witness_near : ∃ w ∈ S, w ≠ h ∧ x ≠ w ∧ path h d S w ∧ Nat.dist h w ≤ 2*d := by
  have hh : h ∈ axis S h d := mem_filter.mpr ⟨a.root,path_self a.root _⟩
  have hx : x ∈ axis S h d := mem_filter.mpr ⟨a.chosen,a.dist.symm ▸ path_one a.root a.chosen⟩
  have hc : 3 ≤ #(axis S h d) := by
    have hu := a.off_size
    rw [loose,card_sdiff_of_subset (axis_sub _ _ _)] at hu
    have := a.size
    omega
  obtain ⟨y,hy,hy0,hxy⟩ := Claims.other_point hh hx a.different hc
  obtain ⟨hy,hp⟩ := mem_filter.mp hy
  rcases le_or_gt (Nat.dist h y) (2*d) with hle|hle
  · exact ⟨_,hy,hy0,hxy,hp,hle⟩
  obtain ⟨w,hw,heq,hpw⟩ := second_step hp hle
  have hd : 0 < d := a.dist.symm ▸ Nat.dist_pos_of_ne a.different.symm
  have hwh : w ≠ h := by intro e;rw [e,Nat.dist_self] at heq;omega
  have hwx : x ≠ w := by intro e;rw [← e,← a.dist] at heq;omega
  exact ⟨_,hw,hwh,hwx,hpw,heq.le⟩

lemma near_fault (hw : w ∈ S) (hw0 : w ≠ h) (hp : path h d S w)
    (hu : Nat.dist h w ≤ 2*d) (hy : y ∈ loose S h d) (hd : ¬d ∣ Nat.dist h y) :
    arc w y ∈ faults S h ∅ := by
  have hwy : w ≠ y := fun he ↦ (a.off hy).2.2 (he ▸ hp)
  refine arc_fault hw (mem_sdiff.mp hy).1 hwy hw0 (a.off hy).1 (notMem_empty _) ?_
  rintro ⟨A,hA,hg,hh,hw,hy⟩
  obtain ⟨r,hr⟩ := good_paths hg hA hh
  obtain ⟨hr',v,hv,hev⟩ := path_step (hr _ hw) hw0
  have hv0 : v ≠ h := by intro he;rw [he,Nat.dist_self] at hev;omega
  have hdr := two_pitches (path_divides hp) (path_divides (hr _ hw))
    ((a.least v hv hv0).trans_eq hev) hu (Nat.dist_pos_of_ne hw0.symm)
  exact hd (hdr.trans (path_divides (hr _ hy)))

lemma unique_off (hn : ∀ u ∈ loose S h d, ¬d ∣ Nat.dist h u) :
    #(loose S h d) ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨w,hw,hw0,hxw,hp,hu⟩ := a.witness_near
  by_contra he
  have hl := rectangle hxw he (a.off hy).2.1 (a.off hz).2.1
    (fun e ↦ (a.off hy).2.2 (e ▸ hp)) (fun e ↦ (a.off hz).2.2 (e ▸ hp))
    (a.star_fault hy) (a.star_fault hz) (a.near_fault hw hw0 hp hu hy (hn _ hy))
    (a.near_fault hw hw0 hp hu hz (hn _ hz))
  have := four_to_three a.cut a.mem a.positive a.two
  omega

end Few
end Erdos272.Faults
