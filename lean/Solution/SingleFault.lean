import Solution.Nearest
namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

lemma two_pitches (h1 : d ∣ a) (h2 : u ∣ a) (hl : d ≤ u) (hu : a ≤ 2*d) (ha : 0 < a) : d ∣ u := by
  rcases eq_or_lt_of_le hl with h|h
  · rw [h]
  obtain ⟨k,hk⟩ := h2
  by_cases hk' : 2 ≤ k
  · have := Nat.mul_le_mul_left u hk'
    omega
  interval_cases k
  · rw [mul_zero] at hk
    omega
  · rw [mul_one] at hk;simpa [hk] using h1

lemma second_step (hp : path h d S z) (hu : 2*d < Nat.dist h z) :
    ∃ w ∈ S, Nat.dist h w = 2*d ∧ path h d S w := by
  unfold Nat.dist at hu ⊢
  rcases hp with ⟨k,hk,hp⟩|⟨k,hk,hp⟩
  · have hk' : 2 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left d h.le
      omega
    exact ⟨h-d*2,hp 2 hk',by omega,Or.inl ⟨2,by omega,fun i hi ↦ hp i (hi.trans hk')⟩⟩
  · have hk' : 2 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left d h.le
      omega
    exact ⟨h+d*2,hp 2 hk',by omega,Or.inr ⟨2,rfl,fun i hi ↦ hp i (hi.trans hk')⟩⟩

lemma fourth_site (hl : 4 ≤ #S) (hx0 : x ≠ h) (hy0 : y ≠ h) (hxy : x ≠ y) :
    ∃ z ∈ S, z ≠ h ∧ z ≠ x ∧ z ≠ y := by
  by_contra! hbad
  have hu : S ⊆ ({h,x,y} : Row) := by
    intro w hw
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr fun hn ↦ or_iff_not_imp_left.mpr fun hn' ↦ hbad w hw hn hn'
  have he : #({h,x,y} : Row) = 3 := by simp [hx0.symm,hy0.symm,hxy]
  have := card_le_card hu
  omega

lemma sole_divides (hc : protectedCut H D h) (hs : S ∈ H)
    (hh : 0 < h) (hn : #(faults S h D) ≤ 1) (hl : 4 ≤ #S)
    (hx : x ∈ S) (hy : y ∈ S) (hx0 : x ≠ h) (hy0 : y ≠ h) (hxy : x ≠ y)
    (hmin : ∀ w ∈ S, w ≠ h → Nat.dist h x ≤ Nat.dist h w)
    (ho : ¬ path h (Nat.dist h x) S y) (hp : arc x y ∈ faults S h D) :
    Nat.dist h x ∣ Nat.dist h y := by
  let d := Nat.dist h x
  have hd : 0 < d := by unfold d Nat.dist;omega
  obtain ⟨z,hz,hz0,hzx,hzy⟩ := fourth_site hl hx0 hy0 hxy
  have hw : witnessed h S x z := by
    by_contra hh'
    have hq := arc_exclusive hc hs hh hn hx hz hx0 hz0 hzx.symm hh'
    have := arc_inj (card_le_one.mp hn _ hp _ hq)
    omega
  obtain ⟨A,ha,hA,hhA,hxA,hzA⟩ := hw
  obtain ⟨k,hk⟩ := good_paths hA ha hhA
  have hpz : path h d S z := by unfold d;rw [← nearest hx0 hmin (hk _ hxA)];exact hk _ hzA
  have hu : ∃ w ∈ S, w ≠ h ∧ w ≠ x ∧ w ≠ y ∧
      path h d S w ∧ Nat.dist h w ≤ 2*d := by
    rcases le_or_gt (Nat.dist h z) (2*d) with hle|hle
    · exact ⟨z,hz,hz0,hzx,hzy,hpz,hle⟩
    obtain ⟨w,hw,heq,hw'⟩ := second_step hpz hle
    have hwh : w ≠ h := by
      rintro rfl
      simp only [Nat.dist_self] at heq
      omega
    have hwx : w ≠ x := by rintro rfl;change d = 2*d at heq;omega
    exact ⟨w,hw,hwh,hwx,fun hwy ↦ ho (hwy ▸ hw'),hw',heq.le⟩
  obtain ⟨w,hw,hw0,hwx,hwy,hpw,hle⟩ := hu
  have hw' : witnessed h S w y := by
    by_contra hh'
    have hq := arc_exclusive hc hs hh hn hw hy hw0 hy0 hwy hh'
    have := arc_inj (card_le_one.mp hn _ hp _ hq)
    omega
  obtain ⟨B,hb,hB,hhB,hwB,hyB⟩ := hw'
  obtain ⟨r,hr⟩ := good_paths hB hb hhB
  obtain ⟨hr',v,hv,hev⟩ := path_step (hr _ hwB) hw0
  have hv0 : v ≠ h := by intro h';rw [h',Nat.dist_self] at hev;omega
  have hdr := two_pitches (path_divides hpw) (path_divides (hr _ hwB))
    ((hmin v hv hv0).trans_eq hev) hle (by unfold Nat.dist;omega)
  exact hdr.trans (path_divides (hr _ hyB))

theorem sole_rare (hc : protectedCut H D h) (hs : S ∈ H) (hb : S ⊆ Icc 1 n)
    (hh : h ∈ S) (hg : ¬ Good S) (hl : 4 ≤ #S) (hn : #(faults S h D) ≤ 1) :
    ∃ p ∈ faults S h D, p ∈ rare n h := by
  have h0 := (mem_Icc.mp (hb hh)).1
  have hpos : (S.erase h).Nonempty := card_pos.mp (by rw [card_erase_of_mem hh];omega)
  obtain ⟨x,hx,hmin⟩ := exists_min_image (S.erase h) (Nat.dist h) hpos
  obtain ⟨hx0,hx'⟩ := mem_erase.mp hx
  have hm : ∀ w ∈ S, w ≠ h → Nat.dist h x ≤ Nat.dist h w :=
    fun w hw he ↦ hmin w (mem_erase.mpr ⟨he,hw⟩)
  obtain ⟨y,hy,hy0,hxy,hp⟩ := obstruction hb hh hx' hx0 hg
  have hw : ¬ witnessed h S x y := by
    rintro ⟨A,ha,hA,hhA,hxA,hyA⟩
    obtain ⟨d,hpaths⟩ := good_paths hA ha hhA
    exact hp ((nearest hx0 hm (hpaths _ hxA)) ▸ hpaths _ hyA)
  have he := arc_exclusive hc hs h0 hn hx' hy hx0 hy0 hxy hw
  have hd := sole_divides hc hs h0 hn hl hx' hy hx0 hy0 hxy hm hp he
  exact ⟨_,he,mem_filter.mpr ⟨faults_outside hb he,arc_div hd⟩⟩

end Erdos272.Scale
