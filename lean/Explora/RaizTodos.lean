import Explora.RaizLargo
import Explora.RaizCierre

/- The thresholds of the eleven tables for sets through the root of any size.
   Up to nine sites, the catalogue; beyond that, the farthest site is removed. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X P : Finset ℚ} {A B : ℕ} {r : Rule} {c y z : ℚ}

lemma stretch_insert (c x : ℚ) (X : Finset ℚ) :
    stretch c (insert x X) = insert (c*x) (stretch c X) := image_insert _ _ _

lemma low_c (hm : r ∈ rules) : r.c ≤ 6 := (fair r hm).2

lemma low_t (hm : r ∈ rules) : r.t ≤ 2*r.c := (fair r hm).1.2.2.1

lemma insert_seg : insert (((B+1 : ℕ):ℚ)) (seg A B) = seg A (B+1) := by
  ext x
  rw [mem_insert,mem_seg,mem_seg]
  constructor
  · rintro (rfl|⟨i,h1,h2,h3⟩)
    · exact ⟨((B+1 : ℕ):ℤ),by omega,by omega,by push_cast; ring⟩
    · exact ⟨i,h1,by omega,h3⟩
  · rintro ⟨i,h1,h2,rfl⟩
    rcases (by omega : i ≤ B ∨ i = ((B+1 : ℕ):ℤ)) with h3|h3
    · exact Or.inr ⟨i,h1,h3,rfl⟩
    · exact Or.inl (by rw [h3]; push_cast; ring)

lemma line_insert_seg : Line (insert (((B+1 : ℕ):ℚ)) (seg A B)) := by
  rw [insert_seg]
  exact line_of_seg

lemma not_int (hz : 0 < z) (h : ¬ ∃ Z : ℕ, (Z:ℚ) = z) (i : ℤ) : (i:ℚ) ≠ z := by
  rintro rfl
  have h1 : 0 < i := by exact_mod_cast hz
  exact h ⟨i.toNat,by exact_mod_cast Int.toNat_of_nonneg h1.le⟩

/-- One loose site against an interval of at least eight sites pays `c`. -/
lemma single_seg (hm : r ∈ rules) (hA : 7 ≤ A+B) (hy : y ∉ seg A B)
    (hn : ¬ Line (insert y (seg A B))) : r.c ≤ pull r.T (insert y (seg A B)) y := by
  wlog hy0 : 0 < y generalizing A B y
  · have hy1 : y ≠ 0 := fun h ↦ hy (h ▸ zero_mem_seg)
    have h1 : insert (-y) (seg B A) = stretch (-1) (insert y (seg A B)) := by
      rw [stretch_insert,stretch_neg_seg]
      exact congrArg (insert · _) (by ring)
    have h2 : -y ∉ seg B A := by
      rw [← stretch_neg_seg,show -y = -1*y by ring,mem_stretch (by norm_num)]
      exact hy
    have h3 := this (A:=B) (B:=A) (y:=-y) (by omega) h2
      (by rwa [h1,line_stretch (by norm_num)]) (by
        rcases lt_or_gt_of_ne hy1 with h|h
        · linarith
        · exact absurd h hy0)
    rwa [h1,show -y = -1*y by ring,pull_stretch (by norm_num)] at h3
  by_cases hint : ∃ Y : ℕ, (Y:ℚ) = y
  · obtain ⟨Y,rfl⟩ := hint
    have h1 := above_of_not hy
    have h2 : Y ≠ B+1 := by
      rintro rfl
      exact hn line_insert_seg
    exact (single_num table_ok primes6_ok hm (low_c hm) hA (by omega)).trans (single_int h1)
  · have h1 := pull_of_one (A:=A) (B:=B) (z:=y) r.T (subset_insert y _) (2*y)
      fun i h2 _ _ h3 ↦ single_frac hy0 (not_int hy0 hint) h2 h3
    have := low_c hm
    omega

/-- The same for an arbitrary progression through the root. -/
lemma single (hm : r ∈ rules) (hl : Line P) (h0 : (0:ℚ) ∈ P) (h8 : 8 ≤ #P) (hy : y ∉ P)
    (hn : ¬ Line (insert y P)) : r.c ≤ pull r.T (insert y P) y := by
  obtain ⟨d,hd,A,B,rfl⟩ := line_seg hl h0
  rw [card_stretch hd,card_seg] at h8
  obtain ⟨w,rfl⟩ : ∃ w, y = d*w := ⟨d⁻¹*y,(mul_inv_cancel_left₀ hd y).symm⟩
  rw [← stretch_insert] at hn ⊢
  rw [line_stretch hd] at hn
  rw [mem_stretch hd] at hy
  rw [pull_stretch hd]
  exact single_seg hm (by omega) hy hn

lemma erase_outer (hz : z ∉ insert y (seg A B)) :
    (insert z (insert y (seg A B))).erase z = insert y (seg A B) := erase_insert hz

lemma erase_inner (hy : y ∉ seg A B) (hz : z ∉ insert y (seg A B)) :
    (insert z (insert y (seg A B))).erase y = insert z (seg A B) := by
  rw [insert_comm]
  refine erase_insert fun h ↦ ?_
  rcases mem_insert.mp h with rfl|h
  · exact hz (mem_insert_self _ _)
  · exact hy h

/-- Two loose sites against an interval of at least eight sites pay `t` between them. -/
lemma double_seg (hm : r ∈ rules) (hA : 7 ≤ A+B) (hy : y ∉ seg A B)
    (hz : z ∉ insert y (seg A B)) (hmax : ∀ x ∈ insert z (insert y (seg A B)), |x| ≤ |z|)
    (hn : ¬ Near (insert z (insert y (seg A B)))) :
    r.t ≤ pull r.T (insert z (insert y (seg A B))) z+pull r.T (insert y (seg A B)) y := by
  wlog hz0 : 0 < z generalizing A B y z
  · have hz1 : z ≠ 0 := fun h ↦ hz (h ▸ mem_insert_of_mem zero_mem_seg)
    have h1 : insert (-y) (seg B A) = stretch (-1) (insert y (seg A B)) := by
      rw [stretch_insert,stretch_neg_seg]
      exact congrArg (insert · _) (by ring)
    have h2 : insert (-z) (insert (-y) (seg B A)) = stretch (-1) (insert z (insert y (seg A B))) := by
      rw [stretch_insert,← h1]
      exact congrArg (insert · _) (by ring)
    have h3 := this (A:=B) (B:=A) (y:=-y) (z:=-z) (by omega)
      (by rw [← stretch_neg_seg,show -y = -1*y by ring,mem_stretch (by norm_num)]; exact hy)
      (by rw [h1,show -z = -1*z by ring,mem_stretch (by norm_num)]; exact hz)
      (by
        intro x hx
        rw [h2] at hx
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        rw [show -1*w = -w by ring,abs_neg,abs_neg]
        exact hmax w hw)
      (by rwa [h2,near_stretch (by norm_num)])
      (by
        rcases lt_or_gt_of_ne hz1 with h|h
        · linarith
        · exact absurd h hz0)
    rwa [h2,h1,show -z = -1*z by ring,show -y = -1*y by ring,pull_stretch (by norm_num),
      pull_stretch (by norm_num)] at h3
  have hy1 : y ≠ 0 := fun h ↦ hy (h ▸ zero_mem_seg)
  have hl1 : ¬ Line (insert y (seg A B)) := fun h ↦
    hn ⟨z,mem_insert_self _ _,hz0.ne',(erase_outer hz).symm ▸ h⟩
  have hl2 : ¬ Line (insert z (seg A B)) := fun h ↦
    hn ⟨y,mem_insert_of_mem (mem_insert_self _ _),hy1,(erase_inner hy hz).symm ▸ h⟩
  have hs := single_seg hm hA hy hl1
  have hc := low_c hm
  have ht := low_t hm
  have hsub : seg A B ⊆ insert z (insert y (seg A B)) :=
    (subset_insert _ _).trans (subset_insert _ _)
  by_cases hint : ∃ Z : ℕ, (Z:ℚ) = z
  · obtain ⟨Z,rfl⟩ := hint
    have hB := above_of_not (A:=A) fun h ↦ hz (mem_insert_of_mem h)
    have hB1 : Z ≠ B+1 := by
      rintro rfl
      exact hl2 line_insert_seg
    by_cases hD : ∃ D : ℕ, 0 < D ∧ D ∣ Z ∧ y = (Z:ℚ)-D ∧ Z ≤ B+2*D
    · obtain ⟨D,h1,h2,rfl,h4⟩ := hD
      have h5 := Nat.le_of_dvd (by omega) h2
      have h6 : (Z:ℚ)-D = ((Z-D : ℕ):ℚ) := (Nat.cast_sub h5).symm
      rw [h6] at hy hl1
      have h7 := above_of_not hy
      have h8 : Z-D ≠ B+1 := by
        intro h9
        rw [h9] at hl1
        exact hl1 line_insert_seg
      refine (double_num table_ok primes6_ok hm hc (by omega) hA h2 h4 (by omega)).trans
        (Nat.add_le_add ?_ ?_)
      · refine total_le_pull hsub fun i hi hi1 hi2 hl ↦ ?_
        rcases double_int hB hi hi1 hi2 hl with h9|⟨E,_,_,h9,h10,_⟩
        · exact Or.inl h9
        · have h11 : (D:ℚ) = E := by linarith
          have h12 : D = E := by exact_mod_cast h11
          exact Or.inr (h12 ▸ h9)
      · rw [h6]
        exact single_int h7
    · have h1 : r.c ≤ pull r.T (insert (Z:ℚ) (insert y (seg A B))) Z := by
        refine (single_num table_ok primes6_ok hm hc hA (by omega)).trans
          (total_le_pull hsub fun i hi hi1 hi2 hl ↦ Or.inl ?_)
        rcases double_int hB hi hi1 hi2 hl with h9|⟨E,h2,h3,_,h4,h5⟩
        · exact h9
        · exact absurd ⟨E,h2,h3,h4,h5⟩ hD
      omega
  · have h1 := pull_of_one (A:=A) (B:=B) (z:=z) r.T hsub (2*y) fun i h2 h3 h4 h5 ↦
      double_frac hz0 (not_int hz0 hint) (fun x hx ↦ (hmax x hx).trans (abs_of_pos hz0).le) h2 h3 h4 h5
    omega

lemma double (hm : r ∈ rules) (h0 : (0:ℚ) ∈ X) (hz : z ∈ X) (hz0 : z ≠ 0)
    (hmax : ∀ x ∈ X, |x| ≤ |z|) (hy : y ∈ X.erase z) (hy0 : y ≠ 0)
    (hl : Line ((X.erase z).erase y)) (h10 : 10 ≤ #X) (hn : ¬ Near X) :
    r.t ≤ pull r.T X z+pull r.T (X.erase z) y := by
  have h1 : (0:ℚ) ∈ (X.erase z).erase y := mem_erase.mpr ⟨hy0.symm,mem_erase.mpr ⟨hz0.symm,h0⟩⟩
  have h2 : #((X.erase z).erase y) = #X-2 := by
    rw [card_erase_of_mem hy,card_erase_of_mem hz]
    omega
  have h3 : insert y ((X.erase z).erase y) = X.erase z := insert_erase hy
  have h4 : insert z (X.erase z) = X := insert_erase hz
  have h5 : y ∉ (X.erase z).erase y := notMem_erase _ _
  have h6 : z ∉ X.erase z := notMem_erase _ _
  obtain ⟨d,hd,A,B,h7⟩ := line_seg hl h1
  rw [h7] at h2 h3 h5
  rw [card_stretch hd,card_seg] at h2
  obtain ⟨v,rfl⟩ : ∃ v, y = d*v := ⟨d⁻¹*y,(mul_inv_cancel_left₀ hd y).symm⟩
  obtain ⟨w,rfl⟩ : ∃ w, z = d*w := ⟨d⁻¹*z,(mul_inv_cancel_left₀ hd z).symm⟩
  rw [← stretch_insert] at h3
  rw [← h3] at h4 h6 ⊢
  rw [← stretch_insert] at h4
  rw [← h4] at hn hmax ⊢
  rw [mem_stretch hd] at h5 h6
  rw [near_stretch hd] at hn
  rw [pull_stretch hd,pull_stretch hd]
  refine double_seg hm (by omega) h5 h6 (fun x hx ↦ ?_) hn
  have h8 := hmax _ ((mem_stretch hd).mpr hx)
  rw [abs_mul,abs_mul] at h8
  exact le_of_mul_le_mul_left h8 (abs_pos.mpr hd)

/-- **Thresholds without restriction on size or board.** -/
theorem pays_all (hm : r ∈ rules) : ∀ (N : ℕ) (X : Finset ℚ), #X ≤ N → (0:ℚ) ∈ X → Pays r X := by
  have hfair := fun r hm ↦ (fair r hm).1
  intro N
  induction N with
  | zero =>
    intro X h1 h0
    exact absurd (card_pos.mpr ⟨_,h0⟩) (by omega)
  | succ N ih =>
    intro X hN h0
    rcases Nat.lt_or_ge #X 10 with h9|h10
    · exact pays_small hfair closed rooted h0 (by omega) r hm
    have hk := (hfair r hm).2.2.2
    intro hl
    refine ⟨fun h ↦ by omega,fun _ ↦ ?_⟩
    obtain ⟨z,hz,hmax⟩ := exists_max_image X (fun x ↦ |x|) ⟨0,h0⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h1 : X ⊆ {0} := fun x hx ↦ by
        have h2 := hmax x hx
        rw [abs_zero] at h2
        exact mem_singleton.mpr (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg x)))
      have := card_le_card h1
      rw [card_singleton] at this
      omega
    have htop := weight_top (T:=r.T) h0 hz hz0 hmax
    have hcard := card_erase_of_mem hz
    have h0' : (0:ℚ) ∈ X.erase z := mem_erase.mpr ⟨hz0.symm,h0⟩
    by_cases hl' : Line (X.erase z)
    · refine ⟨?_,fun hn ↦ absurd ⟨z,hz,hz0,hl'⟩ hn⟩
      have h1 := single hm hl' h0' (by omega) (notMem_erase z X) (by rwa [insert_erase hz])
      rw [insert_erase hz] at h1
      omega
    obtain ⟨h1,h2⟩ := (ih (X.erase z) (by omega) h0' hl').2 (by omega)
    refine ⟨by omega,fun hn ↦ ?_⟩
    by_cases hn' : Near (X.erase z)
    · obtain ⟨y,hy,hy0,h3⟩ := hn'
      have h4 := double hm h0 hz hz0 hmax hy hy0 h3 h10 hn
      have h5 := two_pull_le r.T h0' hy
      omega
    · have := h2 hn'
      omega

end Erdos272.Plano.Raiz

#print axioms Erdos272.Plano.Raiz.pays_all
