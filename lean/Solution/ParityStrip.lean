import Solution.ShellPayment

namespace Erdos272.Wu
open Finset Lanes Erdos272.Star
open scoped Classical
variable {F : Family} {h n x g t d z u r k : ℕ} {S T : Row}

lemma band_layer (_hd : 0 < d) (hg : g=d*t) (hb : Band d T) (hx : x ∈ T) (hy : x+g ∈ T) :
    Layer x g T t := by
  refine ⟨⟨d,hg.trans (mul_comm _ _)⟩,?_⟩
  intro i hi
  have he : x+g/t*i=x+d*i := by
    rcases Nat.eq_zero_or_pos t with ht|ht
    · simp [show i=0 by omega]
    rw [hg,Nat.mul_div_cancel _ ht]
  rw [he]
  have := Nat.mul_le_mul_left d hi
  exact hb.2.2 _ hx _ hy _ (by omega) (by omega) (Nat.add_mul_mod_self_left _ _ _)

lemma Free.val (hg : 0 < g) (ht : Layer x g T t) (hT : T ∈ F) (hn : S ≠ T)
    (hz : z ∈ T) (ha : Principal x g S r) (hu : Free F x g S z) :
    valTwo t < valTwo r := by
  obtain ⟨_,_,_,s,hs,hno⟩ := hu
  obtain rfl := Principal.unique ha hs
  have hr := Nat.pos_of_dvd_of_pos ha.1.1 hg
  have ht' := Nat.pos_of_dvd_of_pos ht.1 hg
  exact lt_of_not_ge (fun hv ↦ hno ⟨r.gcd t,Nat.gcd_dvd_left _ _,val_gcd hr ht' hv,
    T,hT,hn,hz,ht.down hg (Nat.gcd_dvd_right _ _)⟩)

lemma Free.odd (hg : 0 < g) (hgt : g=d*t) (hd : ¬2 ∣ d)
    (ht : Layer x g T t) (hT : T ∈ F) (hn : S ≠ T)
    (hz : z ∈ T) (hu : Free F x g S z) : False := by
  obtain ⟨r,hr,_⟩ := hu.2.2.2
  have hl := hu.val hg ht hT hn hz hr
  have h1 := hl.trans_le (val_le hr.1.1 hg)
  have hd0 := Nat.pos_of_mul_pos_right (show 0 < d*t by omega)
  have ht0 := Nat.pos_of_mul_pos_left (show 0 < d*t by omega)
  unfold valTwo at h1
  rw [hgt,Nat.factorization_mul hd0.ne' ht0.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd,zero_add] at h1
  exact h1.false

/-- A free selection covered by a period-two support has an odd
    quotient k of t and a principal order twice its complementary divisor. -/
lemma Free.twice (hf : IsArithInterSet n F) (hg : 0 < g) (hgt : g=2*t)
    (ht : Layer x g T t) (hT : T ∈ F) (hs : S ∈ F) (hn : S ≠ T)
    (hz : z ∈ T) (hu : Free F x g S z) :
    ∃ k u, k ≤ t ∧ ¬2 ∣ k ∧ t=u*k ∧ Principal x g S (u*2) ∧ path x (g/u) S z := by
  obtain ⟨r,hr,hno⟩ := hu.2.2.2
  have hr0 := Nat.pos_of_dvd_of_pos hr.1.1 hg
  have hnot : ¬ r ∣ t := fun hv ↦ hno ⟨r,dvd_refl _,le_rfl,T,hT,hn,hz,ht.down hg hv⟩
  obtain ⟨k,hk⟩ := hr.1.1
  have hk2 : ¬ 2 ∣ k := by
    rintro ⟨v,rfl⟩
    rw [mul_left_comm,hgt] at hk
    exact hnot ⟨v,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk⟩
  obtain ⟨u,hu'⟩ := (Nat.prime_two.dvd_mul.mp (show 2 ∣ r*k from ⟨t,hk.symm.trans hgt⟩)).resolve_right hk2
  have htk : t=u*k := by
    rw [hu',mul_assoc,hgt] at hk
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk
  have hr' : r=u*2 := hu'.trans (mul_comm _ _)
  clear hu'
  subst r
  have hu0 : 0 < u := by omega
  obtain ⟨v,huv,hv,hl,hp⟩ := principal_meet hg hr (hf.2 hs hT hn)
    (dvd_mul_right u 2) (ht.down hg (show u ∣ t from ⟨_,htk⟩))
  obtain ⟨w,rfl⟩ := huv
  have hw := (Nat.mul_dvd_mul_iff_left hu0).mp hv
  have he : w=1 := (Nat.dvd_prime Nat.prime_two).mp hw |>.resolve_right
    (fun h ↦ hno ⟨u*2,dvd_refl _,le_rfl,T,hT,hn,hz,h ▸ hl⟩)
  rw [he,mul_one] at hp
  exact ⟨k,u,Nat.le_of_dvd (by omega : 0 < t) ⟨u,htk.trans (mul_comm _ _)⟩,hk2,
    htk,hr,hp z (mem_inter.mpr ⟨hu.2.2.1,hz⟩)⟩

end Erdos272.Wu
