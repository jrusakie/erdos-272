import Solution.WuBid

namespace Erdos272.Wu
open Finset Erdos272.Star

variable {F : Family} {x g n z r s u t p : ℕ} {S T U : Row}

def Alone (F : Family) (S : Row) (z : ℕ) := ∀ T ∈ F, S ≠ T → z ∉ T

lemma shared_near (hf : IsArithInterSet n F) (hg : 0 < g) (hs : S ∈ F)
    (ho : Principal x g S r) (ht : T ∈ F) (hne : S ≠ T) (hh : Layer x g T 1)
    (ha : x+g/r ∈ T) : ∀ z ∈ S ∩ T, path x (g/r) S z := by
  obtain ⟨t,_,htr,_,hp⟩ := principal_meet hg ho (hf.2 hs ht hne) (one_dvd _) hh
  have hr := Nat.pos_of_dvd_of_pos ho.1.1 hg
  have hd := dvd_trans htr ho.1.1
  have hx : x+g/r ∈ S := by simpa using ho.1.2 1 hr
  have hl := pitch_pos hg ho.1.1
  rcases hp _ (mem_inter.mpr ⟨hx,ha⟩) with ⟨k,hk,_⟩|⟨k,hk,_⟩
  · omega
  have hdiv : g/t ∣ g/r := ⟨k,(Nat.add_left_cancel hk).symm⟩
  have h := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd ho.1.1) hdiv
  rw [Nat.div_div_self ho.1.1 hg.ne',Nat.div_div_self hd hg.ne'] at h
  rwa [Nat.dvd_antisymm h htr]

lemma inside_linked (hg : 0 < g) (ho : Principal x g S r)
    (hz : z ∈ S ∩ T) (hl : x ≤ z) (hu : z ≤ x+g) (ht : Layer x g T 1)
    (hf : Good (S ∩ T)) : path x (g/r) S z := by
  obtain ⟨t,_,htr,_,hp⟩ := principal_meet hg ho hf (one_dvd _) ht
  have hd := Nat.div_dvd_div_left ho.1.1 htr
  obtain ⟨k,hk⟩ := hd
  right
  rcases hp z hz with ⟨i,hi,_⟩|⟨i,hi,_⟩
  · exact ⟨0,by omega,fun j hj ↦ ho.1.2 j (by omega)⟩
  rw [hk,mul_assoc] at hi
  have hil : k*i ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ (pitch_pos hg ho.1.1)
    rw [Nat.div_mul_cancel ho.1.1]
    omega
  exact ⟨k*i,hi,fun j hj ↦ ho.1.2 j (hj.trans hil)⟩

lemma off_run (hf : IsArithInterSet n F) (hg : 0 < g) (hs : S ∈ F)
    (hc : ∀ T ∈ F, Layer x g T 1) (hn : ¬Good S) (ho : Principal x g S r)
    (hsh : ∀ z ∈ S, ∃ T ∈ F, S ≠ T ∧ z ∈ T) :
    ∃ z ∈ S, (x > z ∨ x+g < z) ∧ (∃ T ∈ F, z ∉ T) ∧ ¬path x (g/r) S z := by
  have he : ¬∀ z ∈ S, path x (g/r) S z := by
    intro hp
    obtain ⟨hx,hy⟩ := layer_anchors ho.1
    have hd := pitch_pos hg ho.1.1
    obtain ⟨l,a,hl,_,_,he⟩ := paths_grid (mem_powerset.mp (hf.1 hs)) hx hy (by omega) hd hp
    exact hn (he.symm ▸ grid_good hd hl)
  push Not at he
  obtain ⟨z,hz,hp⟩ := he
  have hext : x > z ∨ x+g < z := by
    obtain ⟨T,ht,hne,hzt⟩ := hsh z hz
    by_contra! h
    exact hp (inside_linked hg ho (mem_inter.mpr ⟨hz,hzt⟩) h.1 h.2 (hc T ht) (hf.2 hs ht hne))
  have hr := Nat.pos_of_dvd_of_pos ho.1.1 hg
  have hx : x+g/r ∈ S := by simpa using ho.1.2 1 hr
  obtain ⟨T,ht,hne,hxt⟩ := hsh _ hx
  exact ⟨z,hz,hext,⟨T,ht,fun hzt ↦ hp (shared_near hf hg hs ho ht hne
    (hc T ht) hxt z (mem_inter.mpr ⟨hz,hzt⟩))⟩,hp⟩

def Free (F : Family) (x g : ℕ) (S : Row) (z : ℕ) : Prop :=
  (z < x ∨ x+g < z) ∧ (∃ T ∈ F, z ∉ T) ∧ z ∈ S ∧
  ∃ r, Principal x g S r ∧ ¬∃ t, Bid F x g S z r t

lemma no_free (hg : 0 < g) (hs : S ∈ F) (ht : T ∈ F) (hne : S ≠ T)
    (hf : Free F x g S z) (hf' : Free F x g T z) : False := by
  obtain ⟨_,_,hz,r,hr,hb⟩ := hf
  obtain ⟨_,_,hz',s,hss,hb'⟩ := hf'
  have hr0 := Nat.pos_of_dvd_of_pos hr.1.1 hg
  have hs0 := Nat.pos_of_dvd_of_pos hss.1.1 hg
  rcases le_total (valTwo r) (valTwo s) with h|h
  · exact hb ⟨Nat.gcd r s,Nat.gcd_dvd_left _ _,val_gcd hr0 hs0 h,T,ht,hne,hz',
      hss.1.down hg (Nat.gcd_dvd_right _ _)⟩
  · exact hb' ⟨Nat.gcd s r,Nat.gcd_dvd_left _ _,val_gcd hs0 hr0 h,S,hs,hne.symm,hz,
      hr.1.down hg (Nat.gcd_dvd_right _ _)⟩

end Erdos272.Wu
