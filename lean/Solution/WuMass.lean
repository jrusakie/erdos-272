import Solution.WuOccupied

namespace Erdos272.Wu
open Finset
open scoped Classical

variable {F : Family} {x g n z r s b c i j p q : ℕ} {S T E : Row}

/-- A missing-layer tariff can only use a prime dividing the actual gap. -/
def valid (b g : ℕ) := (slots b).filter fun u ↦ u.1 ∣ g

noncomputable def users (F : Family) (x g b : ℕ) :=
  F.filter fun S ↦ ∃ p i, Cost F x g S b p i

lemma Cost.prime_dvd (h : Cost F x g S b p i) : p ∣ g := by
  rcases h with ⟨_,c,j,_,h⟩|⟨u,z,_,_,h⟩
  · exact dvd_trans (dvd_pow_self _ h.hj.ne') h.power.1
  · exact dvd_trans (dvd_mul_left _ _) h.complete.1

lemma users_card (hf : IsArithInterSet n F) (hg : 0 < g) (b : ℕ) :
    #(users F x g b) ≤ #(valid b g) := by
  have hh : ∀ S ∈ users F x g b, ∃ u : Mark, Cost F x g S b u.1 u.2 := by
    intro S hs
    obtain ⟨p,i,h⟩ := (mem_filter.mp hs).2
    exact ⟨(p,i),h⟩
  choose! f h using hh
  apply card_le_card_of_injOn f
  · intro S hs
    exact mem_filter.mpr ⟨(h S hs |>.pay hg).2.2,(h S hs).prime_dvd⟩
  · intro S hs T ht he
    have hu := (mem_filter.mp hs).1
    have hv := (mem_filter.mp ht).1
    by_contra hn
    exact cost_unique hg hu hv hn (hf.2 hu hv hn) (h S hs) (he.symm ▸ h T ht)

lemma pay_row {w : Row → ℕ} (hg : 0 < g) (hs : S ∈ F) (hc : Layer x g S 1)
    (hw : w S ≤ q) (hl : ∀ r, Principal x g S r → w S ≤ #(loose S x (g/r))) :
    w S ≤ #(direct F x g S) + ∑ b ∈ occupied F x g, if S ∈ users F x g b then q else 0 := by
  by_cases hu : Bill F x g S
  · obtain ⟨b,p,i,hb⟩ := hu
    obtain ⟨hb',ho,_⟩ := hb.pay hg
    have hd : b ∈ occupied F x g :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ho.1,hg.ne'⟩,hb',S,hs,ho⟩
    have hm : S ∈ users F x g b := mem_filter.mpr ⟨hs,p,i,hb⟩
    have h := single_le_sum (f:=fun a ↦ if S ∈ users F x g a then q else 0)
      (fun a _ ↦ Nat.zero_le _) hd
    rw [ite_eq_left hm] at h
    exact hw.trans (h.trans (Nat.le_add_left _ _))
  have ho : ∃ r, Principal x g S r := by
    by_contra hn
    obtain ⟨hx,hy⟩ := layer_anchors hc
    obtain ⟨p,c,j,h⟩ := gap_exists hg hx hy hn
    exact hu ⟨bank c,p,2,Or.inl ⟨rfl,c,j,rfl,h⟩⟩
  obtain ⟨r,hr⟩ := ho
  exact (hl _ hr).trans ((card_le_card (principal_direct hr hu)).trans (Nat.le_add_right _ _))

theorem weighted_layers {w : Row → ℕ} (hf : IsArithInterSet n F) (hg : 0 < g)
    (hc : ∀ S ∈ F, Layer x g S 1) (hE : ∀ S ∈ F, S ⊆ E) (hw : ∀ S ∈ F, w S ≤ q)
    (hl : ∀ S ∈ F, ∀ r, Principal x g S r → w S ≤ #(loose S x (g/r))) :
    (∑ S ∈ F, w S) + (∑ b ∈ occupied F x g, b.totient) ≤
      #(E \ {x,x+g}) + ∑ b ∈ occupied F x g, q * #(valid b g) := by
  have h := sum_le_sum (fun S hs ↦ pay_row hg hs (hc _ hs) (hw _ hs) (hl _ hs))
  rw [sum_add_distrib,sum_comm (s:=F) (t:=occupied F x g)] at h
  have hu : ∀ b, (∑ S ∈ F, if S ∈ users F x g b then q else 0) ≤ q * #(valid b g) := by
    intro b
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left q ((card_le_card
      (show F.filter (· ∈ users F x g b) ⊆ users F x g b from
        fun _ h' ↦ (mem_filter.mp h').2)).trans (users_card hf hg b))
  have hv := sum_le_sum (s:=occupied F x g) (fun b _ ↦ hu b)
  have he := direct_total hf hg hc hE
  omega

end Erdos272.Wu
