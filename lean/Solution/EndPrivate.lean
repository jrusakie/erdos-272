import Solution.EndWeights
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


def Base (G : Family) (a : ℕ) : Prop := ∀ S ∈ G, 3 ≤ #S ∧ first S = a

lemma Base.mem (hb : Base G a) (hs : S ∈ G) : a ∈ S := by
  obtain ⟨hl,ha⟩ := hb S hs
  rw [← ha]
  exact first_mem (card_pos.mp (by omega))

lemma Base.low (hb : Base G a) (hs : S ∈ G) (hx : x ∈ S) : a ≤ x :=
  (hb S hs).2.ge.trans (site_bounds hx).1

lemma pair_clear (h : Next S a d) (hs : ∀ i ∈ S, a ≤ i) (hy : y ≠ a+2*d) :
    ¬ Tail S (a+d,y) := by
  rintro ⟨z,hz,hz',he⟩
  change z < a+d at hz'
  change z+y=2*(a+d) at he
  have := hs z hz
  have hh := h.2.2 z hz
  omega

lemma lawful_pair (hf : IsArithInterSet n G) (hb : Base G a)
    (hs : S ∈ G) (hn : ¬Good S) :
    ∃ x ∈ S, ∃ y ∈ S, a < x ∧ x < y ∧ ¬Tail S (x,y) ∧
      ∀ T ∈ G, x ∈ T → y ∈ T → T=S := by
  have ha := hb.mem hs
  have hc := (hb _ hs).1
  have hpos : (S.erase a).Nonempty := card_pos.mp
    (by rw [card_erase_of_mem ha];omega)
  let d := first (S.erase a)-a
  obtain ⟨hne,hx⟩ := mem_erase.mp (first_mem hpos)
  have he : a+d = first (S.erase a) := Nat.add_sub_of_le (hb.low hs hx)
  have hd : 0 < d := by omega
  have h : Next S a d := by
    refine ⟨ha,he.symm ▸ hx,?_⟩
    intro z hz hzg
    exact he.le.trans (site_bounds (mem_erase.mpr ⟨hzg.ne',hz⟩)).1
  have hu : ¬ S ⊆ axis S a d := fun hv ↦ hn
    ((Subset.antisymm hv (axis_sub _ _ _)).symm ▸ axis_good hd (board_sub hf S hs) ha h.2.1)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hu
  have hp : ¬path a d S y := fun hv ↦ hy' (mem_filter.mpr ⟨hy,hv⟩)
  have hn' (k : ℕ) (hk : k ≤ 2) (he : a+d*k=y) : False := by
    apply hp
    right
    refine ⟨k,he,?_⟩
    intro j hj
    have := h.2.1
    have : j=0 ∨ j=1 ∨ j=k := by omega
    rcases this with rfl|rfl|rfl
    · simpa
    · simpa using h.2.1
    exact he.symm ▸ hy
  have h0 : y ≠ a := fun h ↦ hn' 0 (by decide) (by simp [h])
  have h1 : y ≠ a+d := fun h ↦ hn' 1 (by decide) (by simp [h])
  have h2 : y ≠ a+2*d := fun h ↦ hn' 2 (by decide) (by omega)
  have hut := hb.low hs hy
  refine ⟨a+d,h.2.1,y,hy,by omega,lt_of_le_of_ne (h.2.2 _ hy (by omega)) h1.symm,
    pair_clear h (fun _ hz ↦ hb.low hs hz) h2,?_⟩
  intro T ht htx hty
  by_contra hn
  exact hy' (fixed_gap (hf.2 hs ht (Ne.symm hn)) hd h (hb.mem ht) htx (mem_inter.mpr ⟨hy,hty⟩))

end Erdos272.EndTransfer
