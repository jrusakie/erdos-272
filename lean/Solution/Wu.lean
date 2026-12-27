import Solution.WuMark

/- The sparse bound of P. Wu. The application allows A to be any
   common subset, as long as it is different from every row.
   See O'Keefe, "Rows through a fixed progression", for the
   repeated selections argument. -/
namespace Erdos272.Wu
open Finset
open scoped Classical

variable {F : Family} {x g n z r s b p i : ℕ} {S T A : Row}

def Stored (F : Family) (x g : ℕ) (S : Row) (z : ℕ) : Prop :=
  x < z ∧ z < x+g ∧ ∃ b p i, Cost F x g S b p i ∧ z=x+g/b*idx b (p,i)

def Claim (F : Family) (A : Row) (x g : ℕ) (S : Row) (z : ℕ) : Prop :=
  z ∈ S ∧ z ∉ A ∧ (Alone F S z ∨ Free F x g S z ∨ Stored F x g S z)

lemma store (hg : 0 < g) (ha : ∀ z, x < z → z < x+g → z ∉ A)
    (h : Cost F x g S b p i) : ∃ z, Claim F A x g S z := by
  obtain ⟨hb,hl,hi⟩ := h.pay hg
  obtain ⟨h0,h1,_⟩ := idx_mem hb hi
  have hd := pitch_pos hg hl.1
  have hp := Nat.mul_pos hd h0
  have hu := Nat.mul_lt_mul_of_pos_left h1 hd
  rw [Nat.div_mul_cancel hl.1] at hu
  refine ⟨_,hl.2 _ h1.le,ha _ (by omega) (by omega),Or.inr (Or.inr ?_)⟩
  exact ⟨by omega,by omega,b,p,i,h,rfl⟩

lemma exists_claim (hf : IsArithInterSet n F) (hg : 0 < g)
    (ha : ∀ z, x < z → z < x+g → z ∉ A) (ha' : ∀ S ∈ F, A ⊆ S)
    (hc : ∀ S ∈ F, Layer x g S 1) (hs : S ∈ F) (hneq : S ≠ A)
    (hn : ¬Good S) : ∃ z, Claim F A x g S z := by
  by_cases hu : ∀ T ∈ F, S=T
  · have hnot : ¬ S ⊆ A := fun h ↦ hneq (Subset.antisymm h (ha' _ hs))
    obtain ⟨z,hz,hz'⟩ := not_subset.mp hnot
    exact ⟨z,hz,hz',Or.inl (fun T ht he ↦ (he (hu T ht)).elim)⟩
  by_cases hsh : ∀ z ∈ S, ∃ T ∈ F, S ≠ T ∧ z ∈ T
  swap
  · push Not at hsh hu
    obtain ⟨z,hz,hp⟩ := hsh
    obtain ⟨T,ht,hne⟩ := hu
    exact ⟨z,hz,fun h ↦ hp T ht hne (ha' _ ht h),Or.inl hp⟩
  by_cases ho : ∃ r, Principal x g S r
  · obtain ⟨r,hr⟩ := ho
    obtain ⟨z,hz,he,hf',hp⟩ := off_run hf hg hs hc hn hr hsh
    by_cases hw : ∃ u, Bid F x g S z r u
    · obtain ⟨u,p,hp',hd,hu,hv,hor,hmax⟩ := winning hf hg hs hr hz hp hw
      exact store hg ha (show Cost F x g S (u*p) p (side x z) from
        Or.inr ⟨u,z,rfl,rfl,mk_repeated hg hr (by omega) hp' hd hu hv hor hmax⟩)
    · have hna : z ∉ A := by
        obtain ⟨T,hT,hz'⟩ := hf'
        exact fun h ↦ hz' (ha' _ hT h)
      exact ⟨z,hz,hna,Or.inr (Or.inl ⟨he,hf',hz,r,hr,hw⟩)⟩
  · obtain ⟨hx,hy⟩ := layer_anchors (hc S hs)
    obtain ⟨p,c,j,h⟩ := gap_exists hg hx hy ho
    exact store hg ha (show Cost F x g S (bank c) p 2 from Or.inl ⟨rfl,c,j,rfl,h⟩)

lemma claim_unique (hf : IsArithInterSet n F) (hg : 0 < g)
    (hs : S ∈ F) (ht : T ∈ F) (hc : Claim F A x g S z) (hc' : Claim F A x g T z) : S=T := by
  by_contra hne
  obtain ⟨hz,_,h⟩ := hc
  obtain ⟨hz',_,h'⟩ := hc'
  rcases h with ha|h
  · exact ha T ht hne hz'
  rcases h' with ha|h'
  · exact ha S hs (Ne.symm hne) hz
  rcases h with hu|⟨hl,hh,b,p,i,h,rfl⟩
  · rcases h' with hu'|⟨hl,hh,_⟩
    · exact no_free hg hs ht hne hu hu'
    · have := hu.1;omega
  · rcases h' with hu'|⟨_,_,c,q,j,h',he⟩
    · have := hu'.1;omega
    obtain ⟨hb,hd,hi⟩ := h.pay hg
    obtain ⟨hc,hd',hj⟩ := h'.pay hg
    obtain ⟨rfl,heq⟩ := point_inj hg hd.1 hd'.1 hb hc hi hj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact cost_unique hg hs ht hne (hf.2 hs ht hne) h h'

lemma consecutive (ha : 2 ≤ #A) :
    ∃ x ∈ A, ∃ g > 0, x+g ∈ A ∧ ∀ z, x < z → z < x+g → z ∉ A := by
  have h := card_pos.mp (show 0 < #A by omega)
  let x := A.min' h
  have hx : x ∈ A := min'_mem A h
  have h' : (A.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx];omega)
  let y := (A.erase x).min' h'
  have hy : y ∈ A.erase x := min'_mem _ _
  obtain ⟨hne,hy'⟩ := mem_erase.mp hy
  have hl : x ≤ y := min'_le A y hy'
  refine ⟨x,hx,y-x,by omega,by rwa [Nat.add_sub_of_le hl],?_⟩
  intro z hxz hzy hz
  have hu : y ≤ z := min'_le _ z (mem_erase.mpr ⟨hxz.ne',hz⟩)
  omega

theorem injective (hf : IsArithInterSet n F) (ha : 2 ≤ #A)
    (hc : ∀ S ∈ F, A ⊆ S) (hne : ∀ S ∈ F, S ≠ A) (hn : ∀ S ∈ F, ¬ Good S) :
    ∃ f : Row → ℕ, (∀ S ∈ F, f S ∈ S \ A) ∧ Set.InjOn f (F : Set Row) := by
  obtain ⟨x,hx,g,hg,hy,hz⟩ := consecutive ha
  have hb : ∀ S ∈ F, Layer x g S 1 := fun S hs ↦ layer_one (hc S hs hx) (hc S hs hy)
  choose! f h using (fun S (hs : S ∈ F) ↦
    exists_claim hf hg hz hc hb hs (hne S hs) (hn S hs))
  refine ⟨f,fun S hs ↦ mem_sdiff.mpr ⟨(h S hs).1,(h S hs).2.1⟩,?_⟩
  intro S hs T ht he
  exact claim_unique hf hg hs ht (h S hs) (he.symm ▸ h T ht)

theorem sparse (hf : IsArithInterSet n F) (ha : 2 ≤ #A)
    (hc : ∀ S ∈ F, A ⊆ S) (hne : ∀ S ∈ F, S ≠ A) (hn : ∀ S ∈ F, ¬ Good S) :
    #F ≤ #((F.biUnion id) \ A) := by
  obtain ⟨f,hm,hi⟩ := injective hf ha hc hne hn
  apply card_le_card_of_injOn f _ hi
  intro S hs
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp (hm S hs)
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨S,hs,hz⟩,hz'⟩

end Erdos272.Wu
