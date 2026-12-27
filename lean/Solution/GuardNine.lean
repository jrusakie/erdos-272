import Solution.NineBoard

namespace Erdos272.Check
open Diagram Finset
open scoped Classical
variable {n a b i j u v A k X : ℕ} {S T P Q : Row} {F G : Family} {L : List ℕ}

def avoid (n X : ℕ) : List ℕ → ℕ
  | [] => X
  | v::L => avoid n (X &&& fan v n (2^v-1)) L

lemma avoid_spec (hi : X.testBit i = true) (hn : i < 2^n)
    (hl : ∀ v ∈ L, v &&& i ≠ v) : (avoid n X L).testBit i = true := by
  induction L generalizing X with
  | nil => exact hi
  | cons v L ih =>
    rw [avoid]
    apply ih _ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    rw [Nat.testBit_and,hi,Bool.true_and]
    apply fan_bit v hn
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact lt_of_le_of_ne Nat.and_le_left (hl v (List.mem_cons_self ..))

lemma free_nine (hf : IsArithInterSet n F) (hh : NoNine F) (hs : S ∈ F) :
    ∀ v ∈ nines n, v &&& word S ≠ v := by
  intro v hv h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have hc := List.mem_range.mp hi
  have hu : runs (i+1) 1 9 ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hj
    exact mem_Icc.mpr (by omega)
  have he := mem_powerset.mp (hf.1 hs)
  rw [← mask_run (by omega : 1 ≤ i+1),← word_inter hu he] at h
  exact hh S hs (i+1) (inter_eq_left.mp (word_inj (inter_subset_left.trans hu) hu h))

lemma nine_guard (hc : catalogue n A (pool n) = true) (hf : IsArithInterSet n F)
    (hs : S ∈ F) (hu : runs a 1 9 ⊆ S) :
    Inside (F.image word) (guards n A (word (runs a 1 9))) := by
  have hb := hu.trans (mem_powerset.mp (hf.1 hs))
  intro x hx
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
  have hv := mem_powerset.mp (hf.1 ht)
  apply fan_bit _ (word_lt hv)
  rw [← word_inter hb hv,Nat.testBit_or,Bool.or_eq_true]
  rcases (runs a 1 9 ∩ T).eq_empty_or_nonempty with h|h
  · right;simp [h,word,bits]
  exact .inl (valid_word hc (inter_subset_left.trans hb)
    (covered hf (run_good a (by decide) (by decide)) hs hu ht h))

theorem forests (hn : 1 ≤ n) (hu : n ≤ 14) (hc : catalogue n A (pool n) = true)
    (hl : sevenList n L = true) {f g : Forest}
    (hbig : validate n A k f (nines n) X 1 = true)
    (hsmall : validate n A k g L (avoid n X (nines n)) ((n-1)/4+1) = true)
    (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F)
    (hG : G ⊆ F) (hi : Inside (G.image word) X) : #(G.image word) ≤ k := by
  obtain ⟨hg,_,hb,_⟩ := start hn hf hst hc
  have hsub : G.image word ⊆ F.image word := image_mono _ hG
  have hg' : Clique A (G.image word) :=
    fun x hx y hy ↦ hg x (hsub hx) y (hsub hy)
  have hb' : SizeBits (G.image word) n := fun x hx ↦ hb x (hsub hx)
  by_cases hh : NoNine F
  · have hs : Inside (G.image word) (avoid n X (nines n)) := by
      intro x hx
      apply avoid_spec (hi x hx) (hb' x hx)
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
      exact free_nine hf hh (hG hS)
    let V := (reserve F).image word
    have hv : V ⊆ L.toFinset := by
      intro x hx
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hx
      exact has_seven hl (in_sevens hf hP)
    have hcard : #V = #(reserve F) := card_image_iff.mpr (fun _ hx _ hy ↦
      word_inj (mem_sept.mp (in_sevens hf hx)).1 (mem_sept.mp (in_sevens hf hy)).1)
    have hq : (n-1)/4 < #(reserve F) := (octave_many hn hf hst
      (no_nine_octaves hu hf hh)).trans_le (card_le_card (filter_subset _ _))
    apply validation hsmall hg' hb' hs hv (by omega)
    intro v hv
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hv
    exact fun x hx ↦ guarded hc hf hP x (hsub hx)
  unfold NoNine at hh
  push Not at hh
  obtain ⟨S,hs,a,ha⟩ := hh
  refine validation hbig hg' hb' hi
    (singleton_subset_iff.mpr (has_nine (ha.trans (mem_powerset.mp (hf.1 hs))))) (by simp) ?_
  intro v hv
  rw [mem_singleton.mp hv]
  exact fun x hx ↦ nine_guard hc hf hs ha x (hsub hx)

end Erdos272.Check
