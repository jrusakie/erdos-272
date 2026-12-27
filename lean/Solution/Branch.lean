import Solution.Coloring

namespace Erdos272.Check
open Finset
variable {n A H X x y k d v : ℕ} {G : Finset ℕ}

inductive Tree where
  | low
  | color (L : List (List ℕ))
  | split (v : ℕ) (yes no : Tree)

def cut (A n X v : ℕ) := eraseBit (X &&& fan v n A) v

def pay (H v : ℕ) : ℕ := if H.testBit v then 1 else 0

def check (n A H : ℕ) : Tree → ℕ → ℕ → ℕ → Bool
  | .low, X, _, d => (0 < d) && (X &&& H == 0)
  | .color L, X, k, _ => paint A X k L
  | .split v yes no, X, k, d =>
      (0 < k) && check n A H yes (cut A n X v) (k-1) (d-pay H v) &&
        check n A H no (eraseBit X v) k d

lemma depleted (h : X &&& H = 0) (hi : Inside G X) : load H G = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  have he := hi _ hx
  have hb : (X &&& H).testBit x = true := by rw [Nat.testBit_and,he,hx'];rfl
  simp [h] at hb

lemma pays (hv : v ∈ G) (H : ℕ) : load H G = load H (G.erase v) + pay H v := by
  unfold load pay
  have eh := insert_erase hv
  conv => lhs; rw [← eh,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · rfl

def Bounded (n A H X k d : ℕ) := ∀ G, Clique A G → Inside G X → SizeBits G n →
    d ≤ load H G → #G ≤ k

lemma join (hk : 0 < k) (v : ℕ)
    (hy : Bounded n A H (cut A n X v) (k-1) (d-pay H v))
    (hn : Bounded n A H (eraseBit X v) k d) :
    Bounded n A H X k d := by
  intro G hg hi hb hd
  by_cases hv : v ∈ G
  · have hh : Inside (G.erase v) (cut A n X v) := by
      intro x hx
      obtain ⟨hn',hx⟩ := mem_erase.mp hx
      rw [cut,erased_bit,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨⟨hi _ hx,fan_bit _ (hb _ hx) (hg _ hv _ hx (Ne.symm hn'))⟩,hn'⟩
    rw [pays hv] at hd
    have hu := hy (G.erase v)
      (fun _ hx _ hy ↦ hg _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2) hh
      (fun _ hx ↦ hb _ (mem_erase.mp hx).2) (by omega)
    have := card_erase_add_one hv
    omega
  · exact hn G hg (fun x hx ↦ erased_bit.mpr
      ⟨hi _ hx,fun e ↦ hv (e ▸ hx)⟩) hb hd

theorem sound {t : Tree} (h : check n A H t X k d = true) :
    Bounded n A H X k d := by
  induction t generalizing X k d with
  | low =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    intro G _ hi _ hd
    rw [depleted h.2 hi] at hd
    omega
  | color L =>
    rw [check] at h
    exact fun _ hg hi _ _ ↦ paint_sound h hg hi
  | split v yes no ihy ihn =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact join h.1.1 v (ihy h.1.2) (ihn h.2)

theorem from_bound (hn : 1 ≤ n) (hc : catalogue n A H = true)
    (h : Bounded n A H (pool n) (erdos_272.answer n) ((n-1)/4+1)) :
    maxArithInterCard n = erdos_272.answer n := by
  refine le_antisymm ((max_le_iff _ _).mpr ?_) (lower_bound _ hn)
  intro F hf
  by_contra! hst
  obtain ⟨G,hg,hi,hb,hl,he⟩ := encoding hc hn hf hst
  have := h G hg hi hb hl
  omega

end Erdos272.Check
