import Solution.Branch

namespace Erdos272.Check
open Finset
variable {n A k d X v : ℕ} {G V : Finset ℕ} {L : List ℕ}

inductive Forest where
  | leaf (t : Tree)
  | fewer
  | fork (yes no : Forest)

def guards (n A v : ℕ) := fan v n (A ||| 1)

def validate (n A k : ℕ) : Forest → List ℕ → ℕ → ℕ → Bool
  | .leaf t, _, X, _ => check n A 0 t X k 0
  | .fewer, L, _, d => L.length < d
  | .fork _ _, [], _, _ => false
  | .fork yes no, v::vs, X, d =>
      validate n A k yes vs (X &&& guards n A v) (d-1) && validate n A k no vs X d

lemma validation {f : Forest} (h : validate n A k f L X d = true)
    (hg : Clique A G) (hb : SizeBits G n) (hi : Inside G X)
    (hv : V ⊆ L.toFinset) (hd : d ≤ #V)
    (ha : ∀ v ∈ V, Inside G (guards n A v)) :
    #G ≤ k := by
  induction f generalizing L X d V with
  | leaf t =>
    rw [validate] at h
    exact sound h G hg hi hb (Nat.zero_le _)
  | fewer =>
    rw [validate,decide_eq_true_eq] at h
    exact (h.not_ge (hd.trans ((card_le_card hv).trans (List.toFinset_card_le L)))).elim
  | fork yes no ihy ihn =>
    cases L with
    | nil => simp [validate] at h
    | cons v L =>
      rw [validate,Bool.and_eq_true] at h
      rw [List.toFinset_cons] at hv
      by_cases hm : v ∈ V
      · have hv' : V.erase v ⊆ L.toFinset := by
          intro w hw
          obtain ⟨hne,hw⟩ := mem_erase.mp hw
          exact (mem_insert.mp (hv hw)).resolve_left hne
        have h1 := card_erase_add_one hm
        refine ihy h.1 ?_ hv' (by omega) (fun w hw ↦ ha w (mem_erase.mp hw).2)
        intro x hx
        rw [Nat.testBit_and,Bool.and_eq_true]
        exact ⟨hi _ hx,ha v hm x hx⟩
      · refine ihn h.2 hi ?_ hd ha
        intro w hw
        exact (mem_insert.mp (hv hw)).resolve_left (fun e ↦ hm (e ▸ hw))

end Erdos272.Check
