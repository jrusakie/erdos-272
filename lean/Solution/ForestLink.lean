import Solution.GuardNine

namespace Erdos272.Check
variable {n A k d v X : ℕ} {u t : Tree} {f g : Forest} {L : List ℕ}

lemma link_split (hk : 0<k)
    (hy : check n A 0 u (cut A n X v) (k-1) 0 = true)
    (hn : check n A 0 t (eraseBit X v) k 0 = true) :
    check n A 0 (.split v u t) X k 0 = true := by
  simp only [check,decide_eq_true hk,zero_tsub,hy,hn,Bool.and_self]

lemma link_leaf (h : check n A 0 u X k 0 = true) :
    validate n A k (.leaf u) L X d = true := h

lemma link_fork (hy : validate n A k f L (X &&& guards n A v) (d-1) = true)
    (hn : validate n A k g L X d = true) :
    validate n A k (.fork f g) (v::L) X d = true := by
  rw [validate,hy,hn];rfl

end Erdos272.Check
