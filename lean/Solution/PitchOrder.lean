import Solution.GridAll
import Solution.MeetRun

namespace Erdos272.Lanes
open Finset Intervals

/-- A nonempty interval in a single residue class. -/
def Band (d : ℕ) (S : Row) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ S, x%d=y%d) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → z%d=x%d → z ∈ S

def SameStep (F : Family) (d : ℕ) : Prop :=
  ∀ ⦃S⦄, S ∈ F → ∀ ⦃T⦄, T ∈ F → S ≠ T → Band d (S ∩ T)

def code (n d x : ℕ) := x%d * (n+2) + x/d
def pack (n d : ℕ) (S : Row) := S.image (code n d)

variable {n h x y z d : ℕ} {S T : Row} {F : Family}

lemma separate (hx : x ≤ n) (hl : x%d < y%d) : code n d x+1 < code n d y := by
  have he := Nat.mul_le_mul_right (n+2) hl
  change (x%d+1)*(n+2) ≤ y%d*(n+2) at he
  rw [Nat.add_mul,one_mul] at he
  unfold code
  have hb : x/d ≤ n := (Nat.div_le_self x d).trans hx
  rw [add_assoc]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (show x/d+1 < n+2 by omega) _) (he.trans (Nat.le_add_right _ _))

lemma eqres (hx : x ≤ n) (hy : y ≤ n)
    (h : code n d x ≤ code n d y) (hh : code n d y ≤ code n d x+1) :
    x%d=y%d := by
  apply le_antisymm (le_of_not_gt (fun hl ↦ ?_)) (le_of_not_gt (fun hl ↦ ?_))
  · have := separate hy hl
    omega
  · have := separate hx hl
    omega

lemma ordered (_hd : 0 < d) (he : x%d=y%d) :
    code n d x ≤ code n d y ↔ x ≤ y := by
  rw [code,code,he,Nat.add_le_add_iff_left]
  refine ⟨fun h ↦ ?_,fun h ↦ Nat.div_le_div_right h⟩
  have := Nat.mul_le_mul_left d h
  have := Nat.mod_add_div x d
  have := Nat.mod_add_div y d
  omega

lemma decode (hd : 0 < d) (he : x%d=y%d) (hz : code n d x = code n d y) : x=y :=
  le_antisymm ((ordered hd he).mp hz.le) ((ordered hd he.symm).mp hz.ge)

lemma code_inj (hd : 0 < d) : Set.InjOn (code n d) (↑(Icc 1 n) : Set ℕ) :=
  fun _ hx _ hy he ↦ decode hd (eqres (mem_Icc.mp hx).2 (mem_Icc.mp hy).2 he.le
    (he ▸ Nat.le_succ _)) he

lemma code_add (n x : ℕ) (hd : 0 < d) : code n d (x+d) = code n d x + 1 := by
  simp only [code,Nat.add_mod_right,Nat.add_div_right _ hd,add_assoc]

lemma code_mul (n x i : ℕ) (hd : 0 < d) :
    code n d (x+d*i) = code n d x+i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,← add_assoc,code_add _ _ hd,ih,add_assoc]

lemma lift_code (hd : 0 < d) (hs : S ⊆ Icc 1 n)
    (he : code n d x ∈ pack n d S) (hx : x ∈ Icc 1 n) : x ∈ S := by
  obtain ⟨y,hy,hy'⟩ := mem_image.mp he
  exact code_inj hd (hs hy) hx hy' ▸ hy

lemma pack_inj (hd : 0 < d) (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n)
    (he : pack n d S = pack n d T) : S=T := by
  refine Subset.antisymm (fun x hx ↦ lift_code hd ht ?_ (hs hx))
    (fun x hx ↦ lift_code hd hs ?_ (ht hx))
  · rw [← he]; exact mem_image_of_mem _ hx
  · rw [he]; exact mem_image_of_mem _ hx

lemma packed_inter (hd : 0 < d) (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n) :
    pack n d S ∩ pack n d T = pack n d (S ∩ T) := by
  ext i
  constructor
  · intro hi
    obtain ⟨h1,h2⟩ := mem_inter.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hx,lift_code hd ht h2 (hs hx)⟩)
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,mem_image_of_mem _ (mem_inter.mp hx).2⟩

end Erdos272.Lanes
