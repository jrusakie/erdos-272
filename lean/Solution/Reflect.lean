import Solution.Runs

namespace Erdos272
open Finset

def mirror (n x : ℕ) := n+1-x
def flipRow (n : ℕ) (S : Row) := S.image (mirror n)
def flipFamily (n : ℕ) (F : Family) := F.image (flipRow n)

namespace Reflection
variable {n h i : ℕ} {S T : Row} {F : Family}

lemma mirror_mem (hx : i ∈ Icc 1 n) : mirror n i ∈ Icc 1 n := by
  rw [mem_Icc] at hx ⊢
  unfold mirror
  omega

lemma inj (n : ℕ) : Set.InjOn (mirror n) (↑(Icc 1 n) : Set ℕ) := by
  intro i hi j hj he
  have ha := mem_Icc.mp hi
  have hb := mem_Icc.mp hj
  unfold mirror at he
  omega

lemma sub (hs : S ⊆ Icc 1 n) : flipRow n S ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mirror_mem (hs hi)

lemma mem (hs : S ⊆ Icc 1 n) (hi : i ∈ Icc 1 n) :
    mirror n i ∈ flipRow n S ↔ i ∈ S := by
  constructor
  · intro hm
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    exact (inj n (hs hj) hi he) ▸ hj
  · exact fun h ↦ mem_image_of_mem _ h

lemma invol (hs : S ⊆ Icc 1 n) : flipRow n (flipRow n S) = S := by
  unfold flipRow
  rw [image_image]
  calc
    _ = S.image id := by
      refine image_congr ?_
      intro x hx
      have hh := mem_Icc.mp (hs hx)
      simp only [Function.comp_apply,mirror,id_eq]
      omega
    _ = S := image_id

lemma inter (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n) :
    flipRow n S ∩ flipRow n T = flipRow n (S ∩ T) := by
  ext i
  constructor
  · intro hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hj,(mem ht (hs hj)).mp hb⟩)
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hj).1,
      mem_image_of_mem _ (mem_inter.mp hj).2⟩

lemma card (hf : F ⊆ (Icc 1 n).powerset) : #(flipFamily n F) = #F := by
  apply card_image_iff.mpr
  intro A ha B hb he
  have eq := congrArg (flipRow n) he
  simpa only [invol (mem_powerset.mp (hf ha)),invol (mem_powerset.mp (hf hb))] using eq

lemma ordinary (hs : S ⊆ Icc 1 n) (ho : Ordinary S) : Ordinary (flipRow n S) := by
  obtain ⟨a,b,hab,rfl⟩ := ho
  have ha := mem_Icc.mp (hs (mem_Icc.mpr ⟨le_rfl,hab⟩))
  have hb := mem_Icc.mp (hs (mem_Icc.mpr ⟨hab,le_rfl⟩))
  refine ⟨mirror n b,mirror n a,by unfold mirror; omega,?_⟩
  ext x
  simp only [flipRow,mem_image,mem_Icc,mirror]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro hx
    exact ⟨n+1-x,by omega,by omega⟩

lemma good (hs : S ⊆ Icc 1 n) (hg : Good S) : Good (flipRow n S) := by
  obtain ⟨m,hm,ha⟩ := hg
  have he : (#S : ℕ∞) = m := by simpa using ha.card
  subst m
  have hpos : 0 < #S := by exact_mod_cast hm
  obtain ⟨a,d,he⟩ := ha.eq
  have hx : ∀ i, i ∈ S ↔ ∃ k : ℕ, k < #S ∧ a+k*d=i := by
    intro i
    change i ∈ SetLike.coe S ↔ _
    rw [he]
    simp
  let z := #S-1
  have ht : a+z*d ∈ S := (hx _).mpr ⟨z,by unfold z; omega,rfl⟩
  have hb := mem_Icc.mp (hs ht)
  have hc : #(flipRow n S) = #S := card_image_iff.mpr
    (fun _ hi _ hj ↦ inj n (hs hi) (hs hj))
  refine ⟨_,hm,mirror n (a+z*d),d,by simpa using hc,?_⟩
  ext x
  simp only [SetLike.mem_coe,flipRow,mem_image,Set.mem_ofPred_eq,nsmul_eq_mul,
    ENat.natCast_lt_natCast]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨k,hk,rfl⟩ := (hx _).mp hi
    have hz : k ≤ z := by unfold z; omega
    refine ⟨z-k,by unfold z; omega,?_⟩
    change mirror n (a+z*d) + (z-k)*d = _
    rw [Nat.sub_mul z k d]
    have := Nat.mul_le_mul_right d hz
    unfold mirror
    omega
  · rintro ⟨k,hk,rfl⟩
    have hz : k ≤ z := by unfold z; omega
    refine ⟨a+(z-k)*d,(hx _).mpr ⟨z-k,by unfold z; omega,rfl⟩,?_⟩
    change mirror n (a+(z-k)*d) = mirror n (a+z*d) + k*d
    rw [Nat.sub_mul z k d]
    have := Nat.mul_le_mul_right d hz
    unfold mirror
    omega

lemma legal (hf : IsArithInterSet n F) : IsArithInterSet n (flipFamily n F) := by
  constructor
  · intro A ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    exact mem_powerset.mpr (sub (mem_powerset.mp (hf.1 hs)))
  · intro A ha B hb he
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hb
    have hs' := mem_powerset.mp (hf.1 hs)
    have ht' := mem_powerset.mp (hf.1 ht)
    rw [inter hs' ht']
    exact good (Subset.trans inter_subset_left hs') (hf.2 hs ht (fun h ↦ he (h ▸ rfl)))

end Reflection
end Erdos272
