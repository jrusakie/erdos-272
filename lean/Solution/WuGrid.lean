import Solution.WuSlots

namespace Erdos272.Wu
open Finset Erdos272.Star

def Layer (x g : ℕ) (S : Row) (b : ℕ) : Prop :=
  b ∣ g ∧ ∀ i ≤ b, x+g/b*i ∈ S

def Principal (x g : ℕ) (S : Row) (r : ℕ) : Prop :=
  Layer x g S r ∧ ∀ b, Layer x g S b → b ∣ r

variable {x g b c r s u z : ℕ} {S T U : Row}

lemma layer_one (hx : x ∈ S) (hy : x+g ∈ S) : Layer x g S 1 := by
  refine ⟨one_dvd _,?_⟩
  intro i hi
  interval_cases i <;> simpa

lemma Layer.mono (h : Layer x g S b) (hst : S ⊆ T) : Layer x g T b :=
  ⟨h.1,fun i hi ↦ hst (h.2 i hi)⟩

lemma Layer.both (h : Layer x g S b) (h' : Layer x g T b) : Layer x g (S ∩ T) b :=
  ⟨h.1,fun i hi ↦ mem_inter.mpr ⟨h.2 i hi,h'.2 i hi⟩⟩

lemma Layer.down (h : Layer x g S b) (hg : 0 < g) (hc : c ∣ b) : Layer x g S c := by
  have hd := dvd_trans hc h.1
  obtain ⟨k,hk⟩ := Nat.div_dvd_div_left h.1 hc
  refine ⟨hd,?_⟩
  intro i hi
  have hl := Nat.mul_le_mul_left (g/c) hi
  rw [Nat.div_mul_cancel hd,hk,mul_assoc] at hl
  rw [hk,mul_assoc]
  apply h.2
  apply Nat.le_of_mul_le_mul_left _ (pitch_pos hg h.1)
  rwa [Nat.div_mul_cancel h.1]

lemma Principal.unique (hr : Principal x g S r) (hs : Principal x g S s) : r = s :=
  Nat.dvd_antisymm (hs.2 r hr.1) (hr.2 s hs.1)

lemma ap_order (hg : 0 < g) (hu : Good U) (hx : x ∈ U) (hy : x+g ∈ U) :
    ∃ r, Principal x g U r ∧ ∀ z ∈ U, path x (g/r) U z := by
  obtain ⟨d,hp⟩ := good_paths hu (Subset.rfl) hx
  rcases hp _ hy with ⟨j,hj,_⟩|⟨r,hr,hf⟩
  · omega
  have he : g = d*r := (Nat.add_left_cancel hr).symm
  have hr0 : 0 < r := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at he; omega
  have hd0 : 0 < d := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul] at he; omega
  have hdr := Nat.div_eq_of_eq_mul_left hr0 he
  have hrd : r ∣ g := ⟨d,by rw [mul_comm];exact he⟩
  refine ⟨r,⟨⟨hrd,by rwa [hdr]⟩,?_⟩,by rwa [hdr]⟩
  intro b hb
  have hb1 := Nat.pos_of_dvd_of_pos hb.1 hg
  have h1 := hb.2 1 hb1
  rw [mul_one] at h1
  have hl := pitch_pos hg hb.1
  rcases hp _ h1 with ⟨k,hk,_⟩|⟨k,hk,_⟩
  · omega
  have hdiv : g/r ∣ g/b := ⟨k,by rw [hdr]; exact (Nat.add_left_cancel hk).symm⟩
  have h := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd hb.1) hdiv
  rwa [Nat.div_div_self hb.1 hg.ne',Nat.div_div_self hrd hg.ne'] at h

lemma two_orders (hg : 0 < g) (hu : Good (S ∩ T))
    (hr : Principal x g S r) (hs : Principal x g T s) :
    ∀ z ∈ S ∩ T, path x (g / Nat.gcd r s) (S ∩ T) z := by
  have hc := (hr.1.down hg (Nat.gcd_dvd_left r s)).both
    (hs.1.down hg (Nat.gcd_dvd_right r s))
  have hx : x ∈ S ∩ T := by simpa using hc.2 0 (Nat.zero_le _)
  have hy : x+g ∈ S ∩ T := by simpa [Nat.div_mul_cancel hc.1] using hc.2 _ le_rfl
  obtain ⟨u,ho,hp⟩ := ap_order hg hu hx hy
  have he := Nat.dvd_antisymm (Nat.dvd_gcd (hr.2 u (ho.1.mono inter_subset_left))
    (hs.2 u (ho.1.mono inter_subset_right))) (ho.2 _ hc)
  rwa [← he]

lemma grid_good {l d a : ℕ} (hd : 0 < d) (hl : d*l < x) : Good (grid x d l a) := by
  let f := fun j ↦ x-d*l+d*j
  have he : grid x d l a = (range (l+a+1)).image f := by
    ext z
    constructor
    · intro hz
      simp only [grid,mem_union,mem_image,mem_range,Nat.lt_succ_iff] at hz
      rcases hz with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · have := Nat.mul_le_mul_left d hi
        exact mem_image.mpr ⟨l-i,mem_range.mpr (by omega),by unfold f;rw [Nat.mul_sub]; omega⟩
      · exact mem_image.mpr ⟨l+i,mem_range.mpr (by omega),by unfold f;rw [Nat.mul_add]; omega⟩
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have := mem_range.mp hi
      rcases le_total i l with h|h
      · have hi := Nat.mul_le_mul_left d h
        have hf : f i = x-d*(l-i) := by unfold f;rw [Nat.mul_sub];omega
        rw [hf]
        exact in_left (by omega)
      · have hi := Nat.mul_le_mul_left d h
        have hf : f i = x+d*(i-l) := by unfold f;rw [Nat.mul_sub];omega
        rw [hf]
        exact in_right (by omega)
  rw [he]
  have hi : Function.Injective f :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  refine ⟨↑(l+a+1),by exact_mod_cast (show 0 < l+a+1 by omega),x-d*l,d,?_,?_⟩
  · simp [card_image_of_injective _ hi]
  · ext z
    simp only [SetLike.mem_coe,mem_image,mem_range,Set.mem_ofPred_eq,nsmul_eq_mul,
      ENat.natCast_lt_natCast,f,mul_comm d,Nat.cast_id,exists_prop]

end Erdos272.Wu
