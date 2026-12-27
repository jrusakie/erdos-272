import Explora.RaizForma

/- The weight computed by the kernel is a lower bound for that of the shape, and the thresholds
   of `heavy` hold for the shape and for all its scaled copies. -/
namespace Erdos272.Plano.Raiz
open Finset
open scoped Classical

variable {X : Finset ℚ} {c d x y : ℚ} {p n l : List ℕ} {a b g i k : ℕ} {tab : List Prize}
  {rs : List Rule} {r : Rule} {t : Tree}

/-- Integer entry of a premium written with natural numbers. -/
noncomputable def conv (e : Prize) : ℤ × ℤ × ℕ :=
  (if e.1 = true then (e.2.1:ℤ) else -(e.2.1:ℤ),(e.2.2.1:ℤ),e.2.2.2)

lemma hit_sound {z w : Site} {e : Prize} (h : hit z w e = true) :
    val z*(conv e).2.1 = val w*(conv e).1 ∨ val z*(conv e).1 = val w*(conv e).2.1 := by
  obtain ⟨s,a⟩ := z
  obtain ⟨t,b⟩ := w
  obtain ⟨o,u,v,q⟩ := e
  unfold hit at h
  rw [cnd_and,cnd_or,beq_iff,beq_iff] at h
  obtain ⟨h1,h2⟩ := h
  change a*v = b*u ∨ a*u = b*v at h2
  have h3 : (a:ℚ)*v = b*u ∨ (a:ℚ)*u = b*v := by exact_mod_cast h2
  cases s <;> cases t <;> cases o <;> simp [cnd] at h1 <;>
    simp only [val_true,val_false,conv] <;> push_cast <;> norm_num <;>
    rcases h3 with h3|h3 <;> first | (left; linarith) | (right; linarith)

lemma bonus_le (z w : Site) : bonus tab z w ≤ prem (tab.map conv) (val z) (val w) := by
  induction tab with
  | nil => exact Nat.zero_le _
  | cons e tab ih =>
    change cnd (hit z w e) (e.2.2.2+bonus tab z w) (bonus tab z w) ≤ _
    unfold prem at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,cnd_ite]
    split_ifs with h1 h2 h2
    · exact Nat.add_le_add_left ih _
    · exact absurd (hit_sound h1) h2
    · exact ih.trans (Nat.le_add_left _ _)
    · rwa [zero_add]

lemma bill_cons (q : Site × Site) (L : List (Site × Site)) :
    bill tab (q::L) = 1+bonus tab q.1 q.2+bill tab L := by
  change Nat.succ (bonus tab q.1 q.2)+bill tab L = _
  omega

lemma length_le_bill (L : List (Site × Site)) : L.length ≤ bill tab L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons q L ih =>
    rw [bill_cons,List.length_cons]
    omega

lemma long_iff {α : Type} : ∀ {k : ℕ} {L : List α}, long k L = true ↔ k ≤ L.length := by
  intro k
  induction k with
  | zero => exact fun {L} ↦ ⟨fun _ ↦ Nat.zero_le _,fun _ ↦ rfl⟩
  | succ k ih =>
    intro L
    cases L with
    | nil => exact ⟨fun h ↦ Bool.noConfusion h,fun h ↦ absurd h (by simp)⟩
    | cons a L =>
      change long k L = true ↔ _
      rw [ih,List.length_cons,Nat.add_le_add_iff_right]

/-- The unlinked pairs of the shape, with their premiums, amount to at most half the weight. -/
lemma Valid.bill_le (h : Valid p n) :
    2*bill tab (loose (mask p) (mask n) (sites p n)) ≤ weight (tab.map conv) (sh p n) := by
  let G : Site → Site → ℕ := fun z w ↦ gain (tab.map conv) (sh p n) (val z) (val w)
  have hG : ∀ z ∈ sites p n, ∀ w ∈ sites p n, joined (mask p) (mask n) z w ≠ true →
      1+bonus tab z w ≤ G z w := by
    intro z hz w hw hj
    change _ ≤ gain _ _ _ _
    rw [gain_of_not fun hl ↦ hj (h.joined_of_link hz hw hl)]
    exact Nat.add_le_add_left (bonus_le z w) 1
  -- a line of pairs with first site `z`
  have row : ∀ z ∈ sites p n, ∀ (t : List Site), (∀ w ∈ t, w ∈ sites p n) → ∀ R,
      bill tab (List.rec R (fun y _ s ↦ cnd (joined (mask p) (mask n) z y) s ((z,y)::s)) t :
        List (Site × Site)) ≤ (t.map (G z)).sum + bill tab R := by
    intro z hz t ht R
    induction t with
    | nil => simp
    | cons w t ih =>
      have ih := ih fun u hu ↦ ht u (List.mem_cons_of_mem _ hu)
      change bill tab (cnd (joined (mask p) (mask n) z w) _ _) ≤ _
      rw [List.map_cons,List.sum_cons,cnd_ite]
      split_ifs with hj
      · omega
      · rw [bill_cons]
        have := hG z hz w (ht w List.mem_cons_self) hj
        change 1+bonus tab z w+_ ≤ _
        omega
  have total : ∀ l : List Site, (∀ w ∈ l, w ∈ sites p n) →
      2*bill tab (loose (mask p) (mask n) l) ≤ (l.map fun z ↦ (l.map (G z)).sum).sum := by
    intro l hl
    induction l with
    | nil => exact Nat.zero_le _
    | cons z t ih =>
      have hz := hl z List.mem_cons_self
      have ht : ∀ w ∈ t, w ∈ sites p n := fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)
      have h1 := row z hz t ht (loose (mask p) (mask n) t)
      have h2 := ih ht
      have h3 : (t.map fun w ↦ G w z).sum = (t.map (G z)).sum :=
        congrArg List.sum (List.map_congr_left fun w _ ↦ gain_comm _ _ _ _)
      change 2*bill tab (List.rec (loose (mask p) (mask n) t) _ t) ≤ _
      simp only [List.map_cons,List.sum_cons,List.sum_map_add]
      rw [h3]
      omega
  refine (total _ fun _ hw ↦ hw).trans ?_
  have h1 : ∀ f : ℚ → ℕ, ((sites p n).map fun z ↦ f (val z)).sum ≤ ∑ x ∈ sh p n, f x := by
    intro f
    calc ((sites p n).map fun z ↦ f (val z)).sum = (((sites p n).map val).map f).sum := by
          rw [List.map_map]; rfl
      _ = ∑ x ∈ ((sites p n).map val).toFinset, f x := (List.sum_toFinset f h.vals_nodup).symm
      _ ≤ _ := sum_le_sum_of_subset (subset_insert _ _)
  have h2 : ∀ z, ((sites p n).map (G z)).sum ≤ pull (tab.map conv) (sh p n) (val z) :=
    fun z ↦ h1 fun y ↦ gain (tab.map conv) (sh p n) (val z) y
  exact (List.sum_le_sum fun z _ ↦ h2 z).trans (h1 fun x ↦ pull (tab.map conv) (sh p n) x)

/-! ### Progressions -/

lemma straight_line (h : straight g p n = true) : Line (sh p n) := by
  unfold straight at h
  rw [cnd_and,every_iff,every_iff] at h
  obtain ⟨h1,h2⟩ := h
  refine ⟨g,fun x hx ↦ ?_⟩
  have key : ∀ {l : List ℕ} {a : ℕ}, cnd (Nat.beq (Nat.mod a g) 0) (run (mask l) g (Nat.div a g))
      false = true → a = g*(a/g) ∧ ∀ i, i ≤ a/g → g*i = 0 ∨ g*i ∈ l := by
    intro l a h3
    rw [cnd_and,beq_iff,run_iff] at h3
    obtain ⟨h4,h5⟩ := h3
    refine ⟨(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)).symm,fun i hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl|h6
    · exact Or.inl (Nat.mul_zero g)
    · exact bit_mask.mp (h5 i h6 hi)
  rcases mem_sh.mp hx with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
  · exact ⟨0,by simp,reach_zero zero_mem_sh _⟩
  · obtain ⟨h3,h4⟩ := key (h1 a ha)
    generalize a/g = u at h3 h4
    refine ⟨(u:ℤ),?_,fun j hj ↦ ?_⟩
    · have : (a:ℚ) = g*u := by exact_mod_cast h3
      push_cast at this ⊢
      linarith
    · obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat,by omega⟩
      have h5 := h4 i (by omega)
      have h6 : ((i:ℤ):ℚ)*g = ((g*i : ℕ):ℚ) := by push_cast; ring
      rw [h6,mem_sh]
      rcases h5 with h5|h5
      · exact Or.inl (by exact_mod_cast h5)
      · exact Or.inr (Or.inl ⟨_,h5,rfl⟩)
  · obtain ⟨h3,h4⟩ := key (h2 a ha)
    generalize a/g = u at h3 h4
    refine ⟨-(u:ℤ),?_,fun j hj ↦ ?_⟩
    · have : (a:ℚ) = g*u := by exact_mod_cast h3
      push_cast at this ⊢
      linarith
    · obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = -i := ⟨(-j).toNat,by omega⟩
      have h5 := h4 i (by omega)
      have h6 : ((-(i:ℤ) : ℤ):ℚ)*g = -((g*i : ℕ):ℚ) := by push_cast; ring
      rw [h6,mem_sh]
      rcases h5 with h5|h5
      · exact Or.inl (by rw [h5]; norm_num)
      · exact Or.inr (Or.inr ⟨_,h5,rfl⟩)

lemma mem_drop1 : b ∈ drop1 a l ↔ b ∈ l ∧ b ≠ a := by
  induction l with
  | nil => exact ⟨fun h ↦ absurd h List.not_mem_nil,fun h ↦ h.1⟩
  | cons e l ih =>
    change b ∈ cnd (Nat.beq a e) (drop1 a l) (e::drop1 a l) ↔ _
    rw [cnd_ite]
    split_ifs with h <;> rw [beq_iff] at h
    · subst h
      rw [ih,List.mem_cons]
      tauto
    · rw [List.mem_cons,ih,List.mem_cons]
      constructor
      · rintro (rfl|⟨h1,h2⟩)
        exacts [⟨Or.inl rfl,fun h1 ↦ h h1.symm⟩,⟨Or.inr h1,h2⟩]
      · rintro ⟨rfl|h1,h2⟩
        exacts [Or.inl rfl,Or.inr ⟨h1,h2⟩]

lemma Valid.near_of_nearly (h : Valid p n) (hn : nearly p n = true) : Near (sh p n) := by
  have h1 : ∃ a ∈ p, straight (common (drop1 a p) n) (drop1 a p) n = true := by
    unfold nearly at hn
    have key : ∀ l : List ℕ, (List.rec false (fun a _ r ↦
        cnd (straight (common (drop1 a p) n) (drop1 a p) n) true r) l : Bool) = true →
        ∃ a ∈ l, straight (common (drop1 a p) n) (drop1 a p) n = true := by
      intro l
      induction l with
      | nil => exact fun h ↦ Bool.noConfusion h
      | cons a l ih =>
        intro h2
        rcases cnd_or.mp h2 with h3|h3
        · exact ⟨a,List.mem_cons_self,h3⟩
        · obtain ⟨b,hb,h4⟩ := ih h3
          exact ⟨b,List.mem_cons_of_mem _ hb,h4⟩
    exact key p hn
  obtain ⟨a,ha,h2⟩ := h1
  have ha0 : (0:ℚ) < a := by exact_mod_cast h.pos a ha
  refine ⟨a,mem_sh.mpr (Or.inr (Or.inl ⟨a,ha,rfl⟩)),ha0.ne',?_⟩
  have h3 : (sh p n).erase (a:ℚ) = sh (drop1 a p) n := by
    ext x
    rw [mem_erase,mem_sh,mem_sh]
    constructor
    · rintro ⟨h4,h5|⟨b,h5,rfl⟩|⟨b,h5,rfl⟩⟩
      · exact Or.inl h5
      · exact Or.inr (Or.inl ⟨b,mem_drop1.mpr ⟨h5,fun he ↦ h4 (by rw [he])⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨b,h5,rfl⟩)
    · rintro (rfl|⟨b,h5,rfl⟩|⟨b,h5,rfl⟩)
      · exact ⟨ha0.ne,Or.inl rfl⟩
      · obtain ⟨h6,h7⟩ := mem_drop1.mp h5
        exact ⟨by exact_mod_cast h7,Or.inr (Or.inl ⟨b,h6,rfl⟩)⟩
      · have : (0:ℚ) < b := by exact_mod_cast h.neg b h5
        exact ⟨by linarith,Or.inr (Or.inr ⟨b,h5,rfl⟩)⟩
  rw [h3]
  exact straight_line h2

/-! ### Thresholds -/

/-- Integer table of a rule. -/
noncomputable def Rule.T (r : Rule) : Primas := r.tab.map conv

/-- The thresholds of the rule `r` for a rational set through the root. -/
def Pays (r : Rule) (X : Finset ℚ) : Prop := ¬ Line X →
  (#X+1 = r.k → 2*(r.t+2) ≤ 2*r.k+weight r.T X) ∧
  (r.k ≤ #X → 2*r.c ≤ weight r.T X ∧ (¬ Near X → 2*r.t ≤ weight r.T X))

lemma pays_stretch (hc : c ≠ 0) : Pays r (stretch c X) ↔ Pays r X := by
  unfold Pays
  rw [line_stretch hc,card_stretch hc,weight_stretch hc,near_stretch hc]

lemma Valid.pays_of_heavy (h : Valid p n) (hr : r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k) (hm : r ∈ rs)
    (hh : heavy rs p n (loose (mask p) (mask n) (sites p n)) = true) : Pays r (sh p n) := by
  intro hl
  have h0 := h.bill_le (tab:=r.tab)
  change 2*bill r.tab _ ≤ weight r.T _ at h0
  unfold heavy at hh
  rcases cnd_or.mp hh with h1|h1
  · have h2 := (long_iff.mp h1).trans (length_le_bill (tab:=r.tab) _)
    exact ⟨fun _ ↦ by omega,fun _ ↦ ⟨by omega,fun _ ↦ by omega⟩⟩
  have h2 := every_iff.mp h1 r hm
  have hs : Nat.succ (Nat.add (len p) (len n)) = #(sh p n) := by
    rw [h.card,len_eq,len_eq]
    rfl
  have hl' : straight 1 p n ≠ true := fun h3 ↦ hl (straight_line h3)
  rw [hs] at h2
  unfold pays at h2
  rw [cnd_or,ble_iff,cnd_ite] at h2
  rcases h2 with h2|h2
  · change #(sh p n)+2 ≤ r.k at h2
    exact ⟨fun h3 ↦ by omega,fun h3 ↦ by omega⟩
  split_ifs at h2 with h3
  · rw [ble_iff] at h3
    refine ⟨fun h4 ↦ by omega,fun _ ↦ ?_⟩
    rw [cnd_ite] at h2
    split_ifs at h2 with h4
    · rw [ble_iff] at h4
      refine ⟨by omega,fun hn ↦ ?_⟩
      rcases cnd_or.mp h2 with h5|h5
      · rw [ble_iff] at h5
        omega
      rcases cnd_or.mp h5 with h5|h5
      · exact absurd (h.near_of_nearly h5) hn
      · refine absurd ?_ hn
        rw [← near_stretch (c:=-1) (by norm_num),sh_swap]
        exact h.swap.near_of_nearly h5
    · exact absurd h2 hl'
  · rw [ble_iff] at h3
    refine ⟨fun _ ↦ ?_,fun h4 ↦ absurd h4 h3⟩
    rcases cnd_or.mp h2 with h4|h4
    · rw [ble_iff] at h4
      change r.t+2 ≤ r.k+bill r.tab _ at h4
      omega
    · exact absurd h4 hl'

/-! ### Catalogue -/

/-- The key is in the tree. -/
def Tree.Has (x : ℕ) : Tree → Prop
  | .leaf => False
  | .node l k r => l.Has x ∨ x = k ∨ r.Has x

lemma has_of_find {x : ℕ} (h : find x t = true) : t.Has x := by
  induction t with
  | leaf => exact Bool.noConfusion h
  | node l k r ih1 ih2 =>
    change cnd (Nat.beq x k) true (cnd (Nat.ble x k) (find x l) (find x r)) = true at h
    rcases cnd_or.mp h with h1|h1
    · exact Or.inr (Or.inl (beq_iff.mp h1))
    · rw [cnd_ite] at h1
      split_ifs at h1
      · exact Or.inl (ih1 h1)
      · exact Or.inr (Or.inr (ih2 h1))

lemma all_node {f : ℕ → Bool} {l r : Tree} (h1 : allTree f l = true) (h2 : f k = true)
    (h3 : allTree f r = true) : allTree f (.node l k r) = true :=
  cnd_and.mpr ⟨h2,cnd_and.mpr ⟨h1,h3⟩⟩

lemma of_all {f : ℕ → Bool} {x : ℕ} (h : allTree f t = true) (hx : t.Has x) : f x = true := by
  induction t with
  | leaf => exact hx.elim
  | node l k r ih1 ih2 =>
    change cnd (f k) (cnd (allTree f l) (allTree f r) false) false = true at h
    rw [cnd_and,cnd_and] at h
    rcases hx with h1|rfl|h1
    exacts [ih1 h.2.1 h1,h.1,ih2 h.2.2 h1]

lemma desc_sound (h : desc l = true) : (∀ a ∈ l, 0 < a) ∧ l.Nodup := by
  have key : (∀ a ∈ l, 0 < a) ∧ l.Pairwise fun a b ↦ b < a := by
    induction l with
    | nil => exact ⟨fun a ha ↦ absurd ha List.not_mem_nil,List.Pairwise.nil⟩
    | cons a l ih =>
      change cnd (Nat.ble 1 a) (cnd (List.rec true (fun b _ _ ↦ Nat.blt b a) l) (desc l) false)
        false = true at h
      rw [cnd_and,cnd_and,ble_iff] at h
      obtain ⟨h1,h2,h3⟩ := h
      obtain ⟨h4,h5⟩ := ih h3
      refine ⟨List.forall_mem_cons.mpr ⟨h1,h4⟩,List.pairwise_cons.mpr ⟨?_,h5⟩⟩
      cases l with
      | nil => exact fun b hb ↦ absurd hb List.not_mem_nil
      | cons b l =>
        have h6 : b < a := ble_iff.mp h2
        intro e he
        rcases List.mem_cons.mp he with rfl|h7
        · exact h6
        · exact ((List.pairwise_cons.mp h5).1 e h7).trans h6
  exact ⟨key.1,key.2.imp fun h1 ↦ (ne_of_lt h1).symm⟩

/-- A closed shape: it pays, and all its moves end in shapes that pay or lie in the catalogue. -/
structure Fine (rs : List Rule) (t : Tree) (p n : List ℕ) : Prop where
  valid : Valid p n
  pays : ∀ r ∈ rs, Pays r (sh p n)
  here : moves rs t p n (mask p) (mask n) = true
  there : moves rs t n p (mask n) (mask p) = true

lemma Fine.swap (h : Fine rs t p n) : Fine rs t n p := by
  refine ⟨h.valid.swap,fun r hm ↦ ?_,h.there,h.here⟩
  rw [← sh_swap,pays_stretch (by norm_num)]
  exact h.pays r hm

lemma entry_fine (hr : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k) {x : ℕ}
    (h : entry rs t x = true) :
    ∃ p n, Fine rs t p n ∧ mask p = x/base ∧ mask n = x%base := by
  unfold entry entry1 at h
  rw [cnd_and,cnd_and,cnd_and,cnd_and,cnd_and,cnd_and,beq_iff,beq_iff] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  have h1' : mask (bits 9 (Nat.div x base)) = x/base := h1
  have h2' : mask (bits 9 (Nat.mod x base)) = x%base := h2
  have hv : Valid (bits 9 (Nat.div x base)) (bits 9 (Nat.mod x base)) :=
    ⟨(desc_sound h3).1,(desc_sound h4).1,(desc_sound h3).2,(desc_sound h4).2⟩
  refine ⟨_,_,⟨hv,fun r hm ↦ hv.pays_of_heavy (hr r hm) hm ?_,?_,?_⟩,h1',h2'⟩
  · rw [h1,h2]; exact h5
  · rw [h1,h2]; exact h6
  · rw [h1,h2]; exact h7

lemma mem_of_mask {p q : List ℕ} (hp : ∀ a ∈ p, 0 < a) (hq : ∀ a ∈ q, 0 < a)
    (h : mask p = mask q) (a : ℕ) : a ∈ p ↔ a ∈ q := by
  have h1 := bit_mask (l:=p) (i:=a)
  rw [h,bit_mask] at h1
  constructor
  · intro h2
    have := hp a h2
    rcases h1.mpr (Or.inr h2) with h3|h3
    · omega
    · exact h3
  · intro h2
    have := hq a h2
    rcases h1.mp (Or.inr h2) with h3|h3
    · omega
    · exact h3

lemma known_fine (hr : ∀ r ∈ rs, r.c ≤ 12 ∧ r.t ≤ 12 ∧ 2 ≤ r.k)
    (ht : allTree (entry rs t) t = true) (h : Valid p n)
    (hk : known t (mask p) (mask n) = true) :
    ∃ q m, Fine rs t q m ∧ (sh p n = sh q m ∨ sh p n = sh m q) := by
  have key : ∀ {a b : ℕ}, b < base → find (key a b) t = true →
      ∃ q m, Fine rs t q m ∧ mask q = a ∧ mask m = b := by
    intro a b hb hf
    obtain ⟨q,m,h1,h2,h3⟩ := entry_fine hr (of_all ht (has_of_find hf))
    have h4 : Raiz.key a b = a*base+b := rfl
    have h0 : 0 < base := by decide
    rw [h4,Nat.mul_comm,Nat.mul_add_div h0,Nat.div_eq_of_lt hb,add_zero] at h2
    rw [h4,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hb] at h3
    exact ⟨q,m,h1,h2,h3⟩
  unfold known at hk
  rw [cnd_ite] at hk
  split_ifs at hk
  · obtain ⟨h1,h2⟩ := cnd_and.mp hk
    obtain ⟨q,m,h3,h4,h5⟩ := key (ble_iff.mp h1) h2
    exact ⟨q,m,h3,Or.inl (sh_congr (mem_of_mask h.pos h3.valid.pos h4.symm)
      (mem_of_mask h.neg h3.valid.neg h5.symm))⟩
  · obtain ⟨h1,h2⟩ := cnd_and.mp hk
    obtain ⟨q,m,h3,h4,h5⟩ := key (ble_iff.mp h1) h2
    exact ⟨q,m,h3,Or.inr (sh_congr (mem_of_mask h.pos h3.valid.neg h5.symm)
      (mem_of_mask h.neg h3.valid.pos h4.symm))⟩

end Erdos272.Plano.Raiz
