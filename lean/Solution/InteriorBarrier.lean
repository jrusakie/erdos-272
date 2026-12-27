import Solution.InteriorInside

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma reverse_gap (l : Line S d) (hd : 0 < d) (hy : y ∈ S) (hl : first S < y) :
    d ≤ y ∧ Next S (y-d) d := by
  obtain ⟨i,hi,he⟩ := (at_first l _).mp hy
  cases i with
  | zero => simp at he;omega
  | succ i =>
    rw [Nat.mul_succ] at he
    have hu : y-d ∈ S := (at_first l _).mpr ⟨i,by omega,by omega⟩
    have hb := (site_bounds hy).2
    exact ⟨by omega,advance l hd hu (by omega)⟩

lemma System.barrier (h : System n F w) (hs : S ∈ F) (ht : T ∈ F) (hu : U ∈ F)
    (ls : Line S d) (lt : Line T e) (lu : Line U e)
    (hd : 0 < d) (hde : d < e)
    (hx : x ∈ S) (hz : z ∈ S) (hy : y ∈ S)
    (hx' : x ∈ T) (hz' : z ∈ T) (hl : x+e < z)
    (hz'' : z ∈ U) (hy'' : y ∈ U) (hr : z+e < y) : False := by
  have hh := site_bounds hx
  have hh' := site_bounds hy
  obtain ⟨A,ha,hne,he⟩ := h.partner hd hs (advance ls hd hx (by omega))
  obtain ⟨hb,hk⟩ := reverse_gap ls hd hy (by omega)
  obtain ⟨B,hb',hne',he'⟩ := h.partner hd hs hk
  have la := with_pitch h ha hd he
  have lb := with_pitch h hb' hd he'
  have hyb : y ∈ B := by simpa [Nat.sub_add_cancel hb] using he'.2.1
  have hza : last A < z := by
    by_contra! hza
    have := (site_bounds he.1).1
    have hza' := all_between ls hd la hx he.1 hz (by omega) hza
    exact hne (h.unique_finer ha ht hs la lt ls hd hde hd hde hx' hz' hl he.1 hza' hx hz)
  have hzb : z < first B := by
    by_contra! hzb
    have := (site_bounds hyb).2
    have hzb' := all_between ls hd lb hy hyb hz hzb (by omega)
    exact hne' (h.unique_finer hb' hu hs lb lu ls hd hde hd hde hz'' hy'' hr hzb' hyb hz hy)
  obtain ⟨u,hm⟩ := h.meets A ha B hb'
  have := (site_bounds (mem_inter.mp hm).1).2
  have := (site_bounds (mem_inter.mp hm).2).1
  omega

def Peak (F : Family) (e : ℕ) : Prop :=
  0 < e ∧ ∀ T ∈ F, ∀ d, 0 < d → Line T d → d ≤ e

lemma index_mem (l : Line T e) (hi : i < #T) : first T+e*i ∈ T :=
  (at_first l _).mpr ⟨_,hi,rfl⟩

lemma System.shorter (h : System n F w) (hp : Peak F e) (ht : T ∈ F) (lt : Line T e)
    (hmax : ∀ U ∈ F, Line U e → #U ≤ #T) :
    ∃ S ∈ F, ∃ d, 0 < d ∧ d < e ∧ Line S d ∧ T ⊆ S := by
  have he := hp.1
  have hm := lt.1
  have hn := card_pos.mp (show 0 < #T by omega)
  have hb := Nat.mul_le_mul_left e (show 2 ≤ #T-1 by omega)
  have hl := at_last lt
  have ht1 := first_mem hn
  have ht2 := last_mem hn
  obtain ⟨S,hs,hne,ha⟩ := h.other ht (line_fill lt he ht1 ht2 (by omega))
  have hs1 : first T ∈ S := ha.1
  have hs2 : last T ∈ S := ha.2.1
  obtain ⟨d,hd,ls⟩ := h.line hs
  have hv : d < e := by
    refine lt_of_le_of_ne (hp.2 S hs d hd ls) ?_
    rintro rfl
    apply hne
    symm
    refine eq_of_subset_of_card_le ?_ (hmax S hs ls)
    intro z hz
    exact all_between lt hd ls ht1 hs1 hz ((site_bounds hs1).1.trans (site_bounds hz).1)
      ((site_bounds hz).2.trans (site_bounds hs2).2)
  refine ⟨S,hs,d,hd,hv,ls,?_⟩
  intro z hz
  obtain ⟨hl,hu⟩ := site_bounds hz
  rcases hl.eq_or_lt with he'|hl'
  · exact he' ▸ hs1
  rcases hu.eq_or_lt with he'|hu'
  · exact he'.symm ▸ hs2
  exact h.finer hs ht ls lt hd hv hs1 ht1 hs2 ht2 hz hl' hu'

lemma System.four (h : System n F w) (hp : Peak F e) (hu : U ∈ F) (lu : Line U e) :
    #U ≤ 4 := by
  let G := F.filter fun T ↦ Line T e
  have hg : U ∈ G := mem_filter.mpr ⟨hu,lu⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image G card ⟨U,hg⟩
  refine (hm U hg).trans ?_
  obtain ⟨ht,lt⟩ := mem_filter.mp ht
  obtain ⟨S,hs,d,hd,hde,ls,hsub⟩ := h.shorter hp ht lt
    (fun V hv lv ↦ hm V (mem_filter.mpr ⟨hv,lv⟩))
  by_contra! hl
  have hx := index_mem lt (show 0 < #T by omega)
  have hz := index_mem lt (show 2 < #T by omega)
  have hy := index_mem lt (show 4 < #T by omega)
  exact h.barrier hs ht ht ls lt lt hd hde (hsub hx) (hsub hz) (hsub hy)
    hx hz (by omega) hz hy (by omega)

end Interior
end Erdos272.Diagram
