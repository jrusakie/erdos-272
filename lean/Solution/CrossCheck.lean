import Solution.CrossLimit

namespace Erdos272.Cross
open Finset
open scoped Classical
variable {F : Family} {h n x y N D d m a b k : ℕ} {S : Row}

def marks (D m : ℕ) (ds : List ℕ) (lo : ℕ) : List ℕ → Bool
  | [] => decide (209 < lo)
  | hi::tail =>
    decide (totalCap hi D ds ≤ limit lo D m) && marks D m ds (hi+1) tail

lemma marks_sound {ds ls : List ℕ} (hm : marks D m ds a ls = true) (hl : a ≤ N) (hu : N ≤ 209) :
    totalCap N D ds ≤ limit N D m := by
  induction ls generalizing a with
  | nil => simp only [marks,decide_eq_true_eq] at hm;omega
  | cons u ls ih =>
    rw [marks,Bool.and_eq_true,decide_eq_true_eq] at hm
    rcases le_or_gt N u with hh|hh
    · exact (total_mono D ds hh).trans (hm.1.trans (limit_mono D m hl))
    exact ih hm.2 hh

/-- Descend through the possible divisors of D, including D itself.
    Each new divisor is checked with the list of all larger divisors. -/
def check (D : ℕ) : ℕ → List ℕ → List (List ℕ) → Bool
  | 0, _, L => L.isEmpty
  | k+1, ds, L =>
    let t := k+2
    if D % t = 0 then
      marks D t (t::ds) (max D 10) (L.headD []) && check D k (t::ds) (L.drop 1)
    else check D k ds L

lemma check_sound {ds : List ℕ} {L : List (List ℕ)}
    (hc : check D k ds L = true) (hl : max D 10 ≤ N) (hu : N ≤ 209)
    (hp : ∀ i ∈ ds, 0 < i)
    (hs : ∀ i, k+1 < i → i ≤ D → i ∣ D → i ∈ ds)
    (hm : 2 ≤ m) (hk : m ≤ k+1) (hd : m ∣ D) :
    ∃ vs : List ℕ, (∀ i ∈ vs, 0 < i) ∧ (∀ i, m ≤ i → i ≤ D → i ∣ D → i ∈ vs) ∧
        totalCap N D vs ≤ limit N D m := by
  induction k generalizing ds L with
  | zero => omega
  | succ k ih =>
    rw [check] at hc
    split at hc
    · rw [Bool.and_eq_true] at hc
      have hp' : ∀ i ∈ (k+2) :: ds, 0 < i := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · omega
        exact hp _ hi
      have hs' : ∀ i, k+1 < i → i ≤ D → i ∣ D → i ∈ (k+2) :: ds := by
        intro i hi hu hd
        rw [List.mem_cons]
        exact or_iff_not_imp_left.mpr fun hn ↦ hs i (by omega) hu hd
      by_cases he : m=k+2
      · subst m
        exact ⟨_,hp',hs',marks_sound hc.1 hl hu⟩
      exact ih hc.2 hp' hs' (by omega)
    · rename_i hn
      have hx : ¬ k+2 ∣ D := fun he ↦ hn (Nat.mod_eq_zero_of_dvd he)
      have hs' : ∀ i, k+1 < i → i ≤ D → i ∣ D → i ∈ ds := by
        intro i hi hu he
        have hne : i ≠ k+2 := fun hh ↦ hx (hh ▸ he)
        exact hs i (by omega) hu he
      have hne : m ≠ k+2 := fun hh ↦ hx (hh ▸ hd)
      exact ih hc hp hs' (by omega)

def Bound (a b : ℕ) : Prop :=
  ∀ ⦃D N m : ℕ⦄, a ≤ D → D < b → max D 10 ≤ N → N ≤ 209 → 2 ≤ m → m ≤ D → m ∣ D →
    ∃ vs : List ℕ, (∀ i ∈ vs, 0 < i) ∧ (∀ i, m ≤ i → i ≤ D → i ∣ D → i ∈ vs) ∧
      totalCap N D vs ≤ limit N D m

def block (a : ℕ) : List (List (List ℕ)) → Bool
  | [] => true
  | L::Ls => check a (a-1) [] L && block (a+1) Ls

theorem block_sound {Ls : List (List (List ℕ))} (hc : block a Ls = true)
    (hb : a+Ls.length=b) : Bound a b := by
  induction Ls generalizing a with
  | nil =>
    simp only [List.length_nil] at hb
    intro D N m h1 h2
    omega
  | cons L Ls ih =>
    rw [block,Bool.and_eq_true] at hc
    rw [List.length_cons] at hb
    intro D N m h1 h2 hl hu hm hd hf
    rcases eq_or_lt_of_le h1 with rfl|h
    · exact check_sound hc.1 hl hu (by simp) (by intros;omega) hm (by omega) hf
    exact ih hc.2 (by omega) h h2 hl hu hm hd hf

lemma Bound.join {a b c : ℕ} (ha : Bound a b) (hb : Bound b c) : Bound a c := by
  intro D N m h1 h2
  rcases lt_or_ge D b with h|h
  · exact ha h1 h
  exact hb h h2

lemma Dual.small_bad (c : Dual n h x y F) (ho : displaced F h x (y-x))
    (hl : 11 ≤ n) (hu : n ≤ 210) (hc : Bound 2 210) : False := by
  let m := (steps F h (y-x)).min' c.occurs
  have hm := Finset.min'_mem _ c.occurs
  have hm' := ho.nonunit hm
  have hd := (mem_Icc.mp (mem_filter.mp hm).1).2
  have he := c.ends
  have he' := c.order
  obtain ⟨vs,hp,hs,hb⟩ := hc (N:=n-1) (by omega) (by omega) (by omega) (by omega)
    hm' hd (c.factor hm)
  exact (c.fail ho hm vs hp (hs _ hd le_rfl (dvd_refl _)) (fun d ht ↦
    hs d (Finset.min'_le _ d ht) (mem_Icc.mp (mem_filter.mp ht).1).2 (c.factor ht))).not_ge hb

end Erdos272.Cross
