import Solution.SafeExact

namespace Erdos272.Balance
open Finset Erdos272.Star
variable {a b d i j l u v k A B : ℕ}

def detail (a b i j u : ℕ) :=
  let n := (i+1)*(j-u) - if u=0 then 1 else 0
  let m := n - (if u=0 ∧ 0 < i then 1 else 0) - (if u≤1 ∧ 2≤j then 1 else 0)
  let r := cop j j/2 + cop u u + (if u=0 then 0 else 1) - cop u j
  let p := cop i i/2 + r + cop i j
  (a+b)*n + a*m - (a+b)*p

lemma wing_cop (i : ℕ) : cop i i/2 = #(outer i) := by
  rw [cop_size,positive_wing]
  split <;> omega

theorem detail_correct (a b i : ℕ) (hw : u < j) : detail a b i j u = premium a b i j u := by
  have he := safe_eq hw
  obtain ⟨v,hv,rfl⟩ : ∃ v, 1 ≤ v ∧ j = u+v := ⟨j-u,by omega,by omega⟩
  have hn := plot_size i u v hv
  have hm := plot_high i u v
  simp only [show 0 < v by omega,and_true] at hm
  have h1 : (i+1)*(u+v-u)-(if u=0 then 1 else 0) = #(plot i (u+v) u 2) := by
    rw [Nat.add_sub_cancel_left];omega
  have h2 : #(plot i (u+v) u 2) - (if u=0 ∧ 0 < i then 1 else 0) -
      (if u≤1 ∧ 2≤u+v then 1 else 0) = #(plot i (u+v) u 3) := by omega
  unfold detail
  dsimp only
  rw [h1,h2,wing_cop,wing_cop,cop_size,cop_size,cop_size]
  have h3 : #(outer (u+v)) + #(copairs u u) + (if u=0 then 0 else 1) -
      #(copairs u (u+v)) = #(safe u (u+v)) := by omega
  rw [h3]
  rfl

def high (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (high f i) (f i)

lemma high_ge (f : ℕ → ℕ) (h : i < j) : f i ≤ high f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [high]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact le_max_of_le_right (by rw [e])
    exact le_max_of_le_left (ih e)

lemma high_mono (f : ℕ → ℕ) (h : i ≤ j) : high f i ≤ high f j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => rw [high];exact le_max_of_le_left ih

def table (a b i j : ℕ) :=
  high (fun l ↦ high (fun k ↦ high (detail a b l (k+1)) (k+1)) j) (i+1)

theorem table_control (a b i j : ℕ) : Control a b i j (table a b i j) := by
  intro l hl k hk w hw
  rw [← detail_correct a b l hw]
  rcases k with _|k
  · omega
  exact ((high_ge _ hw).trans (high_ge (fun m ↦ high (detail a b l (m+1)) (m+1))
    (show k < j by omega))).trans (high_ge (fun x ↦ high (fun m ↦ high (detail a b x (m+1)) (m+1)) j) (show l < i+1 by omega))

end Erdos272.Balance
