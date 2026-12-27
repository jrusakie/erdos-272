import Solution.Price30
import Solution.Price20
import Solution.Price15
import Solution.Price12
import Solution.Price10
import Solution.Price8
import Solution.LeafProblem

namespace Erdos272.Cross.Solver
open Finset Balance Erdos272.Star
variable {a b d i j r l k u e : ℕ}

def weight (a : ℕ) := a=30 ∨ a=20 ∨ a=15 ∨ a=12 ∨ a=10 ∨ a=8

instance (a : ℕ) : Decidable (weight a) := by unfold weight;infer_instance

def pack (a : ℕ) : ℕ :=
  if a=30 then grid30 else if a=20 then grid20 else if a=15 then grid15 else
  if a=12 then grid12 else if a=10 then grid10 else grid8

lemma loaded (hw : weight a) : Packed (pack a) a (60-2*a) := by
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed30
  · exact packed20
  · exact packed15
  · exact packed12
  · exact packed10
  · exact packed8

lemma light (hw : weight a) : 2*a ≤ 60 := by unfold weight at hw;omega

def pivot (a i : ℕ) :=
  let p := 60-a
  let k := 300*(i+1)-3*p*i
  max p (min 60 (min ((6*p-1)/5) ((180*p*(i+1)+k/2)/k)))

lemma pivot_bounds (hw : weight a) (i : ℕ) :
    0 < pivot a i ∧ a+(60-2*a) ≤ pivot a i ∧ pivot a i ≤ 2*a+(60-2*a) ∧
    5*pivot a i < 6*(a+(60-2*a)) := by
  have := light hw
  unfold pivot
  dsimp only
  omega

def cost (a i j : ℕ) :=
  if j=0 then 0
  else if i < 21 ∧ j < 21 then cell (pack a) i j
  else overhead a (60-2*a) (pivot a i) i

lemma controlled (hw : weight a) (i j : ℕ) : Control a (60-2*a) i j (cost a i j) := by
  unfold cost
  split
  · intro l _ k hk u hu
    omega
  split
  · next hh => exact packed_control (loaded hw) hh.1 hh.2
  obtain ⟨h1,h2,h3,h4⟩ := pivot_bounds hw i
  exact quadratic h1 h2 h3 h4 _ _

def levy (a e l r d : ℕ) := if e ≠ 0 ∧ e ∣ d then 0 else cost a (l/d) (r/d)
def fees (a e l r : ℕ) := Scale.total (levy a e l r) r

lemma levy_zero (hd : r < d) : levy a e l r d = 0 := by
  unfold levy
  rw [Nat.div_eq_of_lt hd]
  simp [cost]

lemma fees_eq {n : ℕ} (hr : r ≤ n) : ∑ d ∈ segment n, levy a e l r d = fees a e l r := by
  have he : ∀ t, ∑ d ∈ segment t, levy a e l r d = Scale.total (levy a e l r) t := by
    intro t
    induction t with
    | zero => simp [segment,Scale.total]
    | succ t ih =>
      rw [Balance.segment_succ,sum_insert (by simp [segment]),ih,Scale.total,add_comm]
  unfold fees
  rw [← he]
  symm
  apply sum_subset
  · intro d hd
    simp only [segment,mem_Icc] at hd ⊢
    omega
  intro d hd hne
  simp only [segment,mem_Icc] at hd hne
  exact levy_zero (by omega)

lemma levy_charge {L R D m : ℕ} (hw : weight a) (hl : L ≤ l) (hr : R ≤ r)
    (he : e = 0 ∨ e=m ∧ m ≤ D) :
    Charge L R D m u a (60-2*a) (levy a e l r) := by
  intro d _ hd i hi j hj hk
  unfold levy
  split
  · next ha =>
    have hh := he.resolve_left ha.1
    exact (hd.resolve_left hh.2.not_gt (hh.1 ▸ ha.2)).elim
  exact controlled hw _ _ i (hi.trans (Nat.div_le_div_right hl)) j (hj.trans (Nat.div_le_div_right hr)) _ hk

end Erdos272.Cross.Solver
