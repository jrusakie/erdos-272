import Solution.LeafScaleCover
namespace Erdos272.Cross.Solver
open Finset Balance
variable {L R D m s Z u N n e t w l k i d a b r x y : ℕ}

inductive Fan where
  | point (a r : ℕ)
  | side (x y : Fan)
  | depth (x y : Fan)

def verifyFan (e n : ℕ) : Fan → ℕ → ℕ → ℕ → ℕ → Bool
  | .point a r,l,k,t,w => OK e n l k t w a r
  | .side x y,l,k,t,w =>
    verifyFan e n x l ((l+k)/2) t w && verifyFan e n y ((l+k)/2) k t w
  | .depth x y,l,k,t,w =>
    verifyFan e n x l k t ((t+w)/2) && verifyFan e n y l k ((t+w)/2) w

lemma fan_sound (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (hn : 1000 ≤ L+R) (he : e ∈ ({0,2,3,4} : Finset ℕ)) (hp : 0 < n)
    (hw : Within (L+R) L s n l k t w) (z : Fan) (ho : verifyFan e n z l k t w = true) : False := by
  induction z generalizing l k t w with
  | point a r => exact excludes c h hn he hp hw ho
  | side x y ih jh =>
    rw [verifyFan,Bool.and_eq_true] at ho
    rcases le_total (n*L) ((L+R)*((l+k)/2)) with h1|h1
    · exact ih {hw with right := h1} ho.1
    exact jh {hw with left := h1} ho.2
  | depth x y ih jh =>
    rw [verifyFan,Bool.and_eq_true] at ho
    rcases le_total (n*(s-2)) ((L+R)*((t+w)/2)) with h1|h1
    · exact ih {hw with last := h1} ho.1
    exact jh {hw with start := h1} ho.2

def Large (e : ℕ) := ∀ ⦃L R D m s Z u⦄, Challenge L R D m s Z u →
  Mode (L+R) D m s e → 1000 ≤ L+R → False

lemma proof (he : e ∈ ({0,2,3,4} : Finset ℕ)) (z : Fan)
    (ho : verifyFan e 100000 z 0 100000 8100 50000 = true) : Large e := by
  intro L R D m s Z u c h hn
  have ht := duration hn c.triple c.stock
  have hh := c.extent
  exact fan_sound c h hn he (by decide : 0 < 100000)
    ⟨by omega,by omega,by omega,by omega⟩ z ho

end Erdos272.Cross.Solver
