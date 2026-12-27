import Solution.LeafBottom

namespace Erdos272.Cross.Solver
open Finset Balance
variable {L R D m s Z u N n e t w l k i : ℕ}

inductive Plan where
  | leaf (code : ℕ)
  | side (x y : Plan)
  | size (x y : Plan)
  | time (i j : ℕ) (x y : Plan)

def verify (e : ℕ) : Plan → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf code, n,N,l,k,t,w =>
    if code=0 then empty e N l k t w else cells e n N l k t w (N+1) 2 code
  | .side x y, n,N,l,k,t,w =>
    let p := (l+k)/2
    verify e x n N l p t w && verify e y n N (p+1) k t w
  | .size x y, n,N,l,k,t,w =>
    let p := (t+w)/2
    verify e x n N l k t p && verify e y n N l k (p+1) w
  | .time i j x y, n,N,l,k,t,w =>
    let p := (n+N)/2
    valid n p i && valid (p+1) N j &&
    verify e x n p l (min k (p-3)) (max t i) (min w (p/2+1)) &&
    verify e y (p+1) N l k (max t j) w

lemma verify_sound (c : Challenge L R D m s Z u) (h : Mode (L+R) D m s e)
    (b : Contains L R s n N l k t w) (z : Plan)
    (hx : verify e z n N l k t w = true) : False := by
  induction z generalizing n N l k t w with
  | leaf code =>
    rw [verify] at hx
    split at hx
    · exact empty_sound c h b hx
    exact cells_sound c h b c.gap hx
  | side x y ih jh =>
    simp only [verify,Bool.and_eq_true] at hx
    rcases le_or_gt L ((l+k)/2) with hp|hp
    · exact ih { b with right := hp } hx.1
    exact jh { b with left := hp } hx.2
  | size x y ih jh =>
    simp only [verify,Bool.and_eq_true] at hx
    rcases le_or_gt s ((t+w)/2) with hp|hp
    · exact ih { b with last := hp } hx.1
    have := b.pos
    have := b.start.trans b.last
    exact jh { b with start := hp, pos := by omega } hx.2
  | time i j x y ih jh =>
    simp only [verify,Bool.and_eq_true] at hx
    rcases le_or_gt (L+R) ((n+N)/2) with hp|hp
    · have ha := trimmed c hp
      have hb := bottom_ok c b.low hp hx.1.1.1
      exact ih ⟨b.low,hp,b.left,le_min b.right ha.1,max_le b.start hb,le_min b.last ha.2,
        b.pos.trans (le_max_left _ _)⟩ hx.1.2
    exact jh ⟨hp,b.high,b.left,b.right,max_le b.start (bottom_ok c hp b.high hx.1.1.2),
      b.last,b.pos.trans (le_max_left _ _)⟩ hx.2

def pass (e n N i : ℕ) (p : Plan) : Bool :=
  valid n N i && verify e p n N 0 (N-3) (max 3 i) (N/2+1)

def Clear (e n N : ℕ) : Prop :=
  ∀ ⦃L R D m s Z u⦄, Challenge L R D m s Z u → Mode (L+R) D m s e →
      n ≤ L+R → L+R ≤ N → False

lemma pass_sound (i : ℕ) (p : Plan) (hv : pass e n N i p = true) : Clear e n N := by
  intro L R D m s Z u c h hn hN
  rw [pass,Bool.and_eq_true] at hv
  obtain ⟨hl,hw⟩ := trimmed c hN
  exact verify_sound c h ⟨hn,hN,Nat.zero_le _,hl,max_le c.triple (bottom_ok c hn hN hv.1),hw,
    (by decide : 2 ≤ 3).trans (le_max_left _ _)⟩ p hv.2

lemma combine (i : ℕ) (left : Clear e n i) (right : Clear e (i+1) N) : Clear e n N := by
  intro L R D m s Z u c h hn hN
  exact (le_or_gt (L+R) i).elim (fun hl ↦ left c h hn hl) (fun hr ↦ right c h hr hN)

end Erdos272.Cross.Solver
