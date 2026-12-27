/-
Checker for dual certificates packed into integers, designed to be evaluated by the kernel.
Definitions only: it uses direct recursors and `Nat` operations that the kernel accelerates.
Soundness is proved in `CertCampos` and `CertReglas`.
The original certificates are due to D. O'Keefe (Erdős #272, `check/five/rows*.xz`).
-/
namespace Cert

inductive Arbol (α : Type) where
  | hoja (x : α)
  | nodo (a b : Arbol α)

/-- Rule with multiplier `w`, `s` rows in `p` (differences of 16 bits), left hull `a`
and right hull `b` (position plus one; zero if there is none).
Meaning: `Σ rows + y_a ≤ y_b`, with `1` in place of `y_b` when `b = 0`. -/
inductive Regla where
  | mk (w s p a b : Nat)

/-- Fold of a tree. -/
noncomputable def pliega {α β : Type} (f : α → β) (g : β → β → β) (t : Arbol α) : β :=
  Arbol.rec (fun x => f x) (fun _ _ a b => g a b) t

/-- Positions of the rows of a rule; they are strictly increasing by construction. -/
noncomputable def sitios (s : Nat) : Nat → Nat → List Nat :=
  Nat.rec (fun _ _ => []) (fun _ ih c p =>
    List.cons (Nat.add c (Nat.land p 65535))
      (ih (Nat.succ (Nat.add c (Nat.land p 65535))) (Nat.shiftRight p 16))) s

section
variable (W : Nat)

/-- `s` ones spaced `W` bits apart. -/
noncomputable def unos (s : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul W s)) 1) (Nat.sub (Nat.shiftLeft 1 W) 1)

/-- With `B = 2^(W-1)`: all fields of `V` are positive. -/
noncomputable def positivos (B U V : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add V (Nat.mul (Nat.pred B) U)) (Nat.mul B U)) (Nat.mul B U)

/-- Clears the lowest bit of each field. -/
noncomputable def poda (U V : Nat) : Nat := Nat.land V (Nat.sub V U)

/-- For each pitch `1..g`, every field keeps at least two elements with no successor. -/
noncomputable def pasos (B U Z g : Nat) : Bool :=
  Nat.rec true (fun g ih => Bool.and
    (positivos B U (poda U (Nat.xor Z (Nat.land Z (Nat.shiftRight Z (Nat.succ g)))))) ih) g

/-- Replaces the zero fields by `11`, which is not a progression. -/
noncomputable def rellena (B U Z : Nat) : Nat :=
  Nat.add Z (Nat.mul 11 (Nat.shiftRight
    (Nat.sub (Nat.mul B U) (Nat.land (Nat.add Z (Nat.mul (Nat.pred B) U)) (Nat.mul B U)))
    (Nat.pred W)))

noncomputable def torcidos1 (G B U Z : Nat) : Bool :=
  Bool.and (positivos B U (poda U Z)) (Bool.and (positivos B U (poda U (poda U Z))) (pasos B U Z G))

/-- Each field of `Z` is zero or is not an arithmetic progression. -/
noncomputable def torcidos (G U Z : Nat) : Bool :=
  torcidos1 G (Nat.shiftLeft 1 (Nat.pred W)) U (rellena W (Nat.shiftLeft 1 (Nat.pred W)) U Z)
end

section
variable (k m W F C : Nat)

/-- Field `i` of the table `T`. -/
noncomputable def palabra (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul k i)) m

noncomputable def disp (L : List Nat) : Nat :=
  List.rec 0 (fun i _ r => Nat.add (Nat.shiftLeft 1 (Nat.mul k i)) r) L

noncomputable def junta (L : List Nat) : Nat :=
  List.rec 0 (fun i _ r => Nat.add (Nat.land (Nat.shiftRight F (Nat.mul k i)) m) (Nat.shiftLeft r W)) L

noncomputable def pares (P S : Nat) (L : List Nat) : Nat :=
  List.rec 0 (fun _ l r => Nat.add (Nat.land P (junta k m W F l)) (Nat.shiftLeft r S)) L

noncomputable def campos : Regla → Nat :=
  Regla.rec fun _ s _ _ _ => Nat.mul s (Nat.succ s)

/-- Block of pairs of a rule: `s*(s+1)` fields. -/
noncomputable def parejas : Regla → Nat :=
  Regla.rec fun _ s p a _ =>
    Nat.add
      (Nat.rec 0 (fun a _ => Nat.land (junta k m W F (sitios s 0 p))
        (Nat.mul (palabra k m C a) (unos W s))) a)
      (Nat.shiftLeft (pares k m W F (junta k m W F (sitios s 0 p)) (Nat.mul W s) (sitios s 0 p)) (Nat.mul W s))

/-- Conditions on the hulls. -/
noncomputable def vale : Regla → Bool :=
  Regla.rec fun _ s p a b =>
    Bool.and
      (Nat.rec true (fun a _ => positivos (Nat.shiftLeft 1 (Nat.pred W)) (unos W s)
        (Nat.land (junta k m W F (sitios s 0 p)) (Nat.mul (palabra k m C a) (unos W s)))) a)
      (Nat.rec true (fun b _ =>
        Bool.and (Nat.beq (Nat.land (junta k m W F (sitios s 0 p)) (Nat.mul (palabra k m C b) (unos W s)))
            (Nat.mul (palabra k m C b) (unos W s)))
          (Nat.rec true (fun a _ => Nat.beq (Nat.land (palabra k m C a) (palabra k m C b))
            (palabra k m C b)) a)) b)

/-- Contribution of a rule to the row vector. -/
noncomputable def izqF : Regla → Nat :=
  Regla.rec fun w s p _ _ => Nat.mul w (disp k (sitios s 0 p))
/-- Contribution of a rule to the hull vector, on the left and on the right. -/
noncomputable def izqC : Regla → Nat :=
  Regla.rec fun w _ _ a _ => Nat.rec 0 (fun a _ => Nat.shiftLeft w (Nat.mul k a)) a
noncomputable def derC : Regla → Nat :=
  Regla.rec fun w _ _ _ b => Nat.rec 0 (fun b _ => Nat.shiftLeft w (Nat.mul k b)) b
noncomputable def paga : Regla → Nat :=
  Regla.rec fun w _ _ _ b => Nat.rec w (fun _ _ => 0) b
noncomputable def masa : Regla → Nat :=
  Regla.rec fun w s _ _ _ => Nat.mul w (Nat.succ s)

noncomputable def cuantos (t : Arbol Regla) : Nat := pliega campos Nat.add t

/-- Concatenation of the blocks of pairs of all rules of the tree. -/
noncomputable def todas (t : Arbol Regla) : Nat :=
  Arbol.rec (fun r => parejas k m W F C r)
    (fun a _ x y => Nat.add x (Nat.shiftLeft y (Nat.mul W (cuantos a)))) t

/-- Validity of all rules of a block. -/
noncomputable def legal (G : Nat) (t : Arbol Regla) : Bool :=
  Bool.and (pliega (vale k m W F C) Bool.and t) (torcidos W G (unos W (cuantos t)) (todas k m W F C t))

/-- Fieldwise comparison of two vectors of `N` fields of `k` bits: `X ≤ Y`. -/
noncomputable def domina (N X Y : Nat) : Bool :=
  Bool.and (Nat.blt X (Nat.shiftLeft 1 (Nat.mul k N)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add Y (Nat.shiftLeft (unos k N) (Nat.pred k))) X)
      (Nat.shiftLeft (unos k N) (Nat.pred k))) (Nat.shiftLeft (unos k N) (Nat.pred k)))
end
end Cert
