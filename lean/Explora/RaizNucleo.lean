/- Catalogue of small shapes through the root, to be evaluated by the kernel.
   Definitions only, with direct recursors. A shape is a pair of lists `p n`: the positive
   sites and the negatives of the negative ones; the root `0` is not written. The mask of a list
   has bit `0` and the bits of the list set. Correctness is proved in `RaizForma`. -/
namespace Erdos272.Plano.Raiz

/-- Lazy conditional for the kernel. -/
noncomputable def cnd {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b

noncomputable def bit (m i : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight m i)) 1

noncomputable def mask (l : List Nat) : Nat :=
  List.rec 1 (fun a _ r ↦ Nat.lor r (Nat.shiftLeft 1 a)) l

noncomputable def len {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r ↦ Nat.succ r) l

/-- `f` holds on the whole list. -/
noncomputable def every {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ r ↦ cnd (f a) r false) l

/-- The multiples `g, 2g, …, jg` are in the mask. -/
noncomputable def run (m g j : Nat) : Bool :=
  Nat.rec true (fun i r ↦ cnd (bit m (Nat.mul g (Nat.succ i))) r false) j

/-! ### Weight -/

/-- Signed site: `(true,a)` is `a` and `(false,a)` is `-a`. -/
abbrev Site := Bool × Nat

noncomputable def sites (p n : List Nat) : List Site :=
  List.rec (List.rec [] (fun a _ r ↦ (false,a)::r) n) (fun a _ r ↦ (true,a)::r) p

noncomputable def joined (mp mn : Nat) (x y : Site) : Bool :=
  cnd (run (cnd x.1 mp mn) (Nat.gcd x.2 y.2) (Nat.div x.2 (Nat.gcd x.2 y.2)))
    (run (cnd y.1 mp mn) (Nat.gcd x.2 y.2) (Nat.div y.2 (Nat.gcd x.2 y.2))) false

/-- Pairs that are not linked, each one once. -/
noncomputable def loose (mp mn : Nat) (l : List Site) : List (Site × Site) :=
  List.rec [] (fun x t r ↦ List.rec r (fun y _ s ↦ cnd (joined mp mn x y) s ((x,y)::s)) t) l

/-- Entry of a table of premiums: same sign or not, `|a|`, `b` and value. -/
abbrev Prize := Bool × Nat × Nat × Nat

noncomputable def hit (x y : Site) (e : Prize) : Bool :=
  cnd (cnd (cnd x.1 y.1 (cnd y.1 false true)) e.1 (cnd e.1 false true))
    (cnd (Nat.beq (Nat.mul x.2 e.2.2.1) (Nat.mul y.2 e.2.1)) true
      (Nat.beq (Nat.mul x.2 e.2.1) (Nat.mul y.2 e.2.2.1))) false

noncomputable def bonus (tab : List Prize) (x y : Site) : Nat :=
  List.rec 0 (fun e _ r ↦ cnd (hit x y e) (Nat.add e.2.2.2 r) r) tab

noncomputable def bill (tab : List Prize) (L : List (Site × Site)) : Nat :=
  List.rec 0 (fun q _ r ↦ Nat.add (Nat.succ (bonus tab q.1 q.2)) r) L

/-- The list has at least `k` elements; it inspects only those. -/
noncomputable def long {α : Type} (k : Nat) : List α → Bool :=
  Nat.rec (fun _ ↦ true) (fun _ r L ↦ List.rec false (fun _ t _ ↦ r t) L) k

/-- All sites are multiples of `g`, without gaps. -/
noncomputable def straight (g : Nat) (p n : List Nat) : Bool :=
  cnd (every (fun a ↦ cnd (Nat.beq (Nat.mod a g) 0) (run (mask p) g (Nat.div a g)) false) p)
    (every (fun a ↦ cnd (Nat.beq (Nat.mod a g) 0) (run (mask n) g (Nat.div a g)) false) n) false

noncomputable def common (p n : List Nat) : Nat :=
  List.rec (List.rec 0 (fun a _ r ↦ Nat.gcd a r) n) (fun a _ r ↦ Nat.gcd a r) p

noncomputable def drop1 (a : Nat) (l : List Nat) : List Nat :=
  List.rec [] (fun b _ r ↦ cnd (Nat.beq a b) r (b::r)) l

/-- Removing one site of `p` leaves a progression. -/
noncomputable def nearly (p n : List Nat) : Bool :=
  List.rec false (fun a _ r ↦ cnd (straight (common (drop1 a p) n) (drop1 a p) n) true r) p

/-- Thresholds of a table: size `k`, cost `c` of every crooked row and cost `t` at two or more deletions. -/
structure Rule where
  k : Nat
  c : Nat
  t : Nat
  tab : List Prize

noncomputable def pays (i : Nat) (p n : List Nat) (L : List (Site × Site)) (r : Rule) : Bool :=
  cnd (Nat.ble (Nat.add i 2) r.k) true
    (cnd (Nat.ble r.k i)
      (cnd (Nat.ble r.c (bill r.tab L))
        (cnd (Nat.ble r.t (bill r.tab L)) true (cnd (nearly p n) true (nearly n p)))
        (straight 1 p n))
      (cnd (Nat.ble (Nat.add r.t 2) (Nat.add r.k (bill r.tab L))) true (straight 1 p n)))

/-- All the tables hold for the shape `p n`. -/
noncomputable def heavy (rs : List Rule) (p n : List Nat) (L : List (Site × Site)) : Bool :=
  cnd (long 12 L) true (every (pays (Nat.succ (Nat.add (len p) (len n))) p n L) rs)

/-! ### Closure -/

inductive Tree where
  | leaf
  | node (l : Tree) (k : Nat) (r : Tree)

noncomputable def find (x : Nat) (t : Tree) : Bool :=
  Tree.rec false (fun _ k _ a b ↦ cnd (Nat.beq x k) true (cnd (Nat.ble x k) a b)) t

noncomputable def allTree (f : Nat → Bool) (t : Tree) : Bool :=
  Tree.rec true (fun _ k _ a b ↦ cnd (f k) (cnd a b false) false) t

/-- `2^72`: the masks of the catalogue fit. -/
def base : Nat := 4722366482869645213696

noncomputable def key (a b : Nat) : Nat := Nat.add (Nat.mul a base) b

/-- The shape, or its reflection, is in the catalogue. -/
noncomputable def known (t : Tree) (a b : Nat) : Bool :=
  cnd (Nat.ble b a) (cnd (Nat.blt b base) (find (key a b) t) false)
    (cnd (Nat.blt a base) (find (key b a) t) false)

/-- New shape: too large, in the catalogue, or of size nine and already paid. -/
noncomputable def okay (rs : List Rule) (t : Tree) (p n : List Nat) : Bool :=
  cnd (Nat.ble 9 (Nat.add (len p) (len n))) true
    (cnd (Nat.beq (Nat.add (len p) (len n)) 8)
      (heavy rs p n (loose (mask p) (mask n) (sites p n)))
      (known t (mask p) (mask n)))

/-- First missing multiple of `a`, starting from `j`. -/
noncomputable def first (m a f : Nat) : Nat → Nat :=
  Nat.rec (fun j ↦ j) (fun _ r j ↦ cnd (bit m (Nat.mul a j)) (r (Nat.succ j)) j) f

noncomputable def grow (m a : Nat) (f : Nat → Bool) : Bool :=
  cnd (bit m (Nat.mul a (first m a 9 1))) false (f (Nat.mul a (first m a 9 1)))

/-- `s, 2s, …, ks` in front of `l`. -/
noncomputable def mults (s k : Nat) (l : List Nat) : List Nat :=
  Nat.rec l (fun j r ↦ (Nat.mul s (Nat.succ j))::r) k

/-- Those missing among `s, 2s, …, ks`, in front of `l`. -/
noncomputable def fresh (m s k : Nat) (l : List Nat) : List Nat :=
  Nat.rec l (fun j r ↦ cnd (bit m (Nat.mul s (Nat.succ j))) r ((Nat.mul s (Nat.succ j))::r)) k

noncomputable def scale (q : Nat) (l : List Nat) : List Nat :=
  List.rec [] (fun a _ r ↦ (Nat.mul q a)::r) l

/-- Divide the pitch of the site `a` by the prime `q`. -/
noncomputable def split (rs : List Rule) (t : Tree) (p n : List Nat) (m a q : Nat) : Bool :=
  cnd (Nat.beq (Nat.mod a q) 0)
    (cnd (bit m (Nat.div a q)) true (okay rs t (fresh m (Nat.div a q) (Nat.pred q) p) n))
    (cnd (Nat.ble 10 (Nat.add (Nat.add (len p) (len n)) q)) true
      (okay rs t (mults a (Nat.pred q) (scale q p)) (scale q n)))

/-- All the moves from positive sites. -/
noncomputable def moves (rs : List Rule) (t : Tree) (p n : List Nat) (mp mn : Nat) : Bool :=
  every (fun a ↦ cnd (grow mp a fun b ↦ okay rs t (b::p) n)
    (cnd (grow mn a fun b ↦ okay rs t p (b::n))
      (every (split rs t p n mp a) [2,3,5,7]) false) false) p

/-- Set bits other than bit zero, from largest to smallest. -/
noncomputable def bits (f : Nat) : Nat → List Nat :=
  Nat.rec (fun _ ↦ []) (fun _ r m ↦ cnd (Nat.ble m 1) []
    ((Nat.log2 m)::(r (Nat.sub m (Nat.shiftLeft 1 (Nat.log2 m)))))) f

/-- Strictly decreasing list of positive numbers. -/
noncomputable def desc (l : List Nat) : Bool :=
  List.rec true (fun a t r ↦ cnd (Nat.ble 1 a)
    (cnd (List.rec true (fun b _ _ ↦ Nat.blt b a) t) r false) false) l

/-- An entry of the catalogue: it is read correctly, pays, and its moves do not leave the catalogue. -/
noncomputable def entry1 (rs : List Rule) (t : Tree) (p n : List Nat) (mp mn : Nat) : Bool :=
  cnd (Nat.beq (mask p) mp) (cnd (Nat.beq (mask n) mn) (cnd (desc p) (cnd (desc n)
    (cnd (heavy rs p n (loose mp mn (sites p n)))
      (cnd (moves rs t p n mp mn) (moves rs t n p mn mp) false) false) false) false) false) false

noncomputable def entry (rs : List Rule) (t : Tree) (x : Nat) : Bool :=
  entry1 rs t (bits 9 (Nat.div x base)) (bits 9 (Nat.mod x base)) (Nat.div x base) (Nat.mod x base)

end Erdos272.Plano.Raiz
