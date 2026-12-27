import Solution.Small

namespace Erdos272.Scale

def M : ℕ := 3841992000
def coeff : ℕ := 6323918832
def K : ℕ := 100000

/-- Four times the maximum continuous area on a line of span b. -/
def phi (b t : ℕ) := 2*(b-t)^2 - (b-2*t)^2
def rate (d : ℕ) := M/d^2

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f (i+1)

def part (a t d : ℕ) := rate d * phi a (d*t)

def supply (n x t : ℕ) :=
  4*coeff*x*(n-x) + total (part (n-2*x) t) 12

def target (n t : ℕ) := 2*M*(n-t)^2

def span (e n x d : ℕ) :=
  if (d=2 ∨ d=3) ∧ (e=0 ∨ d<e) then n-x else n

def extra (e n x t : ℕ) :=
  total (fun d ↦ if d=1 then 0 else part (span e n x d) t d) 12

def saving (e n x t : ℕ) :=
  M*(2*(n-t)^2-(n-x-t)^2) + 4*rate e*(2*n^2-(n-x)^2)

def leftTest (n x t r : ℕ) : Prop :=
  2000*supply n x t + 4*M*n^2 ≤ 2000*target n r

def rightTest (e n x t r : ℕ) : Prop :=
  2000*6*extra e n x t + 24*M*n^2 ≤ 2000*saving e n x r

instance (n x t r : ℕ) : Decidable (leftTest n x t r) := by unfold leftTest; infer_instance
instance (e n x t r : ℕ) : Decidable (rightTest e n x t r) := by unfold rightTest; infer_instance

def checkStep (e l r x : ℕ) : Bool :=
  decide (l ≤ r ∧ 2*x ≤ K ∧ (x=0 ∨ leftTest K x l r) ∧ rightTest e K x l r)

def check (e : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | l, [] => decide (50100 ≤ l)
  | l, (r,x)::tail => checkStep e l r x && check e r tail

example : checkStep 2 7700 10350 27942 = true := by decide +kernel

end Erdos272.Scale
