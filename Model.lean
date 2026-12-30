module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ENat.Lattice

@[expose] public section
namespace Reversal

/-- A missing instruction stops immediately. A missing successor stops after the move. -/
abbrev Tab (n k : ℕ) := Fin n → Fin k → Option (Bool × Fin k × Option (Fin n))

variable {n k : ℕ}

/-- Read and written words are both in time order. -/
inductive Sweep (M : Tab n k) (d : Bool) :
    Option (Fin n) → List (Fin k) → List (Fin k) → Option (Fin n) → Prop where
  | nil (q) : Sweep M d q [] [] q
  | cons {q x y r xs ys s} (h : M q x = some (d,y,r)) (t : Sweep M d r xs ys s) :
      Sweep M d (some q) (x :: xs) (y :: ys) s

variable [NeZero k]

def readCells (f : List (Fin k)) (t : ℕ) := f.take t ++ List.replicate (t - f.length) 0

def headAt (f : List (Fin k)) (t : ℕ) : Fin k := (f.drop t).headD 0

def Stopped (M : Tab n k) (q : Option (Fin n)) (x : Fin k) : Prop :=
  q.bind (fun i => M i x) = none

/-- The forward list includes the scanned cell. Both lists have implicit
blank tails. Turning reverses the written word and swaps the two sides. -/
inductive Runs (M : Tab n k) :
    Bool → Option (Fin n) → List (Fin k) → List (Fin k) → List ℕ → Prop where
  | done {d q f b} (stop : Stopped M q (headAt f 0)) : Runs M d q f b []
  | more {d q f b t ys r ds} (pos : 0 < t)
      (sw : Sweep M d q (readCells f t) ys r)
      (rest : Runs M (!d) r (headAt f t :: (ys.reverse ++ b)) (f.drop (t+1)) ds) :
      Runs M d q f b (t :: ds)

variable [NeZero n]

def Achieves (n k : ℕ) [NeZero n] [NeZero k] (m T : ℕ) : Prop :=
  ∃ (M : Tab n k) (d : Bool) (ds : List ℕ), Runs M d (some 0) [] [] ds ∧
    ds.length ≤ m ∧ ds.sum = T

noncomputable def S (n k : ℕ) [NeZero n] [NeZero k] (m : ℕ) : ℕ :=
  sSup {T | Achieves n k m T}

def Composite (n : ℕ) : Prop := ∃ c : ℕ, 2 ≤ c ∧ c < n ∧ c ∣ n

end Reversal
