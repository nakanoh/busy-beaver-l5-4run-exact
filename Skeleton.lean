module

public import Model

@[expose] public section

namespace Reversal

/-- In the numbering given by first visits, the blank column is an initial
chain followed by a turn into an earlier state. -/
def BlankSkeleton {n k : ℕ} [NeZero n] [NeZero k] (M : Tab n k) (d : Bool) : Prop :=
  ∃ a : Fin n → Fin n, Function.Bijective a ∧ a 0 = 0 ∧
    (∀ (i : Fin n) (h : i.val+1 < n), ∃ w, M (a i) 0 = some (d,w,some (a ⟨i.val+1,h⟩))) ∧
    (∃ C S y, S ≠ C ∧ M C 0 = some (!d,y,some S) ∧ ∀ i : Fin n, i.val+1 = n → a i = C)

end Reversal
