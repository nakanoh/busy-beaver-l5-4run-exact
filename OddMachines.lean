module
public import Construct

/-!
Both odd families.  Words are always in time order.  The two machines
share an alternating blank chain, but have different return sweeps.
-/

@[expose] public section
namespace Reversal.L5
namespace Machines
open List Build

variable {n t : ℕ} [NeZero n]

theorem pairs {M : Tab n 2} {x y : Fin 2}
    (he : ∀ i : ℕ, i < t →
      M (st n (2*i)) 0 = some (true,x,some (st n (2*i+1))))
    (ho : ∀ i : ℕ, i < t →
      M (st n (2*i+1)) 0 = some (true,y,some (st n (2*i+2)))) :
    Sweep M true (some 0) (replicate (2*t) 0) (copies [x,y] t)
      (some (st n (2*t))) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero]
    exact .nil _
  | succ i ih =>
    rw [Nat.mul_succ, replicate_succ', replicate_succ', append_assoc, copies_add [x,y] i 1]
    exact join (ih (fun j h => he j (by omega)) (fun j h => ho j (by omega)))
      (.cons (he i (by omega)) (.cons (ho i (by omega)) (.nil _)))

/-- Slide the initial letter past the given number of pairs. -/
theorem slide (x y : Fin 2) (t : ℕ) :
    x :: copies [y,x] t = copies [x,y] t ++ [x] :=
  (copies_shift [x] [y] t).symm

/-- Family A has just one leftward instruction on blank. -/
def tableA (n : ℕ) [NeZero n] : Tab n 2 := fun q x =>
  let i := q.val
  if x = 0 then
    if i = n-1 then some (false,1,some (st n 1))
    else some (true,if i % 2 = 0 then 0 else 1,some (st n (i+1)))
  else if i = 0 then some (true,0,some (st n 2))
  else if i = 1 then some (false,1,some (st n (n-1)))
  else if i = 2 then some (true,1,some 0)
  else if i = n-1 then some (false,0,none)
  else none

theorem firstA (eq : n = 2*t+1) :
    Sweep (tableA n) true (some 0) (replicate (n-1) 0)
      (copies [0,1] t) (some (st n (n-1))) := by
  rw [show n-1 = 2*t by omega]
  apply pairs
  · intro i hi
    simp only [tableA, value (show 2*i < n by omega), ite_true,
      ite_eq_right (show 2*i ≠ n-1 by omega), show 2*i % 2 = 0 by omega]
  · intro i hi
    simp only [tableA, value (show 2*i+1 < n by omega), ite_true,
      ite_eq_right (show 2*i+1 ≠ n-1 by omega), ite_eq_right (show (2*i+1) % 2 ≠ 0 by omega)]

theorem runA (hn : 5 ≤ n) (eq : n = 2*t+1) :
    Runs (tableA n) true (some 0) [] [] [n-1,n,2*n,2*n+1] := by
  have turn : tableA n (st n (n-1)) 0 = some (false,1,some (st n 1)) := by
    simp [tableA]
  have mark : tableA n (st n 1) 1 = some (false,1,some (st n (n-1))) := by
    simp [tableA, Nat.mod_eq_of_lt (show 1 < n by omega)]
  have left : Sweep (tableA n) false (some (st n 1)) [1,0] [1,1] (some (st n 1)) :=
    .cons mark (Build.single turn)
  have start : Sweep (tableA n) true (some (st n 1)) [0,1] [1,1] (some 0) := by
    refine .cons (r := some (st n 2)) ?_ (.cons ?_ (.nil _))
    · simp [tableA, Nat.mod_eq_of_lt (show 1 < n by omega), show 1 ≠ n-1 by omega]
    · simp [tableA, Nat.mod_eq_of_lt (show 2 < n by omega)]
  have right : Sweep (tableA n) true (some 0) [1,1] [0,1] (some 0) := by
    refine .cons (r := some (st n 2)) ?_ (.cons ?_ (.nil _))
    · simp [tableA]
    · simp [tableA, Nat.mod_eq_of_lt (show 2 < n by omega)]
  have finish : Sweep (tableA n) false (some (st n 1)) [1,1] [1,0] none := by
    refine .cons mark (Build.single ?_)
    simp [tableA, show n-1 ≠ 0 by omega, show n-1 ≠ 1 by omega, show n-1 ≠ 2 by omega]
  have sw₁ := firstA eq
  have sw₂ := Sweep.cons turn (repeatBlock left t)
  have sw₃ := join (join start (repeatBlock right t)) sw₁
  have sw₄ := Sweep.cons turn (join (repeatBlock left (t+t)) finish)
  have len₁ : (0 :: (copies [0,1] t : List (Fin 2)).reverse).length = n := by
    simp; omega
  have len₂ : (0 :: (1 :: (copies [1,1] t : List (Fin 2))).reverse).length = n+1 := by
    simp; omega
  have len₃ : (0 :: (([1,1] ++ copies [0,1] t ++ copies [0,1] t : List (Fin 2))).reverse).length
      = 2*n+1 := by simp; omega
  refine pass (by omega) (by simp) sw₁ (by simp) ?_
  refine pass (by omega) (by omega) sw₂ ?_ ?_
  · rw [len₁, Nat.sub_self, replicate_zero, append_nil, reverse_copies]
    rfl
  refine pass (by omega) (by omega) sw₃ ?_ ?_
  · rw [len₂, show 2*n-(n+1) = n-1 by omega, reverse_cons, reverse_copies]
    change (0 :: (copies [1,1] t ++ [1])) ++ replicate (n-1) (0 : Fin 2) =
      (0 :: 1 :: copies [1,1] t) ++ replicate (n-1) 0
    rw [slide 1 1 t]
  refine pass (by omega) (by omega) sw₄ ?_ (.done rfl)
  rw [len₃, Nat.sub_self, replicate_zero, append_nil, reverse_append, reverse_append,
    reverse_copies, copies_add [1,0] t t, append_assoc]
  rfl

/-- Family B uses two different leftward instructions on blank. -/
def tableB (n : ℕ) [NeZero n] : Tab n 2 := fun q x =>
  let i := q.val
  if x = 0 then
    if i = n-2 then some (false,1,some (st n (n-1)))
    else if i = n-1 then some (false,0,some 0)
    else some (true,if i % 2 = 0 then 1 else 0,some (st n (i+1)))
  else if i = n-1 then some (false,0,some (st n (n-2)))
  else if i = 0 then some (false,0,none)
  else if i = 1 ∨ i = 2 then some (true,0,some 0)
  else none

def seed (t : ℕ) : List (Fin 2) := copies [1,0] t ++ [1]

theorem firstB (eq : n = 2*t+3) :
    Sweep (tableB n) true (some 0) (replicate (n-2) 0) (seed t)
      (some (st n (n-2))) := by
  have forward : Sweep (tableB n) true (some 0) (replicate (2*t) 0)
      (copies [1,0] t) (some (st n (2*t))) := by
    apply pairs
    · intro i hi
      simp only [tableB, value (show 2*i < n by omega), ite_true,
        ite_eq_right (show 2*i ≠ n-2 by omega), ite_eq_right (show 2*i ≠ n-1 by omega),
        show 2*i % 2 = 0 by omega]
    · intro i hi
      simp only [tableB, value (show 2*i+1 < n by omega), ite_true,
        ite_eq_right (show 2*i+1 ≠ n-2 by omega), ite_eq_right (show 2*i+1 ≠ n-1 by omega),
        ite_eq_right (show (2*i+1) % 2 ≠ 0 by omega)]
  rw [show n-2 = 2*t+1 by omega, replicate_succ']
  refine join forward (Build.single ?_)
  simp only [tableB, value (show 2*t < n by omega), ite_true,
    ite_eq_right (show 2*t ≠ n-2 by omega), ite_eq_right (show 2*t ≠ n-1 by omega),
    show 2*t % 2 = 0 by omega]

theorem finalRead (t : ℕ) :
    (([1,0,0] ++ copies [1,0] (t+1) ++ seed t).reverse) =
      copies [1,0] (t+(t+1)+1) ++ [0,1] := by
  rw [seed, reverse_append, reverse_append, reverse_append, reverse_copies, reverse_copies]
  change (1 :: copies [0,1] t) ++ (copies [0,1] (t+1) ++ [0,0,1]) =
    copies [1,0] (t+(t+1)+1) ++ [0,1]
  rw [cons_append, ← append_assoc, ← copies_add, ← cons_append, slide,
    copies_add [1,0] (t+(t+1)) 1, append_assoc, append_assoc]
  rfl

theorem runB (hn : 5 ≤ n) (eq : n = 2*t+3) :
    Runs (tableB n) true (some 0) [] [] [n-2,n+1,2*n,2*n+1] := by
  have turn : tableB n (st n (n-2)) 0 = some (false,1,some (st n (n-1))) := by
    simp [tableB, Nat.mod_eq_of_lt (show n-2 < n by omega)]
  have exitL : tableB n (st n (n-1)) 0 = some (false,0,some 0) := by
    simp [tableB, show n-1 ≠ n-2 by omega]
  have mark : tableB n (st n (n-1)) 1 = some (false,0,some (st n (n-2))) := by
    simp [tableB]
  have left : Sweep (tableB n) false (some (st n (n-2))) [0,1] [1,0]
      (some (st n (n-2))) := .cons turn (Build.single mark)
  have tail : Sweep (tableB n) false (some (st n (n-2))) [0,0] [1,0] (some 0) :=
    .cons turn (Build.single exitL)
  have beginR : tableB n 0 0 = some (true,1,some (st n 1)) := by
    simp [tableB, show 0 ≠ n-2 by omega, show 0 ≠ n-1 by omega]
  have start : Sweep (tableB n) true (some 0) [0,0,1] [1,0,0] (some 0) := by
    refine .cons beginR (.cons (r := some (st n 2)) ?_ (.cons ?_ (.nil _)))
    · simp [tableB, Nat.mod_eq_of_lt (show 1 < n by omega),
        show 1 ≠ n-2 by omega, show 1 ≠ n-1 by omega]
    · simp [tableB, Nat.mod_eq_of_lt (show 2 < n by omega), show 2 ≠ n-1 by omega]
  have right : Sweep (tableB n) true (some 0) [0,1] [1,0] (some 0) := by
    refine .cons beginR (Build.single ?_)
    simp [tableB, Nat.mod_eq_of_lt (show 1 < n by omega), show 1 ≠ n-1 by omega]
  have back : Sweep (tableB n) false (some (st n (n-1))) [1,0] [0,1]
      (some (st n (n-1))) := .cons mark (Build.single turn)
  have finish : Sweep (tableB n) false (some (st n (n-1))) [0,1] [0,0] none := by
    refine .cons exitL (Build.single ?_)
    simp [tableB, show 0 ≠ n-1 by omega]
  have sw₁ := firstB eq
  have sw₂ := join (repeatBlock left (t+1)) tail
  have sw₃ := join (join start (repeatBlock right (t+1))) sw₁
  have sw₄ := Sweep.cons turn (join (repeatBlock back (t+(t+1)+1)) finish)
  have len₁ : (0 :: (seed t).reverse).length = n-1 := by simp [seed]; omega
  have len₂ : (0 :: (copies [1,0] (t+1) ++ [1,0] : List (Fin 2)).reverse).length = n+2 := by
    simp; omega
  have len₃ : (0 :: ([1,0,0] ++ copies [1,0] (t+1) ++ seed t).reverse).length = 2*n+1 := by
    simp [seed]; omega
  refine pass (by omega) (by simp) sw₁ (by simp) ?_
  refine pass (by omega) (by omega) sw₂ ?_ ?_
  · rw [len₁, show n+1-(n-1) = 2 by omega, seed, reverse_append, reverse_copies]
    rfl
  refine pass (by omega) (by omega) sw₃ ?_ ?_
  · rw [len₂, show 2*n-(n+2) = n-2 by omega, reverse_append, reverse_copies]
    rfl
  refine pass (by omega) (by omega) sw₄ ?_ (.done rfl)
  rw [len₃, Nat.sub_self, replicate_zero, append_nil, finalRead]

end Machines

theorem odd_machines {n : ℕ} [NeZero n] (hn : 5 ≤ n) (ho : n % 2 = 1) :
    (∃ M : Tab n 2, Runs M true (some 0) [] [] [n-1,n,2*n,2*n+1]) ∧
    (∃ M : Tab n 2, Runs M true (some 0) [] [] [n-2,n+1,2*n,2*n+1]) :=
  ⟨⟨_, Machines.runA (t := n/2) hn (by omega)⟩,
   ⟨_, Machines.runB (t := n/2-1) hn (by omega)⟩⟩

end Reversal.L5
