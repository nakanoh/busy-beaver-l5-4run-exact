module

public import Bounds

/-!
Complete every missing instruction with a move in the final direction,
followed by a halt. Previously executed moves remain unchanged.
-/

@[expose] public section
namespace Reversal.L5

variable {n : ℕ} {M : Tab n 2} {d : Bool}
namespace Complete

def fill (M : Tab n 2) (a : Bool) : Tab n 2 := fun i x =>
  some ((M i x).getD (a,0,none))

theorem fill_sweep {q r : Option (Fin n)} {xs ys : List (Fin 2)}
    (a : Bool) (sw : Sweep M d q xs ys r) : Sweep (fill M a) d q xs ys r := by
  induction sw with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (by rw [fill,h]; rfl) ih

theorem read_more (f : List (Fin 2)) (t : ℕ) :
    readCells f (t+1) = readCells f t ++ [headAt f t] := by
  induction t generalizing f with
  | zero => cases f <;> simp [readCells,headAt]
  | succ t ih =>
    cases f with
    | nil => simp [readCells,headAt,List.replicate_succ']
    | cons x xs =>
      simp only [readCells,headAt,List.take_succ_cons,List.length_cons,
        Nat.succ_sub_succ_eq_sub,List.cons_append,List.drop_succ_cons]
      exact congrArg (List.cons x) (ih xs)

theorem finish {q : Option (Fin n)} {f b : List (Fin 2)} {j : ℕ}
    (h : Runs M d q f b [j]) :
    ∃ k, (k = j ∨ k = j+1) ∧ Runs (fill M d) d q f b [k] := by
  cases h with
  | @more _ _ _ _ _ ys r _ hj sw rest =>
    cases rest with
    | done stop =>
      cases r with
      | none => exact ⟨j,.inl rfl,.more hj (fill_sweep d sw) (.done rfl)⟩
      | some i =>
        change M i (headAt f j) = none at stop
        have last : fill M d i (headAt f j) = some (d,0,none) := by rw [fill,stop]; rfl
        have extra := Build.join (fill_sweep d sw) (Build.single last)
        rw [← read_more] at extra
        exact ⟨j+1,.inr rfl,.more (by omega) extra (.done rfl)⟩

end Complete
open Complete Period

theorem complete4 [NeZero n] {a b c j : ℕ} (h : Runs M d (some 0) [] [] [a,b,c,j]) :
    ∃ (N : Tab n 2) (k : ℕ), (k = j ∨ k = j+1) ∧
      (∀ q x, N q x ≠ none) ∧ Runs N d (some 0) [] [] [a,b,c,k] := by
  cases h with
  | more ha sa ra =>
    cases ra with
    | more hb sb rb =>
      cases rb with
      | more hc sc rc =>
        obtain ⟨k,hk,rk⟩ := finish rc
        exact ⟨fill M (!(!(!d))),k,hk,fun _ _ => by simp [fill],
          .more ha (fill_sweep _ sa) (.more hb (fill_sweep _ sb)
            (.more hc (fill_sweep _ sc) rk))⟩

/-- Distinct remaining path lengths occupy distinct states. A rightward
transition on one consumes one more state outside that leftward path. -/
theorem reserve {q : Option (Fin n)} {D : ℕ} (a : Path M (!d) 1 q D none)
    (w : ∃ f y r, M f 1 = some (d,y,r)) : D + 1 ≤ n := by
  let right := fun (f : Fin n) => ∃ y r, M f 1 = some (d,y,r)
  have excl {i : ℕ} {f : Fin n} (p : Path M (!d) 1 (some f) (i+1) none)
      (r : right f) : False := by
    obtain ⟨_,_,h⟩ := r
    cases p with
    | cons g _ =>
      rw [h] at g
      simp at g
  apply card_bound (fun i f => if i < D then Path M (!d) 1 (some f) (i+1) none else right f)
  · intro i _
    by_cases lt : i < D
    · simp only [ite_eq_left lt]
      exact path_suffix a (by omega) (Or.inl (by omega))
    · simp only [ite_eq_right lt]
      exact w
  · intro i j f hi hj p t
    split at p <;> split at t
    · have := path_unique p t end_none
      omega
    · exact (excl p t).elim
    · exact (excl t p).elim
    · omega

end Reversal.L5
