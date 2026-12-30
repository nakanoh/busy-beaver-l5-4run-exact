module

public import Complete

/-!
After the first two long sweeps, every zero in a reverse sweep is
a reset. The third sweep needs at least one right-going one-entry even
when its fresh part falls short of the full blank chain.
-/

@[expose] public section
namespace Reversal.L5
open Period Geometry List
variable {n : ℕ} {M : Tab n 2} {d : Bool} {q r : Option (Fin n)}
  {xs ys : List (Fin 2)}

theorem all_zero (sw : Sweep M d q xs ys r)
    (no : ¬ ∃ f y t, M f 1 = some (d,y,t)) : xs = replicate xs.length 0 := by
  induction sw with
  | nil => rfl
  | @cons f x y t u v s h _ ih =>
    rcases binary x with e | e
    · rw [length_cons,replicate_succ,e]
      exact congrArg (List.cons 0) ih
    · subst x
      exact (no ⟨_,_,_,h⟩).elim

theorem one_needed {C : Fin n} {y : Fin 2} {u : Option (Fin n)}
    (hb : M C 0 = some (!d,y,u))
    (sw : Sweep M d q xs ys (some C)) (long : n ≤ xs.length) :
    ∃ f w t, M f 1 = some (d,w,t) := by
  by_contra no
  have eq := all_zero sw no
  have a : Path M d 0 q xs.length (some C) :=
    mono_path (ys := ys) (by rw [← eq]; exact sw)
  have bound := path_bound a (by
    intro f hf z t g
    cases hf
    rw [hb] at g
    simp at g)
  omega

/-- The congruence applies to the length of the actual moving-halt run. -/
theorem period_obstruction [NeZero n] {i j : ℕ}
    (hn : 3 ≤ n) (hi : 2*n ≤ i) (total : ∀ q x, M q x ≠ none)
    (h : Runs M d (some 0) [] [] [n-1,n+1,i,j]) :
    ∃ c D : ℕ, 2 ≤ c ∧ c ≤ D ∧ D < n ∧ c ∣ n ∧ (j-1) % c = D % c := by
  obtain ⟨C,S,y,pp,uu,ch,hne,hb,hp,hu,sw₂,runs⟩ := prepare h
  have le : (0 :: y :: (uu.reverse ++ [y])).length ≤ i := by simp [hu]; omega
  have reset : Reset M (!d) C S := by
    intro f w t g
    have eq := unique_turn ch _ _ _ g
    subst f
    rw [hb] at g
    simp at g
    exact ⟨rfl,g.2.symm⟩
  obtain ⟨m,p⟩ := crossing_path reset sw₂
  have hm : 2 ≤ m+1 := by
    cases m with
    | zero => cases p; contradiction
    | succ => omega
  cases runs with
  | more _ sw₃ rest =>
    rw [beyond le] at rest
    cases rest with
    | @more _ _ _ _ _ _ r _ pos sw₄ done =>
      cases done with
      | done stop =>
        have hr : r = none := by
          cases r with
          | none => rfl
          | some f => exact (total f _ stop).elim
        subst r
        cases j with
        | zero => omega
        | succ j =>
          have read (z : List (Fin 2)) : readCells (0::z) (j+1) = 0 :: readCells z j := by
            simp [readCells]
          rw [read] at sw₄
          cases sw₄ with
          | cons turn mid =>
            have tc := unique_turn ch _ _ _ turn
            subst_vars
            rw [hb] at turn
            simp at turn
            obtain ⟨rfl,rfl⟩ := turn
            obtain ⟨D,e⟩ := halt_path reset mid
            obtain ⟨_,hd,_⟩ := path_residual p e
            have hD := reserve e (one_needed hb sw₃ (by rw [Upper.read_len]; omega))
            have hdvd := crossing_dvd reset sw₂ p e
            rw [show pp.length+1 = n by omega] at hdvd
            have rem := (final_word reset mid p e).1
            rw [Upper.read_len] at rem
            exact ⟨m+1,D,hm,by omega,by omega,hdvd,rem⟩

theorem obstruction [NeZero n] {i j : ℕ} (hn : 3 ≤ n) (hi : 2*n ≤ i)
    (h : Runs M d (some 0) [] [] [n-1,n+1,i,j]) : Composite n := by
  obtain ⟨_,_,_,total,run⟩ := complete4 h
  obtain ⟨c,D,hc,hle,hD,hdvd,_⟩ := period_obstruction hn hi total run
  exact ⟨c,hc,by omega,hdvd⟩

end Reversal.L5
