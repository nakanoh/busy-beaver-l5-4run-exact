module
public import Bounds

/-!
The three-move deficit window.  We measure each sweep against its
actual forward list.  A short return can leave cells on the other side,
so that contribution is kept until the second run is known to be long.
-/

@[expose] public section
namespace Reversal.L5
open List Upper
namespace Window

variable {n : ℕ} {M : Tab n 2} {d : Bool} {q : Option (Fin n)}
  {f b : List (Fin 2)} {t : ℕ}

/-- A final sweep cannot use an extra blank when the whole blank column
continues. Its last move would lead to another enabled instruction. -/
theorem last_inside (run : Runs M d q f b [t])
    (live0 : ∀ x, ∃ d' y' u', M x 0 = some (d',y',some u')) : t ≤ f.length := by
  by_contra bad
  cases run with
  | more _ sw stop =>
    have ex := ends stop
    rw [Geometry.beyond (by omega : f.length ≤ t)] at ex
    rw [Geometry.full_read (by omega : f.length ≤ t),
      show t - f.length = t - f.length - 1 + 1 by omega, replicate_succ',
      ← append_assoc] at sw
    exact live sw live0 ex

/-- The first reverse move continues since there is another sweep. -/
theorem live_column {r : Fin n} {ys : List (Fin 2)}
    (ht : 0 < t) (sw : Sweep M (!d) q (readCells (0 :: f) t) ys (some r))
    (hc : cap M d + 1 = n) :
    ∀ x, ∃ d' y' u', M x 0 = some (d',y',some u') := by
  cases t with
  | zero => omega
  | succ i =>
    simp only [readCells,take_succ_cons,cons_append] at sw
    cases sw with
    | @cons _ _ _ u _ _ _ h tail =>
      cases u with
      | none => exact (Geometry.nonempty tail).elim
      | some => exact all_continue h hc

theorem widths [NeZero n] {i j k l : ℕ} (run : Runs M d (some 0) [] [] [i,j,k,l]) :
    j ≤ i+1 + cap M (!d) ∧ k ≤ j+1 + cap M d ∧
    l ≤ k+1+(i-j) + spare M d ∧ (cap M d + 1 = n → l ≤ k+1+(i-j)) := by
  cases run with
  | @more _ _ _ _ _ vs _ _ _ firstSw r₂ =>
    have len₁ := (Upper.lengths firstSw).trans (read_len [] i)
    simp only [headAt,drop_nil,headD_nil,append_nil] at r₂
    cases r₂ with
    | @more _ _ _ _ _ ws _ _ hj secondSw r₃ =>
      have lj := virgin secondSw (ends r₃)
      have len₂ := (Upper.lengths secondSw).trans (read_len _ j)
      simp only [length_cons,length_reverse,len₁,isEmpty_cons,Bool.not_false,ite_true] at lj
      simp only [Bool.not_not,append_nil] at r₃
      obtain ⟨_,_,_,rfl,_⟩ := Geometry.first_cell r₃
      cases r₃ with
      | @more _ _ _ _ _ zs _ _ _ thirdSw r₄ =>
        have lk := virgin thirdSw (ends r₄)
        have len₃ := (Upper.lengths thirdSw).trans (read_len _ k)
        simp only [length_cons,length_reverse,len₂,isEmpty_cons,Bool.not_false,ite_true] at lk
        have lfresh : l ≤ k+1+(i-j) + spare M d := by
          cases r₄ with
          | more _ fourthSw stop =>
            have h := virgin fourthSw (ends stop)
            simp only [length_cons,length_reverse,length_drop,length_append,len₁,len₃,
              isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false,spare_flip] at h
            omega
        refine ⟨lj,lk,lfresh,?_⟩
        intro hc
        have h := last_inside r₄ (live_column hj secondSw hc)
        simp only [length_cons,length_reverse,length_drop,length_append,len₁,len₃] at h
        omega

end Window

theorem near {n : ℕ} [NeZero n] {M : Tab n 2} {d : Bool} {ds : List ℕ}
    (hn : 4 ≤ n) (run : Runs M d (some 0) [] [] ds) (hw : ds.length ≤ 4) (ht : 6*n ≤ ds.sum) :
    ds = [n-1,n,2*n,2*n+1] ∨ ds = [n-2,n+1,2*n,2*n+1] ∨
      ∃ i j, ds = [n-1,n+1,i,j] ∧ 2*n ≤ i ∧ i ≤ 2*n+1 ∧ j ≤ i+1 := by
  have four : ds.length = 4 := by
    by_contra bad
    have bound := Upper.upper run (show ds.length ≤ 3 by omega)
    rw [U_three] at bound
    omega
  match ds with
  | [a,b,i,j] =>
    obtain ⟨_,ha,hc⟩ := Upper.turn run
    have hb := budget M d
    obtain ⟨h₂,h₃,h₄,h₅⟩ := Window.widths run
    simp only [sum_cons,sum_nil,add_zero] at ht
    have crossing : a ≤ b := by omega
    have last : j ≤ i+1 := by
      by_cases h : cap M d + 1 = n
      · have := h₅ h
        omega
      · omega
    by_cases h : b ≤ n
    · left
      simp only [cons.injEq,and_true]
      omega
    by_cases h' : a = n-2
    · right; left
      simp only [cons.injEq,and_true]
      omega
    right; right
    refine ⟨i,j,?_,by omega,by omega,last⟩
    simp only [cons.injEq,and_true]
    omega
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at four

end Reversal.L5
