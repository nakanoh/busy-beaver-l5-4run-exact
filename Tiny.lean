module
public import Bounds

/-!
# One through four states

The tables below are the explicit witnesses in Section 7. The two- and
three-state upper bounds use the proved direction-word search from Small.
Each word is tested by kernel reduction. The four-state upper bound is
separate and does not use this search.
-/

@[expose] public section
namespace Reversal.L5
open List

def tableOne : Tab 1 2 := fun _ x =>
  if x = 0 then some (true, 0, none) else none

def tableTwo : Tab 2 2 := fun i x =>
  if x = 0 then
    if i = 0 then some (true, 0, some 1) else some (false, 1, some 0)
  else if i = 0 then some (false, 0, none) else some (true, 1, some 1)

def tableThree : Tab 3 2 := fun i x =>
  if x = 0 then
    if i = 0 then some (true, 1, some 1)
    else if i = 1 then some (true, 0, some 2)
    else some (false, 1, some 2)
  else if i = 0 then some (false, 0, none)
  else if i = 1 then some (true, 1, some 1)
  else some (false, 1, some 0)

def tableFour : Tab 4 2 := fun i x =>
  if x = 0 then
    if i = 0 then some (true, 1, some 1)
    else if i = 1 then some (true, 0, some 2)
    else if i = 2 then some (true, 1, some 3)
    else some (false, 1, some 0)
  else if i = 0 then some (false, 0, some 3)
  else if i = 3 then some (false, 0, none)
  else some (true, 1, some 1)

theorem runOne : Runs tableOne true (some 0) [] [] [1] :=
  .more (ys := [0]) (r := none) (by decide) (.cons rfl (.nil _)) (.done rfl)

theorem runTwo : Runs tableTwo true (some 0) [] [] [1,1,2,2] := by
  refine .more (ys := [0]) (r := some 1) (by decide) (.cons rfl (.nil _)) ?_
  refine .more (ys := [1]) (r := some 0) (by decide) (.cons rfl (.nil _)) ?_
  refine .more (ys := [0,1]) (r := some 1) (by decide)
    (.cons (r := some 1) rfl (.cons rfl (.nil _))) ?_
  exact .more (ys := [1,0]) (r := none) (by decide)
    (.cons (r := some 0) rfl (.cons rfl (.nil _))) (.done rfl)

theorem runThree : Runs tableThree true (some 0) [] [] [2,3,5,4] := by
  refine .more (ys := [1,0]) (r := some 2) (by decide)
    (.cons (r := some 1) rfl (.cons rfl (.nil _))) ?_
  refine .more (ys := [1,1,1]) (r := some 0) (by decide)
    (.cons (r := some 2) rfl (.cons (r := some 2) rfl (.cons rfl (.nil _)))) ?_
  refine .more (ys := [1,1,1,1,0]) (r := some 2) (by decide)
    (.cons (r := some 1) rfl (.cons (r := some 1) rfl (.cons (r := some 1) rfl
      (.cons (r := some 1) rfl (.cons rfl (.nil _)))))) ?_
  exact .more (ys := [1,1,1,0]) (r := none) (by decide)
    (.cons (r := some 2) rfl (.cons (r := some 2) rfl
      (.cons (r := some 0) rfl (.cons rfl (.nil _))))) (.done rfl)

theorem runFour : Runs tableFour true (some 0) [] [] [3,5,8,9] := by
  refine .more (ys := [1,0,1]) (r := some 3) (by decide)
    (.cons (r := some 1) rfl (.cons (r := some 2) rfl (.cons rfl (.nil _)))) ?_
  refine .more (ys := [1,0,1,0,1]) (r := some 0) (by decide)
    (.cons (r := some 0) rfl (.cons (r := some 3) rfl (.cons (r := some 0) rfl
      (.cons (r := some 3) rfl (.cons rfl (.nil _)))))) ?_
  refine .more (ys := [1,1,0,1,0,1,0,1]) (r := some 3) (by decide)
    (.cons (r := some 1) rfl (.cons (r := some 1) rfl (.cons (r := some 2) rfl
      (.cons (r := some 1) rfl (.cons (r := some 2) rfl (.cons (r := some 1) rfl
        (.cons (r := some 2) rfl (.cons rfl (.nil _))))))))) ?_
  exact .more (ys := [1,0,1,0,1,0,1,0,0]) (r := none) (by decide)
    (.cons (r := some 0) rfl (.cons (r := some 3) rfl (.cons (r := some 0) rfl
      (.cons (r := some 3) rfl (.cons (r := some 0) rfl (.cons (r := some 3) rfl
        (.cons (r := some 0) rfl (.cons (r := some 3) rfl
          (.cons rfl (.nil _)))))))))) (.done rfl)

theorem four_lower : 25 ≤ S 4 2 4 :=
  Achieves.le_S ⟨_, _, _, runFour, by decide, by decide⟩

namespace FiniteCheck

/-- All admissible lengths are positive. We test only words strictly
longer than the exhibited table. -/
abbrev RejectAt (n b i j : ℕ) [NeZero n] : Prop :=
  ∀ k' : Fin (2*n+1), ∀ l' : Fin (2*n+2),
    let k := k'.val+1
    let l := l'.val+1
    b < i+j+k+l →
      k ≤ j+n →
      max i (k-(j+1)) + (j-(i+1)) + (l-(k+1+(i-j))) ≤ n →
      Tiny.starts n [i,j,k,l] = false

set_option maxHeartbeats 20000000
theorem check211 : RejectAt 2 6 1 1 := by decide +kernel
theorem check212 : RejectAt 2 6 1 2 := by decide +kernel
theorem check213 : RejectAt 2 6 1 3 := by decide +kernel
theorem check311 : RejectAt 3 14 1 1 := by decide +kernel
theorem check312 : RejectAt 3 14 1 2 := by decide +kernel
theorem check313 : RejectAt 3 14 1 3 := by decide +kernel
theorem check314 : RejectAt 3 14 1 4 := by decide +kernel
theorem check321 : RejectAt 3 14 2 1 := by decide +kernel
theorem check322 : RejectAt 3 14 2 2 := by decide +kernel
theorem check323 : RejectAt 3 14 2 3 := by decide +kernel
theorem check324 : RejectAt 3 14 2 4 := by decide +kernel

abbrev Reject (n b : ℕ) [NeZero n] : Prop :=
  ∀ i j : ℕ, 0 < i → i < n → 0 < j → j ≤ n+1 → RejectAt n b i j

theorem rejectTwo : Reject 2 6 := by
  intro i j hi hii hj hjj
  obtain rfl : i = 1 := by omega
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · exact check211
  · exact check212
  · exact check213

theorem rejectThree : Reject 3 14 := by
  intro i j hi hii hj hjj
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
  · exact check311
  · exact check312
  · exact check313
  · exact check314
  · exact check321
  · exact check322
  · exact check323
  · exact check324

/-- The third sweep faces exactly the second word with a fresh head
cell. The fourth also sees any unvisited tail of the first word.
Reserve capacity for the last sweep is disjoint from both turning pools. -/
theorem widths {n i j k l : ℕ} [NeZero n] {M : Tab n 2} {d : Bool}
    (run : Runs M d (some 0) [] [] [i,j,k,l]) :
    0 < j ∧ 0 < k ∧ 0 < l ∧ k ≤ j+n ∧
      max i (k-(j+1)) + (j-(i+1)) + (l-(k+1+(i-j))) ≤ n := by
  obtain ⟨_,first,cap⟩ := Upper.turn run
  have bud := Upper.budget M d
  cases run with
  | @more _ _ _ _ _ a _ _ _ sw₁ r =>
    have ha := (Upper.lengths sw₁).trans (Upper.read_len _ _)
    cases r with
    | @more _ _ _ _ _ u _ _ hj sw₂ r =>
      have hu := (Upper.lengths sw₂).trans (Upper.read_len _ _)
      have wj := Upper.virgin sw₂ (Upper.ends r)
      cases r with
      | @more _ _ _ _ _ v _ _ hk sw₃ r =>
        have hv := (Upper.lengths sw₃).trans (Upper.read_len _ _)
        have wk := Upper.virgin sw₃ (Upper.ends r)
        cases r with
        | more hl sw₄ r =>
          have wl := Upper.virgin sw₄ (Upper.ends r)
          simp only [length_cons,length_append,length_reverse,length_drop,length_nil,
            ha,hu,hv,isEmpty_cons,isEmpty_nil,Bool.not_true,Bool.not_false,
            Bool.false_eq_true,ite_false,ite_true,Bool.not_not,Upper.spare_flip] at wj wk wl
          exact ⟨hj,hk,hl,by omega,by omega⟩

theorem bound {n b : ℕ} [NeZero n] (hn : n = 2 ∨ n = 3) (hb : 3*n ≤ b)
    (noneLong : Reject n b) : S n 2 4 ≤ b := by
  obtain ⟨M,d,ds,run,hw,ht⟩ := S_attained n 2 4
  rw [← ht]
  by_cases short : ds.length ≤ 3
  · exact (Upper.small hn run short).trans hb
  have hl : ds.length = 4 := by omega
  match ds with
  | [i,j,k,l] =>
    obtain ⟨pos,hi,hc⟩ := Upper.turn run
    obtain ⟨hj,hk,hh,kw,slots⟩ := widths run
    have budget := Upper.budget M d
    have le := Upper.domination run (w := 0) (by simp)
    simp only [length_cons,length_nil,ideal,zero_add,forall₂_cons] at le
    simp only [sum_cons,sum_nil,add_zero]
    by_contra bad
    have dead := noneLong i j pos (by omega) hj (by omega)
      ⟨k-1,by omega⟩ ⟨l-1,by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp only [Nat.sub_add_cancel hk, Nat.sub_add_cancel hh] at dead
    have live := Tiny.starts_true run
    rw [dead] at live
    contradiction
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl

end FiniteCheck

theorem two : S 2 2 4 = 6 :=
  le_antisymm (FiniteCheck.bound (by decide) (by decide) FiniteCheck.rejectTwo)
    (Achieves.le_S ⟨_, _, _, runTwo, by decide, by decide⟩)

theorem three : S 3 2 4 = 14 :=
  le_antisymm (FiniteCheck.bound (by decide) (by decide) FiniteCheck.rejectThree)
    (Achieves.le_S ⟨_, _, _, runThree, by decide, by decide⟩)

end Reversal.L5
