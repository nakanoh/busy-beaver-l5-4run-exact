module
public import Weight
public import Numeric
public import Geometry
public import Small
public import Construct

@[expose] public section
namespace Reversal
open List
variable {n k : ℕ} [NeZero n] [NeZero k] {m T : ℕ}
  {M : Tab n k} {d : Bool} {ds : List ℕ}
namespace Upper

theorem many (run : Runs M d (some 0) [] [] ds) (hm : 3 ≤ ds.length) :
    ds.sum ≤ U n ds.length ∧
    (ds.sum = U n ds.length → ds = ideal (n-1) 1 0 0 ds.length) := by
  have ha : cap M d < n := by
    match ds with
    | i::j::l => exact (turn run).2.2
    | [] | [_] => simp at hm
  obtain ⟨hs,eq⟩ := compare (domination run (w := 0) (by simp))
  obtain ⟨ub,fr⟩ := ideal_bound hm ha (budget M d).le
  refine ⟨hs.trans ub,fun e => ?_⟩
  have he := eq (le_antisymm hs (ub.trans e.ge))
  obtain ⟨a,b,c⟩ := fr (le_antisymm ub (e.ge.trans hs))
  rwa [a,b,c] at he

theorem exact_upper (run : Runs M d (some 0) [] [] ds) : ds.sum ≤ U n ds.length := by
  by_cases h : 3 ≤ ds.length
  · exact (many run h).1
  match ds with
  | [] => exact le_refl 0
  | [t] =>
    have u := (compare (domination run (w := 0) (by simp))).1
    have hb := budget M d
    rw [show [t].length = 1 by rfl,U_one]
    simp only [length_cons,length_nil,ideal,sum_cons,sum_nil,add_zero,zero_add] at u ⊢
    omega
  | [i,j] => simpa [U_two] using two run
  | _::_::_::_ => simp at h

theorem upper (run : Runs M d (some 0) [] [] ds) (hw : ds.length ≤ m) : ds.sum ≤ U n m :=
  (exact_upper run).trans (U_mono (NeZero.pos n) hw)

theorem rigid (hm : 3 ≤ m) (run : Runs M d (some 0) [] [] ds)
    (hw : ds.length ≤ m) (ht : ds.sum = U n m) :
    ds.length = m ∧ ds = ideal (n-1) 1 0 0 m ∧ BlankSkeleton M d := by
  have hl : ds.length = m := by
    by_contra ne
    have := U_strict (NeZero.pos n) hm (lt_of_le_of_ne hw ne)
    have := exact_upper run
    omega
  subst m
  have e := (many run hm).2 ht
  refine ⟨rfl,e,?_⟩
  have hn := NeZero.pos n
  have eq : ds.length = (ds.length-3)+3 := by omega
  rw [eq,ideal,ideal,zero_add,show n-1+1=n by omega] at e
  have hex : ∃ t ts, ds = (n-1)::(n+1)::t::ts := by
    cases hi : ds.length-3 with
    | zero => rw [hi,ideal] at e; exact ⟨_,_,e⟩
    | succ j => rw [hi,ideal] at e; exact ⟨_,_,e⟩
  obtain ⟨t,ts,h⟩ := hex
  rw [h] at run
  exact blank_shape M d run

theorem one_state {M : Tab 1 k} (run : Runs M d (some 0) [] [] ds) : ds.sum ≤ 1 := by
  match ds with
  | [] => exact Nat.zero_le _
  | [i] => exact exact_upper run
  | i::j::l =>
    obtain ⟨hp,hi,hc⟩ := turn run
    omega

theorem small {M : Tab n 2} (hn : n = 2 ∨ n = 3)
    (run : Runs M d (some 0) [] [] ds) (len : ds.length ≤ 3) : ds.sum ≤ 3*n := by
  by_contra bad
  have hl : ds.length = 3 := by
    by_contra ne
    have := upper run (show ds.length ≤ 2 by omega)
    rw [U_two] at this
    omega
  match ds with
  | [i,j,t] =>
    obtain ⟨pos,hi,hc⟩ := turn run
    have hb := budget M d
    have le := domination run (w := 0) (by simp)
    simp only [length_cons,length_nil,ideal,zero_add,forall₂_cons] at le
    simp only [sum_cons,sum_nil,add_zero] at bad
    apply no_small_shape hn _ run
    simp only [SmallShape,cons.injEq,and_true]
    omega
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

end Upper

theorem Achieves.bound (a : Achieves n k m T) : T ≤ U n m := by
  obtain ⟨M,d,ds,h,hw,rfl⟩ := a
  exact Upper.upper h hw

theorem bounded : BddAbove {t | Achieves n k m t} :=
  ⟨U n m,fun _ h => Achieves.bound h⟩

theorem S_attained (n k m : ℕ) [NeZero n] [NeZero k] : Achieves n k m (S n k m) := by
  apply Nat.sSup_mem _ bounded
  exact ⟨0,fun _ _ => none,true,[],.done rfl,Nat.zero_le _,rfl⟩

theorem Achieves.le_S (a : Achieves n k m T) : T ≤ S n k m := le_csSup bounded a

theorem main_upper (n k m : ℕ) [NeZero n] [NeZero k] : S n k m ≤ U n m :=
  (S_attained n k m).bound

theorem single (hk : 2 ≤ k) (hm : 1 ≤ m) : S 1 k m = 1 := by
  apply le_antisymm
  · obtain ⟨M,d,ds,h,_,ht⟩ := S_attained 1 k m
    rw [←ht]
    exact Upper.one_state h
  · obtain ⟨M,d,ds,h,hw,ht⟩ := lower_one (n := 1) hk
    exact Achieves.le_S ⟨M,d,ds,h,hw.trans hm,ht⟩

theorem two_exact (hk : 2 ≤ k) : S n k 2 = 2*n-1 := by
  exact le_antisymm (main_upper n k 2) (lower_two hk).le_S

theorem three_exact : S n 2 3 = if n = 1 then 1 else if n ≤ 3 then 3*n else 3*n+2 := by
  by_cases one : n = 1
  · subst n; exact single (by decide) (by decide)
  rw [ite_eq_right one]
  have hn := NeZero.pos n
  split
  · apply le_antisymm
    · obtain ⟨M,d,ds,h,hw,ht⟩ := S_attained n 2 3
      rw [←ht]
      exact Upper.small (by omega) h hw
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl
      · exact lower_three2.le_S
      · exact lower_three3.le_S
  · exact le_antisymm (main_upper n 2 3) (lower_three (by omega)).le_S

theorem four_exact : S n 2 4 = 6*n+3 ↔ 6 ≤ n ∧ Composite n := by
  have un := U_four n
  constructor
  · intro eq
    obtain ⟨M,d,ds,run,hw,ht⟩ := S_attained n 2 4
    have shape := (Upper.rigid (by decide) run hw (ht.trans (eq.trans un.symm))).2.1
    have hn := NeZero.pos n
    have id : ideal (n-1) 1 0 0 4 = [n-1,n+1,2*n+1,2*n+2] := by
      simp only [ideal,cons.injEq,and_true]
      omega
    rw [shape,id] at run
    exact four_shape M d run
  · rintro ⟨hn,hc⟩
    exact le_antisymm ((main_upper n 2 4).trans un.le) (lower_four hn hc).le_S

end Reversal
