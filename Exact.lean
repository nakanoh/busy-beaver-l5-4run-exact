module

public import Obstruction
public import Near
public import OddMachines
public import Tiny
public import Four
public import Bridge
public import Mathlib.Data.Nat.Prime.Basic

/-! Exact shift counts under a four-run budget, including both initial directions. -/

@[expose] public section
namespace Reversal.L5
open List
variable {n : ℕ} [NeZero n]

theorem four : S 4 2 4 = 25 := by
  apply le_antisymm _ four_lower
  obtain ⟨M,d,ds,run,hw,ht⟩ := S_attained 4 2 4
  rw [← ht]
  by_contra bad
  rcases near (by decide) run hw (by omega) with rfl | rfl | ⟨i,j,rfl,hi,hii,hj⟩
  · exact bad (by decide)
  · exact bad (by decide)
  · simp only [sum_cons,sum_nil,add_zero] at bad
    have eq : i = 9 := by omega
    subst i
    exact four_exclude (by omega : j = 9 ∨ j = 10) run

theorem prime_rigidity (hn : 5 ≤ n) (hp : Nat.Prime n) {M : Tab n 2} {d : Bool}
    {ds : List ℕ} (run : Runs M d (some 0) [] [] ds) (hw : ds.length ≤ 4)
    (ht : 6*n ≤ ds.sum) :
    ds = [n-1,n,2*n,2*n+1] ∨ ds = [n-2,n+1,2*n,2*n+1] := by
  rcases near (by omega) run hw ht with h | h | ⟨i,j,rfl,hi,_,_⟩
  · exact .inl h
  · exact .inr h
  · obtain ⟨c,hc,lt,dvd⟩ := obstruction (by omega) hi run
    exact (Nat.not_prime_of_dvd_of_lt dvd hc lt hp).elim

theorem odd_bound (hn : 5 ≤ n) (ho : n % 2 = 1) : 6*n ≤ S n 2 4 := by
  obtain ⟨M,h⟩ := (odd_machines hn ho).1
  exact Achieves.le_S ⟨M,true,_,h,by simp,by simp; omega⟩

theorem prime (hn : 5 ≤ n) (hp : Nat.Prime n) : S n 2 4 = 6*n := by
  have lb := odd_bound hn (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨M,d,ds,run,hw,ht⟩ := S_attained n 2 4
  rw [← ht] at lb ⊢
  rcases prime_rigidity hn hp run hw lb with rfl | rfl <;> simp <;> omega

theorem prime_lengths (hn : 5 ≤ n) (hp : Nat.Prime n) (ds : List ℕ) :
    (∃ (M : Tab n 2) (d : Bool), Runs M d (some 0) [] [] ds ∧
      ds.length ≤ 4 ∧ ds.sum = 6*n) ↔
    ds = [n-1,n,2*n,2*n+1] ∨ ds = [n-2,n+1,2*n,2*n+1] := by
  constructor
  · rintro ⟨M,d,h,hw,ht⟩
    exact prime_rigidity hn hp h hw ht.ge
  · obtain ⟨⟨A,ha⟩,⟨B,hb⟩⟩ := odd_machines hn (hp.eq_two_or_odd.resolve_left (by omega))
    rintro (rfl | rfl)
    · exact ⟨A,true,ha,by simp,by simp; omega⟩
    · exact ⟨B,true,hb,by simp,by simp; omega⟩

theorem composite (hn : 6 ≤ n) (hc : Composite n) : S n 2 4 = 6*n+3 :=
  four_exact.mpr ⟨hn,hc⟩

theorem classification (n : ℕ) [NeZero n] :
    S n 2 4 = if n = 1 then 1 else if n = 2 then 6 else if n = 3 then 14
      else if n = 4 then 25 else if n.Prime then 6*n else 6*n+3 := by
  have hn := NeZero.pos n
  split
  · subst n; exact single (by decide) (by decide)
  split
  · subst n; exact two
  split
  · subst n; exact three
  split
  · subst n; exact four
  split
  next hp => exact prime (by omega) hp
  next hp =>
    have h5 : n ≠ 5 := by rintro rfl; exact hp (by decide)
    obtain ⟨c,dvd,hc,lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    exact composite (by omega) ⟨c,hc,lt,dvd⟩

/-- For one state the first turn is impossible. With at least two states
the optimum has an execution using the entire run budget. -/
theorem full_budget (n : ℕ) [NeZero n] :
    (∃ (M : Tab n 2) (d : Bool) (ds : List ℕ),
      Runs M d (some 0) [] [] ds ∧ ds.length = 4 ∧ ds.sum = S n 2 4) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨M,d,ds,run,hw,_⟩
    match ds with
    | i::j::ds =>
      obtain ⟨_,_,_⟩ := Upper.turn run
      omega
    | [] | [_] => simp at hw
  · intro hn
    by_cases h : n = 2
    · subst n
      exact ⟨_,_,_,runTwo,rfl,two.symm⟩
    obtain ⟨M,d,ds,run,hw,ht⟩ := S_attained n 2 4
    refine ⟨M,d,ds,run,?_,ht⟩
    by_contra bad
    have ub := Upper.upper run (show ds.length ≤ 3 by omega)
    rw [U_three] at ub
    rw [classification] at ht
    repeat' first | omega | split at ht

end Reversal.L5
