module
public import Exact

/-! Reference statements, with proofs over the shared checked development. -/
@[expose] public section
namespace Reversal.L5.Verified

theorem simulation {n : ℕ} [NeZero n] (M : Tab n 2) (d : Bool)
    (ds : List ℕ) (run : Runs M d (some 0) [] [] ds) :
    (Simulation.program M).IsHalting ∧ (Simulation.program M).haltingNumber = ds.sum :=
  Simulation.blank run

theorem prime_value (p : ℕ) [NeZero p] (hp : p.Prime) (h : 5 ≤ p) : S p 2 4 = 6*p :=
  by exact prime h hp

theorem optimal_lengths (p : ℕ) [NeZero p] (hp : p.Prime) (h : 5 ≤ p) (ds : List ℕ) :
    (∃ (M : Tab p 2) (d : Bool), Runs M d (some 0) [] [] ds ∧
      ds.length ≤ 4 ∧ ds.sum = 6*p) ↔
    ds = [p-1,p,2*p,2*p+1] ∨ ds = [p-2,p+1,2*p,2*p+1] :=
  L5.prime_lengths h hp ds

theorem odd_tables (n : ℕ) [NeZero n] (h : 5 ≤ n) (ho : n % 2 = 1) :
    Runs (Machines.tableA n) true (some 0) [] [] [n-1,n,2*n,2*n+1] ∧
    Runs (Machines.tableB n) true (some 0) [] [] [n-2,n+1,2*n,2*n+1] :=
  ⟨Machines.runA (t := n/2) h (by omega), Machines.runB (t := n/2-1) h (by omega)⟩

theorem one_state : S 1 2 4 = 1 := single (by decide) (by decide)

theorem two_states : S 2 2 4 = 6 := by exact two

theorem three_states : S 3 2 4 = 14 := by exact three

theorem four_states : S 4 2 4 = 25 := by exact four

theorem four_exclusion (M : Tab 4 2) (d : Bool) (ds : List ℕ)
    (hr : Runs M d (some 0) [] [] ds) (hw : ds.length ≤ 4) :
    ds.sum ≠ 26 ∧ ds.sum ≠ 27 := by
  have h : ds.sum ≤ S 4 2 4 := Achieves.le_S ⟨M,d,ds,hr,hw,rfl⟩
  rw [four_states] at h
  omega

theorem composite_value (n : ℕ) [NeZero n] (h : 6 ≤ n) (hc : Composite n) :
    S n 2 4 = 6*n+3 :=
  four_exact.mpr ⟨h,hc⟩

theorem exact_four (n : ℕ) [NeZero n] :
    (∃ (M : Tab n 2) (d : Bool) (ds : List ℕ), Runs M d (some 0) [] [] ds ∧
      ds.length = 4 ∧ ds.sum = S n 2 4) ↔ 2 ≤ n :=
  L5.full_budget n

theorem all_positive (n : ℕ) [NeZero n] :
    S n 2 4 = if n = 1 then 1 else if n = 2 then 6 else if n = 3 then 14
      else if n = 4 then 25 else if n.Prime then 6*n else 6*n+3 :=
  by exact classification n

end Reversal.L5.Verified
