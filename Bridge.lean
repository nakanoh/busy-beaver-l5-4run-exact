module

public import Model
public import Upstream
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Basic

/-!
# Sweeps, the step semantics and the Busy Beaver maximum

A sweep with forward word `f` reads its initial segment padded with blanks.
The reverse of the written word becomes the new part of the backward word.
The forward and backward words are interpreted using Mathlib's actual tape.

The lemmas on iteration and the minimum halting time below are adapted from
FormalConjecturesForMathlib/Computability/TuringMachine/BusyBeavers.lean,
copyright 2025 The Formal Conjectures Authors, Apache-2.0.
-/

@[expose] public section

open Turing Turing.BusyBeaver

namespace Turing.BusyBeaver.Machine

variable {Γ Λ : Type*} [Inhabited Λ] [Inhabited Γ]

@[simp]
lemma multiStep_zero (M : Machine Γ Λ) (config : Cfg Γ Λ) : M.multiStep config 0 = some config :=
  rfl

@[simp]
lemma multiStep_one (M : Machine Γ Λ) (config : Cfg Γ Λ) : M.multiStep config 1 = M.step config :=
  rfl

@[simp]
lemma multiStep_succ (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) :
    M.multiStep config (n + 1) = Option.bind (M.multiStep config n) M.step := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

@[simp]
lemma multiStep_eq_none_mono {M : Machine Γ Λ} {config : Cfg Γ Λ} {m n : ℕ}
    (H : M.multiStep config n = none) (hnm : n ≤ m) :
    M.multiStep config m = none := by
  induction hnm with
  | refl => exact H
  | @step m hnm H =>
    rw [multiStep_succ, H]
    rfl

variable (M : Machine Γ Λ)

theorem haltingNumber_def (n : ℕ) (hn : ∃ a, M.multiStep (init []) n = some a)
    (ha' : M.multiStep (init []) (n + 1) = none) :
    M.haltingNumber = n := by
  refine IsGLB.sInf_eq (IsLeast.isGLB ⟨⟨n, by rwa [HaltsAfter], rfl⟩, ?_⟩)
  rintro m ⟨k, hk, rfl⟩
  by_contra! hkn
  have hkn : k < n := by exact_mod_cast hkn
  have hnone := multiStep_eq_none_mono hk (Nat.succ_le_of_lt hkn)
  obtain ⟨c, hc⟩ := hn
  simp [hc] at hnone

theorem multi_add {s s' : Cfg Γ Λ} {t : ℕ} (h : M.multiStep s t = some s') (u : ℕ) :
    M.multiStep s (t + u) = M.multiStep s' u := by
  rw [Nat.add_comm, multiStep, Function.iterate_add_apply]
  change (Option.bind · M.step)^[u] (M.multiStep s t) = _
  rw [h]
  rfl

theorem reaches_of_multi {s s' : Cfg Γ Λ} {t : ℕ} (h : M.multiStep s t = some s') :
    StateTransition.Reaches M.step s s' := by
  induction t generalizing s' with
  | zero =>
    cases Option.some.inj h
    exact .refl
  | succ t ih =>
    rw [multiStep_succ] at h
    cases he : M.multiStep s t with
    | none => simp [he] at h
    | some c =>
      rw [he, Option.bind_some] at h
      exact (ih he).tail h

theorem halted_of_multi {s : Cfg Γ Λ} {t : ℕ}
    (h : M.multiStep (init []) t = some s) (stop : M.step s = none) : M.IsHalting := by
  constructor
  change (StateTransition.eval M.step (init [])).Dom
  exact Part.dom_iff_mem.mpr ⟨s, StateTransition.mem_eval.mpr ⟨M.reaches_of_multi h, stop⟩⟩

end Turing.BusyBeaver.Machine

namespace Reversal
namespace Simulation

variable {n k : ℕ} [NeZero n] [NeZero k]

def motion (d : Bool) : Dir := if d then .right else .left

def program (M : Tab n k) : Machine (Fin k) (Fin n) :=
  fun q x => (M q x).map fun (d, y, r) => (r, Stmt.write y (motion d))

omit [NeZero k] in
theorem program_surjective : Function.Surjective (program (n := n) (k := k)) := by
  intro P
  refine ⟨fun q x => (P q x).map fun (r, a) =>
    (decide (a.dir = Dir.right), a.symbol, r), ?_⟩
  funext q x
  simp only [program]
  cases P q x with
  | none => rfl
  | some val =>
    rcases val with ⟨r, y, d⟩
    cases d <;> rfl

def tape (d : Bool) (f b : List (Fin k)) : Tape (Fin k) :=
  if d then ⟨headAt f 0, ListBlank.mk b, ListBlank.mk f.tail⟩
  else ⟨headAt f 0, ListBlank.mk f.tail, ListBlank.mk b⟩

theorem tape_head (d : Bool) (f b : List (Fin k)) :
    (tape d f b).head = headAt f 0 := by cases d <;> rfl

theorem advance (d : Bool) (f b : List (Fin k)) (y : Fin k) :
    ((tape d f b).write y).move (motion d) = tape d f.tail (y :: b) := by
  cases f with
  | nil => cases d <;> rfl
  | cons x xs => cases xs <;> cases d <;> rfl

theorem turn (d : Bool) (f b : List (Fin k)) (t : ℕ) :
    tape d (f.drop t) b = tape (!d) (headAt f t :: b) (f.drop (t+1)) := by
  have drop : f.drop (t+1) = (f.drop t).tail := by
    rw [← List.drop_drop, List.drop_one]
  rw [drop]
  cases d <;> rfl

theorem read_succ (f : List (Fin k)) (t : ℕ) :
    readCells f (t+1) = headAt f 0 :: readCells f.tail t := by
  cases f <;> simp [readCells, headAt, List.replicate_succ]

theorem first {M : Tab n k} {d : Bool} {f : List (Fin k)}
    {q : Fin n} {y : Fin k} {r : Option (Fin n)}
    (h : M q (headAt f 0) = some (d, y, r)) (b : List (Fin k)) :
    (program M).multiStep ⟨some q, tape d f b⟩ 1 =
    some ⟨r, tape d f.tail (y :: b)⟩ := by
  rw [Machine.multiStep_one, Machine.step, tape_head, program, h]
  simp only [Option.map_some, advance]

theorem sweep {M : Tab n k} {d : Bool} {q r : Option (Fin n)}
    {f ys : List (Fin k)} {t : ℕ}
    (sw : Sweep M d q (readCells f t) ys r) (b : List (Fin k)) :
    (program M).multiStep ⟨q, tape d f b⟩ t =
    some ⟨r, tape d (f.drop t) (ys.reverse ++ b)⟩ := by
  induction t generalizing f b q ys with
  | zero =>
    rw [show readCells f 0 = [] by simp [readCells]] at sw
    cases sw
    rfl
  | succ t ih =>
    rw [read_succ] at sw
    cases sw with
    | cons h sw =>
      rw [Nat.add_comm t 1, Machine.multi_add _ (first h b)]
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
        ← List.drop_one, List.drop_drop] using ih sw (_ :: b)

theorem stop_step {M : Tab n k} {d : Bool} {q : Option (Fin n)}
    {f b : List (Fin k)} (stop : Stopped M q (headAt f 0)) :
    (program M).step ⟨q, tape d f b⟩ = none := by
  cases q with
  | none => rfl
  | some q =>
    change M q (headAt f 0) = none at stop
    rw [Machine.step, tape_head, program, stop]
    rfl

theorem runs {M : Tab n k} {d : Bool} {q : Option (Fin n)}
    {f b : List (Fin k)} {ds : List ℕ} (exec : Runs M d q f b ds) :
    ∃ c, (program M).multiStep ⟨q, tape d f b⟩ ds.sum = some c ∧
      (program M).step c = none := by
  induction exec with
  | done stop => exact ⟨_, rfl, stop_step stop⟩
  | more pos sw rest ih =>
    rw [List.sum_cons, Machine.multi_add _ (sweep sw _), turn]
    exact ih

theorem blank {M : Tab n k} {d : Bool} {ds : List ℕ}
    (exec : Runs M d (some 0) [] [] ds) :
    (program M).IsHalting ∧ (program M).haltingNumber = ds.sum := by
  obtain ⟨c, hc, stop⟩ := runs exec
  have init_eq : (⟨some 0, tape d [] []⟩ : Cfg (Fin k) (Fin n)) = Machine.init [] := by
    cases d <;> rfl
  rw [init_eq] at hc
  refine ⟨Machine.halted_of_multi _ hc stop, Machine.haltingNumber_def _ _ ⟨c,hc⟩ ?_⟩
  rw [Machine.multiStep_succ, hc, Option.bind_some, stop]

end Simulation

namespace Relabel

variable {Γ Λ A Q : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited A] [Inhabited Q]

def renameProgram (M : Machine Γ Λ) (e : Γ ≃ A) (p : Λ ≃ Q) : Machine A Q :=
  fun q a => (M (p.symm q) (e.symm a)).map fun (r, s) => (r.map p, Stmt.write (e s.symbol) s.dir)

def renameCfg (e : Γ ≃ A) (p : Λ ≃ Q) (blank : e default = default)
    (c : Cfg Γ Λ) : Cfg A Q :=
  ⟨c.q.map p, c.tape.map ⟨e, blank⟩⟩

theorem step (M : Machine Γ Λ) (e : Γ ≃ A) (p : Λ ≃ Q) (blank : e default = default)
    (c : Cfg Γ Λ) :
    (renameProgram M e p).step (renameCfg e p blank c) =
      (M.step c).map (renameCfg e p blank) := by
  rcases c with ⟨_ | q, t⟩
  · rfl
  · simp only [renameCfg, Option.map_some, Machine.step, renameProgram, Equiv.symm_apply_apply,
      Tape.map_fst]
    cases M q t.head with
    | none => rfl
    | some val =>
      rcases val with ⟨r, y, d⟩
      simp only [Option.map_some, renameCfg, Tape.map_move, Tape.map_write]

theorem iter (M : Machine Γ Λ) (e : Γ ≃ A) (p : Λ ≃ Q) (blank : e default = default)
    (start : p default = default) (t : ℕ) :
    (renameProgram M e p).multiStep (Machine.init []) t =
      (M.multiStep (Machine.init []) t).map (renameCfg e p blank) := by
  induction t with
  | zero =>
    simp only [Machine.multiStep_zero, Option.map_some, renameCfg, Machine.init, start,
      Tape.map_mk₁, List.map_nil]
  | succ t ih =>
    rw [Machine.multiStep_succ, ih, Machine.multiStep_succ]
    cases M.multiStep (Machine.init []) t with
    | none => rfl
    | some c => exact step M e p blank c

theorem number (M : Machine Γ Λ) (e : Γ ≃ A) (p : Λ ≃ Q)
    (blank : e default = default) (start : p default = default) :
    (renameProgram M e p).haltingNumber = M.haltingNumber := by
  have same (t : ℕ) :
      (renameProgram M e p).HaltsAfter (Machine.init []) t ↔ M.HaltsAfter (Machine.init []) t := by
    rw [Machine.HaltsAfter, Machine.HaltsAfter, iter M e p blank start, Option.map_eq_none_iff]
  simp only [Machine.haltingNumber, same]

theorem pointed (α : Type) [Inhabited α] [Fintype α] {n : ℕ} [NeZero n]
    (h : Fintype.card α = n) : ∃ e : α ≃ Fin n, e default = default := by
  let e := Fintype.equivFinOfCardEq h
  exact ⟨e.trans (Equiv.swap (e default) default), Equiv.swap_apply_left _ _⟩

end Relabel

open Simulation

/-- The unrestricted candidate set is bounded, even though candidates may
use arbitrary finite types and initial values. -/
theorem BB_bounded (n : ℕ) [NeZero n] :
    BddAbove {N : ℕ | ∃ C : BusyBeaver.Candidate n, C.M.haltingNumber = N} := by
  classical
  have : Finite (Machine (Fin 2) (Fin n)) := Finite.of_surjective _ program_surjective
  apply Set.Finite.bddAbove
  apply (Set.finite_range (fun P : Machine (Fin 2) (Fin n) => P.haltingNumber.toNat)).subset
  rintro N ⟨C, h⟩
  obtain ⟨e, he⟩ := Relabel.pointed C.Γ C.Γ_card
  obtain ⟨p, hp⟩ := Relabel.pointed C.Λ C.Λ_card
  exact ⟨Relabel.renameProgram C.M e p, by
    simp only [Relabel.number C.M e p he hp, h, ENat.toNat_natCast]⟩

theorem Achieves.le_BB {n m t : ℕ} [NeZero n] (a : Achieves n 2 m t) :
    t ≤ BusyBeaver.BB n := by
  obtain ⟨M, d, ds, run, _, rfl⟩ := a
  obtain ⟨halt, number⟩ := blank run
  exact le_csSup (BB_bounded n) ⟨⟨Fin 2, Fin n, inferInstance, Fintype.card_fin _,
    inferInstance, inferInstance, Fintype.card_fin _, inferInstance, program M, halt⟩, number⟩

/-- Binary, blank-start, direction-restricted executions form a subclass of
the original Busy Beaver candidates. The final move into the halting state counts. -/
theorem S_le_BB (n m : ℕ) [NeZero n] : S n 2 m ≤ BusyBeaver.BB n := by
  apply csSup_le
  · exact ⟨0, (fun _ _ => none), true, [], .done rfl, Nat.zero_le _, rfl⟩
  · exact fun _ a => Achieves.le_BB a

end Reversal
