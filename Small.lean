module

public import Model

/-!
# Eliminating the two- and three-state near-extremal words

This is a finite search on the *fixed direction word* of a run. It binds
each transition on first use. The state numbers are never normalized.
An unused transition in the last position may always issue a moving halt.
If the last transition is already bound, a halt is still possible on arrival
at a fresh slot. This accounts for immediate stops as well.
-/

@[expose] public section
namespace Reversal

def SmallShape (n : ℕ) (ds : List ℕ) : Prop :=
  ds = [n-1,n+1,n+1] ∨ ds = [n-1,n+1,n+2] ∨ ds = [n-1,n,n+2] ∨
    (n = 3 ∧ ds = [1,4,5])

namespace Tiny

variable {n : ℕ}

abbrev Bit := Fin 2

structure Cells where
  x : Bit
  left : List Bit
  right : List Bit

def face (d : Bool) (f b : List Bit) : Cells :=
  if d then ⟨headAt f 0, b, f.tail⟩ else ⟨headAt f 0, f.tail, b⟩

def move (c : Cells) (d : Bool) (y : Bit) : Cells :=
  if d then ⟨c.right.headD 0, y :: c.left, c.right.tail⟩
  else ⟨c.left.headD 0, c.left.tail, y :: c.right⟩

theorem move_face (d : Bool) (f b : List Bit) (y : Bit) :
    move (face d f b) d y = face d f.tail (y :: b) := by cases d <;> rfl

theorem face_x (d : Bool) (f b : List Bit) :
    (face d f b).x = headAt f 0 := by cases d <;> rfl

theorem turn_face (d : Bool) (f b : List Bit) (t : ℕ) :
    face d (f.drop t) b = face (!d) (headAt f t :: b) (f.drop (t+1)) := by
  have drop : f.drop (t+1) = (f.drop t).tail := by
    rw [← List.drop_drop, List.drop_one]
  rw [drop]
  cases d <;> rfl

/-- Directions and the two tape sides are relative to the first direction `a`. -/
inductive Walk (M : Tab n 2) (a : Bool) : Option (Fin n) → Cells → List Bool → Prop where
  | done {q c} (stop : Stopped M q c.x) : Walk M a q c []
  | cons {q c d y r w} (h : M q c.x = some (d,y,r))
      (tail : Walk M a r (move c (d == a) y) w) :
      Walk M a (some q) c ((d == a) :: w)

def word : Bool → List ℕ → List Bool
  | _, [] => []
  | d, t :: ts => List.replicate t d ++ word (!d) ts

theorem prepend {M : Tab n 2} {d a : Bool} {q r : Option (Fin n)}
    {f ys b : List Bit} {t : ℕ} {w : List Bool}
    (sw : Sweep M d q (readCells f t) ys r)
    (tail : Walk M a r (face (d == a) (f.drop t) (ys.reverse ++ b)) w) :
    Walk M a q (face (d == a) f b) (List.replicate t (d == a) ++ w) := by
  induction t generalizing f b q ys with
  | zero =>
    rw [show readCells f 0 = [] by simp [readCells]] at sw
    cases sw
    exact tail
  | succ t ih =>
    have read : readCells f (t+1) = headAt f 0 :: readCells f.tail t := by
      cases f <;> simp [readCells, headAt, List.replicate_succ]
    rw [read] at sw
    cases sw with
    | cons h sw =>
      rw [List.replicate_succ, List.cons_append]
      refine Walk.cons (by rw [face_x]; exact h) ?_
      rw [move_face]
      apply ih sw
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
        ← List.drop_one, List.drop_drop, Nat.add_comm 1] using tail

theorem walk {M : Tab n 2} {d : Bool} {q : Option (Fin n)}
    {f b : List Bit} {ds : List ℕ} (a : Bool) (run : Runs M d q f b ds) :
    Walk M a q (face (d == a) f b) (word (d == a) ds) := by
  induction run with
  | done stop => exact .done (by rw [face_x]; exact stop)
  | @more d q f b t ys r ds pos sw rest ih =>
    rw [word]
    apply prepend sw
    rw [turn_face, show (!(d == a)) = ((!d) == a) by cases a <;> cases d <;> rfl]
    exact ih

abbrev Dict (n : ℕ) := Fin n → Bit → Option (Bool × Bit × Fin n)

def put (D : Dict n) (q : Fin n) (x : Bit) (d : Bool) (y : Bit) (r : Fin n) : Dict n :=
  fun i j => if i == q && j == x then some (d, y, r) else D i j

def fits (M : Tab n 2) (a : Bool) (D : Dict n) : Prop :=
  ∀ q x d y r, D q x = some (d,y,r) →
    ∃ e, M q x = some (e,y,some r) ∧ (e == a) = d

def possible : List Bool → Fin n → Cells → Dict n → Bool
  | [], q, c, D => (D q c.x).isNone
  | d :: w, q, c, D =>
    match D q c.x with
    | some (e,y,r) => (e == d) && possible w r (move c d y) D
    | none => w.isEmpty || (List.finRange n).any fun r =>
        ([0,1] : List Bit).any fun y => possible w r (move c d y) (put D q c.x d y r)

def remains (w : List Bool) (q : Option (Fin n)) (c : Cells) (D : Dict n) : Bool :=
  match q with
  | none => w.isEmpty
  | some i => possible w i c D

theorem fits_put {M : Tab n 2} {a d : Bool} {D : Dict n} {q r : Fin n} {x y : Bit}
    (f : fits M a D) (h : M q x = some (d,y,some r)) :
    fits M a (put D q x (d == a) y r) := by
  intro i j e z u H
  unfold put at H
  split at H
  · next test =>
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    rcases test with ⟨rfl, rfl⟩
    cases H
    exact ⟨d,h,rfl⟩
  · exact f _ _ _ _ _ H

theorem sound {M : Tab n 2} {a : Bool} {q : Option (Fin n)} {c : Cells}
    {w : List Bool} {D : Dict n}
    (run : Walk M a q c w) (f : fits M a D) : remains w q c D = true := by
  induction run generalizing D with
  | @done q c stop =>
    cases q with
    | none => rfl
    | some i =>
      change M i c.x = none at stop
      rw [remains, possible]
      cases h : D i c.x with
      | none => rfl
      | some v =>
        rcases v with ⟨e,y,r⟩
        obtain ⟨d, hd, _⟩ := f _ _ _ _ _ h
        rw [stop] at hd
        contradiction
  | @cons q c d y r w h tail ih =>
    rw [remains, possible]
    cases hd : D q c.x with
    | some v =>
      rcases v with ⟨e,z,u⟩
      obtain ⟨g, hg, rfl⟩ := f _ _ _ _ _ hd
      rw [h] at hg
      cases hg
      simpa only [remains, beq_self_eq_true, Bool.true_and] using ih f
    | none =>
      cases r with
      | none => cases tail; rfl
      | some u =>
        apply Bool.or_eq_true_iff.mpr
        right
        apply List.any_eq_true.mpr
        refine ⟨u, List.mem_finRange _, List.any_eq_true.mpr ⟨y, ?_, ih (fits_put f h)⟩⟩
        exact (by decide : ∀ z : Bit, z ∈ ([0,1] : List Bit)) y

def starts (n : ℕ) [NeZero n] (ds : List ℕ) : Bool :=
  possible (word true ds) (0 : Fin n) ⟨0,[],[]⟩ (fun _ _ => none)

theorem starts_true [NeZero n] {M : Tab n 2} {d : Bool} {ds : List ℕ}
    (run : Runs M d (some 0) [] [] ds) : starts n ds = true := by
  have h := walk d run
  rw [beq_self_eq_true] at h
  exact sound h (D := fun _ _ => none) (by intro q x d y r h; contradiction)

set_option maxHeartbeats 3000000

theorem two₁ : starts 2 [1,3,3] = false := by decide +kernel
theorem two₂ : starts 2 [1,3,4] = false := by decide +kernel
theorem two₃ : starts 2 [1,2,4] = false := by decide +kernel
theorem three₁ : starts 3 [2,4,4] = false := by decide +kernel
theorem three₂ : starts 3 [2,4,5] = false := by decide +kernel
theorem three₃ : starts 3 [2,3,5] = false := by decide +kernel
theorem three₄ : starts 3 [1,4,5] = false := by decide +kernel

end Tiny

theorem no_small_shape {n : ℕ} [NeZero n] {M : Tab n 2} {d : Bool} {ds : List ℕ}
    (hn : n = 2 ∨ n = 3) (h : SmallShape n ds)
    (run : Runs M d (some 0) [] [] ds) : False := by
  have live := Tiny.starts_true run
  have dead : Tiny.starts n ds = false := by
    rcases hn with rfl | rfl
    · rcases h with rfl | rfl | rfl | ⟨bad, _⟩
      · exact Tiny.two₁
      · exact Tiny.two₂
      · exact Tiny.two₃
      · contradiction
    · rcases h with rfl | rfl | rfl | ⟨_, rfl⟩
      · exact Tiny.three₁
      · exact Tiny.three₂
      · exact Tiny.three₃
      · exact Tiny.three₄
  rw [dead] at live
  contradiction

end Reversal
