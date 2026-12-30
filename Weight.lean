module
public import Capacity
public import Spec

/-! Run-by-run comparison against the full width available in each sweep. -/
@[expose] public section
namespace Reversal.Upper
open List Finset
variable {n k : ℕ} [NeZero k] {M : Tab n k} {d : Bool}
  {q r : Option (Fin n)} {xs ys f b : List (Fin k)} {i j t w : ℕ} {ds : List ℕ}

theorem domination (run : Runs M d q f b ds) (hw : f.length + b.length ≤ w) :
    Forall₂ (· ≤ ·) ds (ideal (cap M d) (cap M (!d)) (spare M d) w ds.length) := by
  induction run generalizing w with
  | done => exact .nil
  | @more d q f b t ys r ds pos sw rest ih =>
    have ht := virgin sw (ends rest)
    have hy := (lengths sw).trans (read_len f t)
    cases ds with
    | nil =>
      simp only [isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at ht
      exact .cons (by omega : t ≤ w + spare M d) .nil
    | cons x l =>
      simp only [isEmpty_cons, Bool.not_false, ite_true] at ht
      have next := ih (w := w + cap M d + 1) (by
        simp only [length_cons,length_append,length_reverse,length_drop]
        omega)
      rw [spare_flip,Bool.not_not] at next
      exact .cons (by omega : t ≤ w + cap M d) next

theorem compare {xs ys : List ℕ} (h : Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum ∧ (xs.sum = ys.sum → xs = ys) := by
  induction h with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons h _ ih =>
    simp only [sum_cons, cons.injEq]
    exact ⟨by omega,fun e => ⟨by omega,ih.2 (by omega)⟩⟩

theorem turn (run : Runs M d q [] [] (i::j::ds)) :
    0 < i ∧ i ≤ cap M d ∧ cap M d < n := by
  cases run with
  | @more _ _ _ _ _ ys r _ pos sw rest =>
    have hh := virgin sw (ends rest)
    simp only [length_nil, isEmpty_cons,Bool.not_false,ite_true,zero_add] at hh
    obtain ⟨y,u,hu⟩ := first rest
    cases r with
    | none => cases hu
    | some p =>
      have e : M p 0 = some (!d,y,u) := by simpa [headAt] using hu
      have hc := card_le_univ (insert p (pool M d))
      rw [card_insert_of_notMem (apart e), Fintype.card_fin] at hc
      exact ⟨pos,hh,hc⟩

theorem all_continue {p : Fin n} {u : Fin n} {y : Fin k}
    (a : M p 0 = some (!d,y,some u)) (c : cap M d + 1 = n) :
    ∀ x, ∃ d' y' u', M x 0 = some (d',y',some u') := by
  have un := eq_univ_of_card (insert p (pool M d)) (by
    rw [card_insert_of_notMem (apart a), Fintype.card_fin]
    exact c)
  intro x
  have hx : x ∈ insert p (pool M d) := by rw [un]; exact mem_univ x
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨_,_,_,a⟩
  · obtain ⟨_,_,h⟩ := pool_go hx
    exact ⟨_,_,_,h⟩

theorem live (sw : Sweep M d q (xs ++ [0]) ys r)
    (a : ∀ x, ∃ d' y' u', M x 0 = some (d',y',some u')) :
    ¬Stopped M r 0 := by
  induction xs generalizing q ys with
  | cons x xs ih =>
    cases sw with
    | cons _ g => exact ih g
  | nil =>
    cases sw with
    | @cons p _ _ _ _ _ _ h g =>
      cases g
      obtain ⟨_,_,u,e⟩ := a p
      rw [e] at h
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      rw [← h.2.2]
      obtain ⟨_,_,_,e'⟩ := a u
      simp [Stopped,e']

omit [NeZero k] in
theorem none_empty (h : Sweep M d none xs ys r) : xs = [] := by cases h; rfl

theorem two (run : Runs M d q [] [] [i,j]) : i+j ≤ 2*n-1 := by
  obtain ⟨pos,hi,hc⟩ := turn run
  have hb := budget M d
  have hu := (compare (domination run (w := 0) (by simp))).1
  simp only [length_cons,length_nil,ideal,zero_add,sum_cons,sum_nil,add_zero] at hu
  by_contra bad
  have ci : cap M d + 1 = n := by omega
  cases run with
  | @more _ _ _ _ _ ys r _ _ sw rest =>
    have ly := (lengths sw).trans (read_len [] i)
    have hv := (compare (domination rest (w := i+1) (by simp [ly]))).1
    simp only [length_cons,length_nil,ideal,spare_flip,sum_cons,sum_nil,add_zero] at hv
    have ej : j = i+2 := by omega
    cases rest with
    | @more _ _ _ _ _ zs u _ _ sg stop =>
      have ex := ends stop
      simp only [headAt, drop_nil,headD_nil,append_nil] at sg ex
      have fs : ((0 : Fin k) :: ys.reverse).length = i+1 := by simp [ly]
      rw [drop_eq_nil_of_le (by omega : ((0 : Fin k) :: ys.reverse).length ≤ j)] at ex
      rw [readCells,take_of_length_le (by omega),
        show j-((0 : Fin k) :: ys.reverse).length=1 by omega] at sg
      have a : ∀ x, ∃ d' y' u', M x 0 = some (d',y',some u') := by
        cases sg with
        | @cons _ _ _ next _ _ _ h g =>
          cases next with
          | none =>
            have ne : ys.reverse ++ replicate 1 (0 : Fin k) ≠ [] := by simp
            exact (ne (none_empty g)).elim
          | some => exact all_continue h ci
      exact live (xs := 0 :: ys.reverse) sg a ex

end Reversal.Upper
