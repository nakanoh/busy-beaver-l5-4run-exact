module
public import Model

/-!
On virgin tape the distance and kind of first exit are unique.
This separates chains that turn from those that halt.
-/

@[expose] public section
namespace Reversal.Upper
open List Finset
variable {n k : ℕ} [NeZero k] {M : Tab n k} {d z : Bool}
  {q r : Option (Fin n)} {xs ys f b : List (Fin k)} {i t : ℕ} {ds : List ℕ}

def Moves (M : Tab n k) (d : Bool) (q : Option (Fin n)) (x : Fin k) : Prop :=
  ∃ y r, q.bind (fun p => M p x) = some (d,y,r)

def Exit (M : Tab n k) (d z : Bool) (q : Option (Fin n)) (x : Fin k) : Prop :=
  if z then Moves M (!d) q x else Stopped M q x

inductive Chain (M : Tab n k) (d z : Bool) : Option (Fin n) → ℕ → Prop
  | finish {q : _} (h : Exit M d z q 0) : Chain M d z q 0
  | go {p : Fin n} {y : Fin k} {r : Option (Fin n)} {t : ℕ}
      (h : M p 0 = some (d,y,r)) (g : Chain M d z r t) : Chain M d z (some p) (t+1)

theorem clash {p : Fin n} {y} (h : M p 0 = some (d,y,r)) (e : Exit M d z (some p) 0) :
    False := by
  cases z <;> simp [Exit, Moves, Stopped, h] at e

theorem unique {z' : Bool} (h : Chain M d z q i) (g : Chain M d z' q t) :
    i = t ∧ z = z' := by
  induction h generalizing t with
  | finish h =>
    cases g with
    | finish g =>
      cases z <;> cases z' <;> simp only [Exit, Moves, Stopped, Bool.false_eq_true, ite_false, ite_true] at * <;> grind
    | go a _ => exact (clash a h).elim
  | go h _ ih =>
    cases g with
    | finish a => exact (clash h a).elim
    | go a b =>
      rw [h] at a
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at a
      obtain ⟨rfl,rfl⟩ := a
      obtain ⟨rfl, rfl⟩ := ih b
      exact ⟨rfl, rfl⟩

theorem collection (h : Chain M d z q t) :
    ∃ s : Finset (Fin n), s.card = t ∧
      ∀ p ∈ s, ∃ j, j < t ∧ Chain M d z (some p) (j+1) := by
  induction h with
  | finish => exact ⟨∅, rfl, by simp⟩
  | @go p y r t h g ih =>
    obtain ⟨s, hs, hp⟩ := ih
    have a := Chain.go h g
    have hn : p ∉ s := by
      intro hh
      obtain ⟨j, hj, hg⟩ := hp p hh
      have := (unique a hg).1
      omega
    refine ⟨insert p s, by rw [card_insert_of_notMem hn, hs], ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨t, Nat.lt_succ_self _, a⟩
    · obtain ⟨j,hj,hg⟩ := hp x hx
      exact ⟨j, by omega, hg⟩

noncomputable def pool (M : Tab n k) (d : Bool) : Finset (Fin n) := by
  classical
  exact univ.filter fun p => ∃ j, Chain M d true (some p) (j+1)

theorem mem_pool {p : Fin n} : p ∈ pool M d ↔ ∃ j, Chain M d true (some p) (j+1) := by
  classical
  simp [pool]

theorem pool_go {p : Fin n} (a : p ∈ pool M d) :
    ∃ y r, M p 0 = some (d,y,some r) := by
  obtain ⟨j,h⟩ := mem_pool.mp a
  cases h with
  | @go _ y r t h g =>
    cases r with
    | some u => exact ⟨_,_,h⟩
    | none =>
      cases g with
      | finish e => simp [Exit, Moves] at e

theorem apart {p : Fin n} {y} (a : M p 0 = some (!d,y,r)) : p ∉ pool M d := by
  intro h
  obtain ⟨u,v,hv⟩ := pool_go h
  simp [hv] at a

theorem separated (M : Tab n k) (d : Bool) : Disjoint (pool M d) (pool M (!d)) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨_,_,h⟩ := pool_go hq
  exact apart h hp

noncomputable def cap (M : Tab n k) (d : Bool) := (pool M d).card
noncomputable def spare (M : Tab n k) (d : Bool) := n - (cap M d + cap M (!d))

theorem budget (M : Tab n k) (d : Bool) : cap M d + cap M (!d) + spare M d = n := by
  have h := card_le_univ (pool M d ∪ pool M (!d))
  rw [card_union_of_disjoint (separated M d), Fintype.card_fin] at h
  exact Nat.add_sub_of_le h

@[simp] theorem spare_flip (M : Tab n k) (d : Bool) : spare M (!d) = spare M d := by
  simp [spare,Nat.add_comm]

theorem chain_bound (h : Chain M d z q t) :
    t ≤ if z then cap M d else spare M d := by
  obtain ⟨s,hs,hp⟩ := collection h
  cases z
  · have dis : Disjoint (pool M d ∪ pool M (!d)) s := by
      refine Finset.disjoint_left.mpr ?_
      intro p ha hb
      obtain ⟨j,_,g⟩ := hp p hb
      rcases mem_union.mp ha with a | a
      · obtain ⟨_,l⟩ := mem_pool.mp a
        cases (unique g l).2
      · cases g with
        | go h _ =>
          obtain ⟨u,v,hv⟩ := pool_go a
          simp [hv] at h
    have h := card_le_univ ((pool M d ∪ pool M (!d)) ∪ s)
    rw [card_union_of_disjoint dis, card_union_of_disjoint (separated M d), hs,
        Fintype.card_fin] at h
    simp only [Bool.false_eq_true, ite_false, spare, cap]
    omega
  · have sub : s ⊆ pool M d := by
      intro p ha
      obtain ⟨j,_,g⟩ := hp p ha
      exact mem_pool.mpr ⟨j,g⟩
    exact hs ▸ card_le_card sub

theorem read_len (f : List (Fin k)) (t : ℕ) : (readCells f t).length = t := by
  simp only [readCells,length_append,length_take,length_replicate]
  omega

omit [NeZero k] in
theorem lengths (h : Sweep M d q xs ys r) : ys.length = xs.length := by
  induction h <;> simp_all

theorem first (h : Runs M d q f b (t::ds)) : Moves M d q (headAt f 0) := by
  cases h with
  | more pos sw rest =>
    cases t with
    | zero => omega
    | succ j =>
      cases f with
      | nil =>
        simp [readCells,replicate_succ] at sw
        cases sw with
        | cons a _ => exact ⟨_,_,a⟩
      | cons x f =>
        simp only [readCells,take_succ_cons,cons_append] at sw
        cases sw with
        | cons a _ => exact ⟨_,_,a⟩

theorem ends (h : Runs M (!d) r (headAt f t :: ys) b ds) :
    Exit M d (!ds.isEmpty) r (headAt f t) := by
  cases ds with
  | nil => cases h with | done a => exact a
  | cons => exact first (f := headAt f t :: ys) h

theorem tail_chain (sw : Sweep M d q (xs ++ replicate i 0) ys r)
    (e : Exit M d z r 0) : ∃ p, Chain M d z p i := by
  induction xs generalizing q ys with
  | cons x xs ih =>
    cases sw with
    | cons _ a => exact ih a
  | nil =>
    rw [nil_append] at sw
    suffices Chain M d z q i from ⟨_,this⟩
    induction i generalizing q ys with
    | zero => cases sw; exact .finish e
    | succ i ih =>
      rw [replicate_succ] at sw
      cases sw with
      | cons h a => exact .go h (ih a)

theorem virgin (sw : Sweep M d q (readCells f t) ys r) (e : Exit M d z r (headAt f t)) :
    t ≤ f.length + (if z then cap M d else spare M d) := by
  by_cases l : f.length ≤ t
  · rw [headAt,drop_eq_nil_of_le l] at e
    obtain ⟨_,g⟩ := tail_chain sw e
    have := chain_bound g
    omega
  · omega

end Reversal.Upper
