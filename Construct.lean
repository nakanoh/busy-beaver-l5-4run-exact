module
public import Model

/-!
Explicit extremal tables. All words in a sweep are in time order.
The reversal of a written word is what a return sweep will read.
-/

@[expose] public section
namespace Reversal
namespace Build
open List
variable {n k : ℕ} {M : Tab n k}
  {d : Bool} {a b c : Option (Fin n)} {u v w z : List (Fin k)}

theorem join (h : Sweep M d a u v b) (g : Sweep M d b w z c) :
    Sweep M d a (u ++ w) (v ++ z) c := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem single {i : Fin n} {x y : Fin k} (h : M i x = some (d,y,b)) :
    Sweep M d (some i) [x] [y] b := .cons h (.nil _)

theorem march {L : ℕ} {x y : Fin k} (q : ℕ → Fin n)
    (h : ∀ i, i < L → M (q i) x = some (d,y,some (q (i+1)))) :
    Sweep M d (some (q 0)) (replicate L x) (replicate L y) (some (q L)) := by
  induction L with
  | zero => exact .nil _
  | succ j ih =>
    rw [replicate_succ', replicate_succ']
    exact join (ih fun i hi => h i (by omega)) (single (h j (by omega)))

def copies {α : Type} (u : List α) : ℕ → List α
  | 0 => []
  | j+1 => u ++ copies u j

@[simp] theorem copies_len {α : Type} (u : List α) (j : ℕ) :
    (copies u j).length = u.length * j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => simp [copies, ih, Nat.mul_succ, Nat.add_comm]

theorem copies_add {α : Type} (u : List α) (i j : ℕ) :
    copies u (i+j) = copies u i ++ copies u j := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [Nat.succ_add, copies, copies, ih, append_assoc]

theorem copies_shift {α : Type} (u v : List α) (i : ℕ) :
    copies (u ++ v) i ++ u = u ++ copies (v ++ u) i := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [copies, copies, append_assoc, ih]; simp [append_assoc]

theorem reverse_copies {α : Type} (u : List α) (i : ℕ) :
    (copies u i).reverse = copies u.reverse i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [copies, reverse_append, ih, copies_add u.reverse i 1]
    simp [copies]

theorem repeatBlock (h : Sweep M d a u v a) (i : ℕ) :
    Sweep M d a (copies u i) (copies v i) a := by
  induction i with
  | zero => exact .nil _
  | succ i ih => exact join h ih

abbrev st (n : ℕ) [NeZero n] (i : ℕ) : Fin n := Fin.ofNat n i

variable [NeZero n] [NeZero k]

theorem value {i : ℕ} (h : i < n) : (st n i).val = i := by
  rw [st, Fin.val_ofNat, Nat.mod_eq_of_lt h]

omit [NeZero n] in
theorem pass {f : List (Fin k)} {t : ℕ} {ds : List ℕ}
    (ht : 0 < t) (hf : f.length ≤ t)
    (h : Sweep M d a u v b) (e : f ++ replicate (t - f.length) 0 = u)
    (tail : Runs M (!d) b (0 :: v.reverse) [] ds) :
    Runs M d a f [] (t :: ds) := by
  refine .more (ys := v) (r := b) ht ?_ ?_
  · rw [readCells, take_of_length_le hf, e]
    exact h
  · simpa only [headAt, drop_eq_nil_of_le hf,
      drop_eq_nil_of_le (show f.length ≤ t+1 by omega), append_nil, headD_nil] using tail

namespace Four

abbrev W := List (Fin 2)
abbrev ones (r : ℕ) : W := replicate r 1
abbrev zeros (r : ℕ) : W := replicate r 0
abbrev P (r : ℕ) : W := ones r ++ [0]
abbrev Q (r : ℕ) : W := zeros r ++ [1]
def first (r s : ℕ) : W := copies (P r) s ++ ones r
def second (r s : ℕ) : W := 1 :: copies (Q r) (s+1)
def third (r s : ℕ) : W := [1,1] ++ copies (P r) (s+1) ++ first r s

/-- The divisor is r+1. The path on ones starts at 0, visits r+1 through
2r−1, then n−1, then 2r, and halts. The states 1 and r are reserved
for rightward motion on ones. -/
def path (n : ℕ) [NeZero n] (r i : ℕ) : Fin n :=
  st n (if i = 0 then 0 else if i = r then n-1 else r+i)

def table (n : ℕ) [NeZero n] (r : ℕ) : Tab n 2 := fun q x =>
  let i := q.val
  if x = 0 then
    if i = n-1 then some (false, 1, some 0)
    else some (true, if i % (r+1) = r then 0 else 1, some (st n (i+1)))
  else if i = 1 then some (true, 1, some 0)
  else if i = r then some (true, 0, some 0)
  else if i = n-1 then some (false, 0, some (st n (2*r)))
  else if i = 2*r then some (false, 0, none)
  else some (false, 0, some (path n r (i-r+1)))

variable {r s : ℕ}

theorem blankChunk (h : (r+1)*s+r < n) :
    Sweep (table n r) true (some (st n ((r+1)*s))) (zeros r) (ones r)
      (some (st n ((r+1)*s+r))) := by
  apply march (fun i => st n ((r+1)*s+i))
  intro i hi
  have hq : (r+1)*s+i < n := by omega
  simp only [table, value hq, ite_true, Nat.mul_add_mod (r+1) s i,
    Nat.mod_eq_of_lt (show i < r+1 by omega), ite_eq_right (show i ≠ r by omega),
    ite_eq_right (show (r+1)*s+i ≠ n-1 by omega), Nat.add_assoc]

theorem blankBlocks (h : (r+1)*s < n) :
    Sweep (table n r) true (some 0) (zeros ((r+1)*s)) (copies (P r) s)
      (some (st n ((r+1)*s))) := by
  induction s with
  | zero => simp only [Nat.mul_zero, zeros, replicate_zero, copies]; exact .nil _
  | succ j ih =>
    rw [Nat.mul_succ] at h ⊢
    have hq : (r+1)*j+r < n := by omega
    have e : table n r (st n ((r+1)*j+r)) 0 =
        some (true, 0, some (st n ((r+1)*j+(r+1)))) := by
      simp only [table, value hq, ite_true, Nat.mul_add_mod (r+1) j r,
        Nat.mod_eq_of_lt (show r < r+1 by omega),
        ite_eq_right (show (r+1)*j+r ≠ n-1 by omega), Nat.add_assoc]
    rw [copies_add (P r) j 1]
    simp only [show copies (P r) 1 = P r from by simp [copies], zeros, replicate_add,
      replicate_succ' (n := r)]
    exact join (ih (by omega)) (join (blankChunk hq) (single e))

theorem firstSweep (h : n = (r+1)*(s+1)) :
    Sweep (table n r) true (some 0) (zeros (n-1)) (first r s)
      (some (st n (n-1))) := by
  rw [Nat.mul_succ] at h
  rw [show n-1 = (r+1)*s+r by omega, zeros, replicate_add]
  exact join (blankBlocks (by omega)) (blankChunk (by omega))

theorem leftPath (hr : 2 ≤ r) (hn : 2*(r+1) ≤ n) :
    Sweep (table n r) false (some 0) (ones r) (zeros r) (some (st n (n-1))) := by
  have hp : path n r r = st n (n-1) := by simp [path, show r ≠ 0 by omega]
  rw [← hp]
  apply march (path n r)
  intro i hi
  have hq : (path n r i).val = if i = 0 then 0 else r+i := by
    rw [path, ite_eq_right (show i ≠ r by omega), value (by split <;> omega)]
  have h1 : (path n r i).val ≠ 1 := by split at hq <;> omega
  have h2 : (path n r i).val ≠ r := by split at hq <;> omega
  have h3 : (path n r i).val ≠ n-1 := by split at hq <;> omega
  have h4 : (path n r i).val ≠ 2*r := by split at hq <;> omega
  have h5 : (path n r i).val - r + 1 = i+1 := by split at hq <;> omega
  simp only [table, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, h5]


theorem turn (r : ℕ) :
    table n r (st n (n-1)) 0 = some (false, 1, some 0) := by
  simp [table]

theorem leftBlock (hr : 2 ≤ r) (hn : 2*(r+1) ≤ n) :
    Sweep (table n r) false (some 0) (P r) (Q r) (some 0) :=
  join (leftPath hr hn) (single (turn r))

theorem finalBlock (hr : 2 ≤ r) (hn : 2*(r+1) ≤ n) :
    Sweep (table n r) false (some 0) (ones r ++ [1,1]) (zeros r ++ [0,0]) none := by
  refine join (leftPath hr hn) (.cons (r := some (st n (2*r))) ?_ (.cons ?_ (.nil _)))
  · simp [table, show n-1 ≠ 1 by omega, show n-1 ≠ r by omega]
  · simp [table, Nat.mod_eq_of_lt (show 2*r < n by omega), show 2*r ≠ 1 by omega,
      show 2*r ≠ r by omega, show 2*r ≠ n-1 by omega]

theorem rightBlock (hr : 2 ≤ r) (hn : 2*(r+1) ≤ n) :
    Sweep (table n r) true (some 0) (Q r) (P r) (some 0) := by
  have b : Sweep (table n r) true (some 0) (zeros r) (ones r) (some (st n r)) := by
    simpa only [Nat.mul_zero, Nat.zero_add, show st n 0 = 0 by rfl] using
      (blankChunk (s := 0) (r := r) (n := n) (by omega))
  refine join b (single ?_)
  simp [table, Nat.mod_eq_of_lt (show r < n by omega), show r ≠ 1 by omega]

theorem rightStart (hr : 2 ≤ r) (hn : 2*(r+1) ≤ n) :
    Sweep (table n r) true (some 0) [0,1] [1,1] (some 0) := by
  refine .cons (r := some (st n 1)) ?_ (.cons ?_ (.nil _))
  · simp [table, show 0 ≠ n-1 by omega, show 0 ≠ r by omega]
  · simp [table, Nat.mod_eq_of_lt (show 1 < n by omega)]

theorem firstPalin (r s : ℕ) : (first r s).reverse = first r s := by
  rw [first, reverse_append, reverse_copies, P, reverse_append, copies_shift]
  simp [ones]

theorem secondRead (r s : ℕ) :
    (0 :: (first r s).reverse) ++ [0] = 0 :: copies (P r) (s+1) := by
  rw [firstPalin, first, cons_append, append_assoc, copies_add (P r) s 1]
  simp [copies, P]

theorem thirdRead (r s : ℕ) :
    (0 :: (second r s).reverse) = [0,1] ++ copies (Q r) (s+1) := by
  rw [second, reverse_cons, reverse_copies, Q, reverse_append]
  simp only [zeros, reverse_replicate, reverse_singleton, copies_shift]
  rfl

theorem fourthRead (r s : ℕ) :
    (0 :: (third r s).reverse) =
      0 :: (copies (P r) (s + (s+1)) ++ (ones r ++ [1,1])) := by
  rw [third, reverse_append, reverse_append, firstPalin, first, reverse_copies,
    copies_add (P r) s (s+1), P, reverse_append]
  simp only [ones, reverse_replicate, reverse_singleton]
  rw [append_assoc, ← append_assoc (replicate r (1 : Fin 2)),
    ← copies_shift (replicate r (1 : Fin 2)) [0] (s+1)]
  simp [append_assoc]

theorem fourSweeps (hr : 2 ≤ r) (hn : 2*(r+1) ≤ n) (eq : n = (r+1)*(s+1)) :
    Runs (table n r) true (some 0) [] [] [n-1,n+1,2*n+1,2*n+2] := by
  have e := eq
  rw [Nat.mul_succ] at e
  have len₁ : (0 :: (first r s).reverse).length = n := by
    simp only [first, P, ones, length_cons, length_reverse, length_append, length_replicate,
      length_nil, copies_len, Nat.zero_add]
    omega
  have len₂ : (0 :: (second r s).reverse).length = n+2 := by
    simp [second, Q, zeros, ← eq]
  have len₃ : (0 :: (third r s).reverse).length = 2*n+2 := by
    simp only [third, first, P, ones, length_cons, length_reverse, length_append,
      length_replicate, length_nil, copies_len, Nat.zero_add]
    omega
  have sw₂ := Sweep.cons (turn r) (repeatBlock (leftBlock hr hn) (s+1))
  have sw₃ := join (join (rightStart hr hn) (repeatBlock (rightBlock hr hn) (s+1)))
    (firstSweep eq)
  have sw₄ := Sweep.cons (turn r) (join (repeatBlock (leftBlock hr hn) (s+(s+1)))
    (finalBlock hr hn))
  refine pass (by omega) (by simp) (firstSweep eq) (by simp [zeros]) ?_
  refine pass (by omega) (by omega) sw₂ ?_ ?_
  · rw [len₁, show n+1-n = 1 by omega]
    exact secondRead r s
  change Runs (table n r) true (some 0) (0 :: (second r s).reverse) [] [2*n+1,2*n+2]
  refine pass (by omega) (by omega) sw₃ ?_ ?_
  · rw [len₂, show 2*n+1-(n+2) = n-1 by omega, thirdRead]
  change Runs (table n r) false (some (st n (n-1))) (0 :: (third r s).reverse) [] [2*n+2]
  refine pass (by omega) (by omega) sw₄ ?_ (.done rfl)
  rw [len₃, Nat.sub_self, replicate_zero, append_nil, fourthRead]

end Four
end Build

variable {n k : ℕ} [NeZero n] [NeZero k]

/-- Four-run extremizers for every composite state count at least six. -/
theorem lower_four (hn : 6 ≤ n) (hc : Composite n) :
    Achieves n 2 4 (6*n+3) := by
  have factors : ∃ c t : ℕ, 3 ≤ c ∧ 2 ≤ t ∧ n = c*t := by
    obtain ⟨c, hc, hcn, t, eq⟩ := hc
    have ht : 2 ≤ t := by
      by_contra bad
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl|rfl <;> simp_all
    by_cases h : 3 ≤ c
    · exact ⟨c, t, h, ht, eq⟩
    have hc2 : c = 2 := by omega
    rw [hc2] at eq
    exact ⟨t, 2, by omega, by omega, by rw [eq, Nat.mul_comm]⟩
  obtain ⟨c, t, hc3, ht2, eq⟩ := factors
  have hcn : 2*c ≤ n := by rw [eq, Nat.mul_comm 2]; exact Nat.mul_le_mul_left c ht2
  cases c with
  | zero => omega
  | succ r =>
    cases t with
    | zero => omega
    | succ s =>
      exact ⟨_, _, _, Build.Four.fourSweeps (by omega) hcn eq,
        by simp, by simp; omega⟩


namespace Build

open List

def straight (n k : ℕ) [NeZero n] [NeZero k] : Tab n k := fun i _ =>
  some (true, 0, if i.val = n-1 then none else some (st n (i.val+1)))

def returnTable (n k : ℕ) [NeZero n] [NeZero k] : Tab n k := fun i x =>
  if x = 0 then
    if i.val = n-1 then some (false, 1, some 0)
    else some (true, 1, some (st n (i.val+1)))
  else some (false, 1, if i.val = n-2 then none else some (st n (i.val+1)))

def triple (n : ℕ) [NeZero n] : Tab n 2 := fun i x =>
  if x = 0 then
    if i.val = n-1 then some (false, 1, some 0)
    else some (true, 1, some (st n (i.val+1)))
  else if i.val = 0 then some (false, 0, some (st n (n-1)))
  else if i.val = n-1 then some (false, 1, some (st n (n-1)))
  else if i.val = 1 then some (true, 1, some (st n 1))
  else some (true, 1, none)

theorem rightChain {M : Tab n k}
    (h : ∀ i : ℕ, i < n-1 → M (st n i) 0 = some (true,1,some (st n (i+1)))) :
    Sweep M true (some 0) (replicate (n-1) 0) (replicate (n-1) 1)
      (some (st n (n-1))) :=
  march (st n) h

theorem straightRun :
    Sweep (straight n k) true (some 0) (replicate n 0) (replicate n 0) none := by
  have hp := NeZero.pos n
  have first : Sweep (straight n k) true (some 0)
      (replicate (n-1) 0) (replicate (n-1) 0) (some (st n (n-1))) := by
    apply march (st n)
    intro i hi
    simp only [straight, value (show i < n by omega), ite_eq_right (show i ≠ n-1 by omega)]
  have cut : replicate n (0 : Fin k) = replicate (n-1) 0 ++ [0] := by
    rw [← replicate_succ', show n-1+1 = n by omega]
  rw [cut]
  refine join first (single ?_)
  simp [straight]

theorem returnRun (hn : 2 ≤ n) (hk : 2 ≤ k) :
    Runs (returnTable n k) true (some 0) [] [] [n-1, n] := by
  have first : Sweep (returnTable n k) true (some 0)
      (replicate (n-1) 0) (replicate (n-1) 1) (some (st n (n-1))) := by
    apply rightChain
    intro i hi
    simp only [returnTable, value (show i < n by omega), ite_true,
      ite_eq_right (show i ≠ n-1 by omega)]
  have h10 : (1 : Fin k) ≠ 0 := by
    intro e
    have e' := congrArg Fin.val e
    simp [Nat.mod_eq_of_lt (show 1 < k by omega)] at e'
  have back : Sweep (returnTable n k) false (some 0)
      (replicate (n-2) 1) (replicate (n-2) 1) (some (st n (n-2))) := by
    apply march (st n)
    intro i hi
    simp only [returnTable, value (show i < n by omega), ite_eq_right h10,
      ite_eq_right (show i ≠ n-2 by omega)]
  have last : returnTable n k (st n (n-2)) 1 = some (false,1,none) := by
    simp only [returnTable, value (show n-2 < n by omega), ite_eq_right h10, ite_true]
  have turn : returnTable n k (st n (n-1)) 0 = some (false,1,some 0) := by
    simp [returnTable]
  have sw := Sweep.cons turn (join back (single last))
  refine pass (by omega) (by simp) first (by simp) ?_
  refine pass (by omega) (by simp; omega) sw ?_ (.done rfl)
  rw [reverse_replicate, length_cons, length_replicate, show n - (n-1+1) = 0 by omega,
    replicate_zero, append_nil, ← replicate_succ', show n-2+1 = n-1 by omega]

theorem tripleRun (hn : 4 ≤ n) :
    Runs (triple n) true (some 0) [] [] [n-1,n+1,n+2] := by
  have first : Sweep (triple n) true (some 0)
      (replicate (n-1) 0) (replicate (n-1) 1) (some (st n (n-1))) := by
    apply rightChain
    intro i hi
    simp only [triple, value (show i < n by omega), ite_true, ite_eq_right (show i ≠ n-1 by omega)]
  have turn : triple n (st n (n-1)) 0 = some (false,1,some 0) := by
    simp [triple]
  have left : Sweep (triple n) false (some (st n (n-1)))
      (replicate (n-2) 1) (replicate (n-2) 1) (some (st n (n-1))) := by
    apply march (fun _ => st n (n-1))
    intro i hi
    simp [triple, show n-1 ≠ 0 by omega]
  have mark : triple n 0 1 = some (false,0,some (st n (n-1))) := by simp [triple]
  have second := Sweep.cons turn (Sweep.cons mark (join left (single turn)))
  have right : Sweep (triple n) true (some (st n 1))
      (replicate (n-1) 1) (replicate (n-1) 1) (some (st n 1)) := by
    apply march (fun _ => st n 1)
    intro i hi
    simp [triple, Nat.mod_eq_of_lt (show 1 < n by omega), show 1 ≠ n-1 by omega]
  have beginRight : triple n 0 0 = some (true,1,some (st n 1)) := by
    simp [triple, show 0 ≠ n-1 by omega]
  have almost : triple n (st n 1) 0 = some (true,1,some (st n 2)) := by
    simp [triple, Nat.mod_eq_of_lt (show 1 < n by omega), show 1 ≠ n-1 by omega]
  have final : triple n (st n 2) 1 = some (true,1,none) := by
    simp [triple, Nat.mod_eq_of_lt (show 2 < n by omega), show 2 ≠ n-1 by omega]
  have third := Sweep.cons beginRight (join right (Sweep.cons almost (single final)))
  have cut : replicate (n-1) (1 : Fin 2) = 1 :: replicate (n-2) 1 := by
    rw [← replicate_succ, show n-2+1 = n-1 by omega]
  refine pass (by omega) (by simp) first (by simp) ?_
  refine pass (by omega) (by simp) second ?_ ?_
  · rw [reverse_replicate, length_cons, length_replicate, show n+1-(n-1+1) = 1 by omega, cut]
    rfl
  refine pass (by omega) (by simp; omega) third ?_ (.done rfl)
  simp only [length_cons, length_reverse, length_append, length_replicate, length_nil,
    show n + 2 - (n - 2 + (0 + 1) + 1 + 1 + 1) = 0 by omega, replicate_zero, append_nil]
  simp [cut]

def pairTable : Tab 2 2 := fun i x =>
  if x = 0 then
    if i = 0 then some (true, 1, some 1) else some (false, 1, some 0)
  else if i = 0 then some (false, 0, some 1) else some (true, 1, none)

def smallTable : Tab 3 2 := fun i x =>
  if x = 0 then
    if i = 0 then some (true, 0, some 1)
    else if i = 1 then some (true, 1, some 2)
    else some (false, 1, some 0)
  else if i = 0 then some (false, 0, some 2)
  else if i = 1 then some (true, 0, some 1)
  else some (true, 1, none)

end Build

open Build List

theorem lower_one (_hk : 2 ≤ k) : Achieves n k 1 n :=
  ⟨straight n k, true, [n],
    pass (NeZero.pos n) (by simp) straightRun (by simp) (.done rfl),
    by simp, by simp⟩

theorem lower_two (hk : 2 ≤ k) : Achieves n k 2 (2*n-1) := by
  by_cases hn : 2 ≤ n
  · exact ⟨_, _, _, returnRun hn hk, by simp, by simp; omega⟩
  have hp := NeZero.pos n
  obtain ⟨M, d, ds, h, le, e⟩ := lower_one (n := n) hk
  exact ⟨M, d, ds, h, by omega, by omega⟩

theorem lower_three (hn : 4 ≤ n) : Achieves n 2 3 (3*n+2) :=
  ⟨_, _, _, tripleRun hn, by simp, by simp; omega⟩

theorem lower_three2 : Achieves 2 2 3 6 := by
  refine ⟨pairTable, true, [1,3,2], ?_, by decide, by decide⟩
  refine .more (ys := [1]) (r := some 1) (by decide) (.cons rfl (.nil _)) ?_
  refine .more (ys := [1,0,1]) (r := some 0) (by decide)
    (.cons (r := some 0) rfl (.cons (r := some 1) rfl (.cons rfl (.nil _)))) ?_
  exact .more (ys := [1,1]) (r := none) (by decide)
    (.cons (r := some 1) rfl (.cons rfl (.nil _))) (.done rfl)

theorem lower_three3 : Achieves 3 2 3 9 := by
  refine ⟨smallTable, true, [2,3,4], ?_, by decide, by decide⟩
  refine .more (ys := [0,1]) (r := some 2) (by decide) (.cons (r := some 1) rfl (.cons rfl (.nil _))) ?_
  refine .more (ys := [1,0,1]) (r := some 0) (by decide)
    (.cons (r := some 0) rfl (.cons (r := some 2) rfl (.cons rfl (.nil _)))) ?_
  exact .more (ys := [0,0,1,1]) (r := none) (by decide)
    (.cons (r := some 1) rfl (.cons (r := some 1) rfl
      (.cons (r := some 2) rfl (.cons rfl (.nil _))))) (.done rfl)

end Reversal
