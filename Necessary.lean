module

public import Model

@[expose] public section

namespace Reversal
namespace Period

variable {n : ℕ} {M : Tab n 2} {d : Bool}
/-- A path following the same symbol column in the same direction. -/
inductive Path (M : Tab n 2) (d : Bool) (x : Fin 2) :
    Option (Fin n) → ℕ → Option (Fin n) → Prop where
  | nil (q) : Path M d x q 0 q
  | cons {q y r i s} (h : M q x = some (d,y,r)) (t : Path M d x r i s) :
      Path M d x (some q) (i+1) s

variable {q r s : Option (Fin n)} {C S : Fin n} {i j D : ℕ}
variable {x y : Fin 2} {xs ys : List (Fin 2)}

def End (M : Tab n 2) (d : Bool) (x : Fin 2) (r : Option (Fin n)) : Prop :=
  ∀ q, r = some q → ∀ y t, M q x ≠ some (d,y,t)

theorem end_none : End M d x none := by
  intro q h
  cases h

theorem path_unique (a : Path M d x q i s) (b : Path M d x q j s)
    (e : End M d x s) : i = j := by
  induction a generalizing j with
  | nil q =>
    cases b with
    | nil => rfl
    | cons h _ => exact (e _ rfl _ _ h).elim
  | cons h _ ih =>
    cases b with
    | nil => exact (e _ rfl _ _ h).elim
    | cons g t =>
      rw [h] at g
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at g
      obtain ⟨rfl,rfl⟩ := g
      exact congrArg Nat.succ (ih t e)

theorem path_residual (a : Path M d x q i (some C)) (b : Path M d x q D none) :
    ∃ t, D = i + t + 1 ∧ Path M d x (some C) (t+1) none := by
  induction i generalizing q D with
  | zero =>
    cases a
    cases D with
    | zero => cases b
    | succ t => exact ⟨t, by omega, b⟩
  | succ i ih =>
    cases a with
    | cons h a =>
      cases b with
      | cons g t =>
        rw [h] at g
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at g
        obtain ⟨rfl,rfl⟩ := g
        obtain ⟨k, hk, p⟩ := ih a t
        exact ⟨k, by omega, p⟩

theorem path_prefix (a : Path M d x q i (some C)) (b : Path M d x q j (some C))
    (e : Path M d x q D none) : i = j := by
  obtain ⟨u, hu, pu⟩ := path_residual a e
  obtain ⟨v, hv, pv⟩ := path_residual b e
  have := path_unique pu pv end_none
  omega

theorem path_suffix (a : Path M d x q i s) (h : j ≤ i) (hv : j ≠ 0 ∨ s ≠ none) :
    ∃ f, Path M d x (some f) j s := by
  induction a with
  | nil q =>
    have h0 : j = 0 := by omega
    subst j
    cases q with
    | none => exact (hv.elim (fun p => p rfl) (fun p => p rfl)).elim
    | some f => exact ⟨f, .nil _⟩
  | @cons f y r i s g t ih =>
    by_cases hj : j = i+1
    · subst j
      exact ⟨f, .cons g t⟩
    · exact ih (by omega) hv

theorem card_bound {l : ℕ} (P : ℕ → Fin n → Prop)
    (ex : ∀ i, i < l → ∃ f, P i f)
    (inj : ∀ i j f, i < l → j < l → P i f → P j f → i = j) :
    l ≤ n := by
  choose f hf using (show ∀ i : Fin l, ∃ f, P i.val f from fun i => ex _ i.isLt)
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact inj _ _ _ i.isLt j.isLt (hf i) (h.symm ▸ hf j)
  simpa using Fintype.card_le_of_injective f hi

theorem path_bound (a : Path M d x q i (some C)) (e : End M d x (some C)) :
    i + 1 ≤ n := by
  apply card_bound (fun j f => Path M d x (some f) j (some C))
  · intro j hj
    exact path_suffix a (by omega) (Or.inr (by simp))
  · intro _ _ _ _ _ p t
    exact path_unique p t e

theorem stop_reservation (a : Path M (!d) 1 q D none)
    (w : ∀ y : Fin 2, ∃ f r, M f 1 = some (d,y,r)) : D + 2 ≤ n := by
  let right := fun (j : ℕ) (f : Fin n) =>
    ∃ r, M f 1 = some (d,if j = D then 0 else 1,r)
  have excl {i j : ℕ} {f : Fin n} (p : Path M (!d) 1 (some f) (i+1) none)
      (r : right j f) : False := by
    obtain ⟨_, h⟩ := r
    cases p with
    | cons g _ =>
      rw [h] at g
      cases d <;> simp at g
  apply card_bound (fun i f => if i < D then Path M (!d) 1 (some f) (i+1) none else right i f)
  · intro i hi
    by_cases lt : i < D
    · simp only [ite_eq_left lt]
      exact path_suffix a (by omega) (Or.inl (by omega))
    · simp only [ite_eq_right lt]
      exact w _
  · intro i j f hi hj p t
    split at p <;> split at t
    · have := path_unique p t end_none
      omega
    · exact (excl p t).elim
    · exact (excl t p).elim
    · obtain ⟨_, h⟩ := p
      obtain ⟨_, g⟩ := t
      rw [h] at g
      split at g <;> split at g <;> first | omega | simp at g

theorem binary (a : Fin 2) : a = 0 ∨ a = 1 := by omega

theorem sweep_length (h : Sweep M d q xs ys r) : xs.length = ys.length := by
  induction h <;> simp_all

theorem sweep_index (h : Sweep M d q xs ys r)
    (a : xs[i]? = some x) (b : ys[i]? = some y) :
    ∃ f s, M f x = some (d,y,s) := by
  induction h generalizing i with
  | nil => simp at a
  | cons g _ ih =>
    cases i with
    | zero =>
      simp at a b
      subst x y
      exact ⟨_,_,g⟩
    | succ i => exact ih a b

theorem mono_path (h : Sweep M d q (List.replicate i x) ys r) : Path M d x q i r := by
  induction i generalizing q ys with
  | zero =>
    simp at h
    cases h
    exact .nil _
  | succ i ih =>
    rw [List.replicate_succ] at h
    cases h with
    | cons g t => exact .cons g (ih t)

theorem skip (zs : List (Fin 2)) (h : Sweep M d q (zs ++ xs) ys r) :
    ∃ f vs, Sweep M d f xs vs r := by
  induction zs generalizing q ys with
  | nil => exact ⟨_,_,h⟩
  | cons x zs ih =>
    cases h with
    | cons g t => exact ih t

/-- The second sweep writes the same symbol at both endpoints. The third sweep
cannot read zero at the second endpoint, as that would give n consecutive
blank transitions before the turn. -/
theorem common_one {L : List (Fin 2)}
    (hb : M C 0 = some (!d,y,some S))
    (sw : Sweep M d (some S) (0 :: y :: (L ++ [y] ++ List.replicate (n-1) 0)) ys (some C)) :
    y = 1 := by
  rcases binary y with e | e
  · subst y
    have eq : (0 :: 0 :: (L ++ [0] ++ List.replicate (n-1) 0) : List (Fin 2)) =
        (0 :: 0 :: L) ++ List.replicate n 0 := by
      have h : n = n - 1 + 1 := by have := C.isLt; omega
      conv => rhs; arg 2; rw [h, List.replicate_succ]
      simp
    rw [eq] at sw
    obtain ⟨f, vs, h⟩ := skip _ sw
    have e : End M d 0 (some C) := by
      intro f hf z t g
      cases hf
      rw [hb] at g
      simp at g
    have := path_bound (mono_path h) e
    omega
  · exact e

/-- The only allowed left zero resets to S from C. -/
def Reset (M : Tab n 2) (d : Bool) (C S : Fin n) : Prop :=
  ∀ q w r, M q 0 = some (d,w,r) → q = C ∧ r = some S

theorem first_block (z : Reset M d C S) (sw : Sweep M d q xs ys r) :
    (∃ i, xs = List.replicate i 1 ∧ Path M d 1 q i r) ∨
    (∃ i us vs, xs = List.replicate i 1 ++ 0 :: us ∧
      Path M d 1 q i (some C) ∧ Sweep M d (some S) us vs r) := by
  induction sw with
  | nil => exact .inl ⟨0,rfl,.nil _⟩
  | @cons f x y t xs ys u h g ih =>
    rcases binary x with e | e
    · subst x
      obtain ⟨rfl,rfl⟩ := z _ _ _ h
      exact .inr ⟨0,xs,ys,rfl,.nil _,g⟩
    · subst x
      rcases ih with ⟨i,rfl,p⟩ | ⟨i,us,vs,rfl,p,b⟩
      · exact .inl ⟨i+1, List.replicate_succ.symm, .cons h p⟩
      · exact .inr ⟨i+1,us,vs, by rw [List.replicate_succ]; rfl, .cons h p,b⟩

theorem halt_path {xs ys : List (Fin 2)} (z : Reset M d C S) (sw : Sweep M d (some S) xs ys none) :
    ∃ D, Path M d 1 (some S) D none := by
  rcases first_block z sw with ⟨i,_,p⟩ | ⟨i,us,vs,e,_,g⟩
  · exact ⟨i,p⟩
  · exact halt_path z g
termination_by xs.length
decreasing_by simp [e]; omega

theorem crossing_path (z : Reset M d C S) (sw : Sweep M d (some S) xs ys (some C)) :
    ∃ i, Path M d 1 (some S) i (some C) := by
  rcases first_block z sw with ⟨i,_,p⟩ | ⟨i,_,_,_,p,_⟩ <;> exact ⟨i,p⟩

theorem crossing_dvd {xs ys : List (Fin 2)} (z : Reset M d C S) (sw : Sweep M d (some S) xs ys (some C))
    (p : Path M d 1 (some S) i (some C)) (e : Path M d 1 (some S) D none) :
    i + 1 ∣ xs.length + 1 := by
  rcases first_block z sw with ⟨j,eq,b⟩ | ⟨j,us,vs,eq,b,g⟩
  · have ij := path_prefix p b e
    simp [eq,ij]
  · have ij := path_prefix p b e
    have h := crossing_dvd z g p e
    rw [show xs.length + 1 = (i+1) + (us.length + 1) by simp [eq]; omega]
    exact Nat.dvd_add (Nat.dvd_refl _) h
termination_by xs.length
decreasing_by simp [eq]; omega

/-- In reverse order the final sweep reads D ones, then a zero at
the start of each block of length i+1. -/
theorem final_word {xs ys : List (Fin 2)}
    (z : Reset M d C S) (sw : Sweep M d (some S) xs ys none)
    (p : Path M d 1 (some S) i (some C)) (e : Path M d 1 (some S) D none) :
    xs.length % (i+1) = D % (i+1) ∧
    (∀ j, j < D → xs.reverse[j]? = some 1) ∧
    (∀ j, j < xs.length → D ≤ j → j % (i+1) = D % (i+1) → xs.reverse[j]? = some 0) := by
  rcases first_block z sw with ⟨k,eq,b⟩ | ⟨k,us,vs,eq,b,g⟩
  · have kd := path_unique b e end_none
    subst k xs
    simp only [List.length_replicate, List.reverse_replicate]
    refine ⟨trivial,?_,?_⟩
    · intro j h
      simp [h]
    · intro j h w
      omega
  · have ki := path_prefix b p e
    subst k
    obtain ⟨rem,one,zero⟩ := final_word z g p e
    have el : xs.length = us.length + (i+1) := by simp [eq]; omega
    have er : xs.reverse = us.reverse ++ (0 :: List.replicate i 1) := by simp [eq]
    refine ⟨by rw [el, Nat.add_mod_right,rem],?_,?_⟩
    · intro j h
      have hj := one j h
      have l : j < us.reverse.length := by
        by_contra! w
        simp [List.getElem?_eq_none w] at hj
      rw [er,List.getElem?_append_left l,hj]
    · intro j h w t
      rw [er]
      by_cases lt : j < us.length
      · rw [List.getElem?_append_left (by simpa using lt)]
        exact zero j lt w t
      · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : us.length ≤ j)
        have lt : a < i+1 := by omega
        have hz : a = 0 := by
          have he : (us.length + a) % (i+1) = us.length % (i+1) := by rw [← ha,t,rem]
          have hn := Nat.mod_lt us.length (by omega : 0 < i+1)
          rw [← Nat.mod_add_mod] at he
          by_cases m : us.length % (i+1) + a < i+1
          · rw [Nat.mod_eq_of_lt m] at he
            omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he
            omega
        rw [List.getElem?_append_right (by simp; omega), List.length_reverse,
          show j - us.length = 0 by omega]
        rfl
termination_by xs.length
decreasing_by simp [eq]; omega

theorem plus_one_mod {m c : ℕ} (hd : c ∣ m) (hc : 2 ≤ c) : (m + 1) % c = 1 := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]

end Period
open Period

/-- Necessity in the four-sweep classification, from the three interior
sweeps and the forced blank-column skeleton. -/
theorem fourNecessary {n : ℕ} {M : Tab n 2} {d : Bool} {C S : Fin n} {y : Fin 2}
    {pp uu L zz vv : List (Fin 2)}
    (hne : S ≠ C) (hb : M C 0 = some (!d,y,some S))
    (uniq : ∀ q w r, M q 0 = some (!d,w,r) → q = C)
    (hp : pp.length = n - 1) (hl : L.length = n - 1)
    (sw₂ : Sweep M (!d) (some S) pp uu (some C))
    (sw₃ : Sweep M d (some S) (0 :: y :: (L ++ [y] ++ List.replicate (n-1) 0)) zz (some C))
    (sw₄ : Sweep M (!d) (some S) zz.reverse vv none) :
    6 ≤ n ∧ Composite n := by
  have nz := C.isLt
  have z : Reset M (!d) C S := by
    intro q w r g
    have qc := uniq q w r g
    subst q
    rw [hb] at g
    simp at g
    exact ⟨rfl,g.2.symm⟩
  obtain ⟨i,p⟩ := crossing_path z sw₂
  obtain ⟨D,e⟩ := halt_path z sw₄
  have hi : 2 ≤ i+1 := by
    cases i with
    | zero => cases p; contradiction
    | succ => omega
  have hD : i+1 ≤ D := by
    obtain ⟨_,he,_⟩ := path_residual p e
    omega
  have hd : i+1 ∣ n := by
    have h := crossing_dvd z sw₂ p e
    rwa [show pp.length + 1 = n by omega] at h
  have hel : zz.length = 2*n+1 := by
    rw [← sweep_length sw₃]
    simp [hl]
    omega
  obtain ⟨rem,one,zero⟩ := final_word z sw₄ p e
  rw [List.length_reverse, hel] at rem
  rw [List.reverse_reverse] at one
  rw [List.reverse_reverse,List.length_reverse,hel] at zero
  have hmod : D % (i+1) = 1 :=
    rem.symm.trans (plus_one_mod (dvd_mul_of_dvd_right hd 2) hi)
  have gt : i+1 < D := by
    by_contra! h
    have h' : D = i+1 := by omega
    rw [h',Nat.mod_self] at hmod
    contradiction
  have hDle : D ≤ n := by
    apply card_bound (fun j f => Path M (!d) 1 (some f) (j+1) none)
    · intro j hj
      exact path_suffix e (by omega) (Or.inl (by omega))
    · intro _ _ _ _ _ b g
      have := path_unique b g end_none
      omega
  have y1 := common_one hb sw₃
  subst y
  have two := stop_reservation (d := d) e (by
    intro w
    rcases binary w with rfl | rfl
    · apply sweep_index sw₃ _ (zero (n+1) (by omega) (by omega) (by rw [hmod]; exact plus_one_mod hd hi))
      rw [List.getElem?_cons_succ,show n = (n-1)+1 by omega]
      simp [hl]
    · exact sweep_index sw₃ rfl (one 1 (by omega)))
  refine ⟨?_,i+1,hi,by omega,hd⟩
  by_cases h : i+1 = 2
  · rw [h] at hd
    omega
  · omega

end Reversal
