module

public import Complete

/-!
The four-state case. The 27-step candidate is the exact-bound case of
the general divisibility argument. For 26 steps we read the interior
blocks and recover the transitions forced at coordinates -1, 1, 2, 3.
-/

@[expose] public section

namespace Reversal.L5
open Geometry Period

namespace Four
variable {M : Tab 4 2} {d : Bool} {C S : Fin 4}
  {xs ys : List (Fin 2)} {u v : Fin 2}

/-- Number states by position along the fresh rightward blank chain. -/
theorem ranks (ch : Chain M d C) (hb : M C 0 = some (!d,1,some S)) :
    ∃ r : Fin 4 → Fin 4, Function.Injective r ∧ r C = 3 ∧
      ∀ a b w, M a 0 = some (d,w,some b) → (r b).val = (r a).val + 1 := by
  obtain ⟨a,bij,_,step,last⟩ := ch
  let r := fun i => Classical.choose (bij.2 i)
  have hr (i) : a (r i) = i := Classical.choose_spec (bij.2 i)
  refine ⟨r,fun i j h => (hr i).symm.trans ((congrArg a h).trans (hr j)),
    bij.1 ((hr C).trans (last 3 rfl).symm),?_⟩
  intro i j w h
  have hi : (r i).val + 1 < 4 := by
    apply Classical.byContradiction
    intro hn
    have eq := (hr i).symm.trans (last (r i) (by omega))
    rw [eq,hb] at h
    simp at h
  obtain ⟨z,hz⟩ := step (r i) hi
  rw [hr,h] at hz
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hz
  exact congrArg Fin.val (bij.1 ((hr j).trans hz.2))

theorem cell {q : Fin 4} {x y : Fin 2}
    (sw : Sweep M d (some q) (x::xs) (y::ys) (some C)) :
    ∃ f, M q x = some (d,y,some f) ∧ Sweep M d (some f) xs ys (some C) := by
  cases sw with
  | @cons _ _ _ r _ _ _ h t =>
    cases r with
    | none => cases t
    | some f => exact ⟨f,h,t⟩

/-- Once the left rules at S and C are fixed, the right rules writing 1
and 0 occupy the other two states. -/
theorem conflict (ch : Chain M d C) (hb : M C 0 = some (!d,1,some S))
    (hs : M S 1 = some (!d,v,some C)) {w : Fin 2} (hc : M C 1 = some (!d,w,none))
    (sw : Sweep M d (some S) [0,1,v,1,v,1,0,0,0] [u,1,1,0,1,0,1,0,1] (some C)) :
    False := by
  obtain ⟨r,inj,rc,next⟩ := ranks ch hb
  obtain ⟨X,h₀,t⟩ := cell sw
  obtain ⟨P,hX,t⟩ := cell t
  obtain ⟨Q,_,t⟩ := cell t
  obtain ⟨U,hQ,t⟩ := cell t
  obtain ⟨Y,hU,t⟩ := cell t
  obtain ⟨A,hY,t⟩ := cell t
  obtain ⟨B,hA,t⟩ := cell t
  obtain ⟨E,hB,t⟩ := cell t
  obtain ⟨F,hE,_⟩ := cell t
  have ra : r A = 0 := by
    have := next _ _ _ hA
    have := next _ _ _ hB
    have := next _ _ _ hE
    omega
  have rx := next _ _ _ h₀
  have avoid {q t : Fin 4} {b : Fin 2} (h : M q 1 = some (d,b,some t)) :
      r q ≠ r S ∧ r q ≠ 3 := by
    constructor
    · intro he
      rw [inj he,hs] at h
      simp at h
    · intro he
      rw [inj (he.trans rc.symm),hc] at h
      simp at h
  have rx3 := (avoid hX).2
  have location {q t : Fin 4} (h : M q 1 = some (d,0,some t)) :
      (r S = 0 ∧ r q = 2) ∨ (r S = 1 ∧ r q = 0) := by
    obtain ⟨qs,q3⟩ := avoid h
    have qx : r q ≠ r X := by
      intro he
      rw [inj he,hX] at h
      simp at h
    omega
  have ly := location hY
  have lq := location hQ
  have qy : Q = Y := inj (by omega)
  rw [qy,hY] at hQ
  simp at hQ
  subst U
  rcases binary v with rfl|rfl
  · have := next _ _ _ hU
    omega
  · have as' := (avoid hU).1
    have ay : r A ≠ r Y := by
      intro he
      rw [inj he,hY] at hU
      simp at hU
    omega

/-- In the left interior the only possible nonterminal block is 10. -/
theorem peel {r : Option (Fin 4)}
    (z : Reset M d C S) (p : Path M d 1 (some S) 1 (some C))
    (e : Path M d 1 (some S) 2 none) (g : Sweep M d (some S) xs ys r)
    (h : ¬ Path M d 1 (some S) xs.length r) :
    ∃ us vs, xs = 1::0::us ∧ Sweep M d (some S) us vs r := by
  rcases first_block z g with ⟨i,rfl,b⟩ | ⟨i,us,vs,rfl,b,a⟩
  · rw [List.length_replicate] at h
    exact (h b).elim
  · have hi := path_prefix b p e
    subst i
    exact ⟨us,vs,rfl,a⟩

theorem word₄ (z : Reset M d C S) (p : Path M d 1 (some S) 1 (some C))
    (e : Path M d 1 (some S) 2 none) (g : Sweep M d (some S) xs ys none)
    (h : xs.length = 8) : xs = [1,0,1,0,1,0,1,1] := by
  obtain ⟨a,_,rfl,ta⟩ := peel z p e g (fun b => by
    have := path_unique b e end_none
    omega)
  simp only [List.length_cons] at h
  obtain ⟨b,_,rfl,tb⟩ := peel z p e ta (fun w => by
    have := path_unique w e end_none
    omega)
  simp only [List.length_cons] at h
  obtain ⟨c,_,rfl,tc⟩ := peel z p e tb (fun w => by
    have := path_unique w e end_none
    omega)
  simp only [List.length_cons] at h
  rcases first_block z tc with ⟨i,rfl,w⟩ | ⟨i,us,vs,rfl,w,g'⟩
  · have hi := path_unique w e end_none
    subst i
    rfl
  · have hi := path_prefix w p e
    subst i
    simp only [List.length_append,List.length_cons,List.length_replicate] at h
    have hu : us = [] := List.length_eq_zero_iff.mp (by omega)
    subst us
    cases g'

theorem word₂ (z : Reset M d C S) (p : Path M d 1 (some S) 1 (some C))
    (e : Path M d 1 (some S) 2 none) (g : Sweep M d (some S) xs ys (some C))
    (h : xs.length = 3) : xs = [1,0,1] := by
  obtain ⟨a,_,rfl,ta⟩ := peel z p e g (fun b => by
    have := path_prefix b p e
    omega)
  simp only [List.length_cons] at h
  rcases first_block z ta with ⟨i,rfl,w⟩ | ⟨i,us,vs,rfl,w,_⟩
  · have hi := path_prefix w p e
    subst i
    rfl
  · have hi := path_prefix w p e
    simp only [List.length_append,List.length_cons,List.length_replicate] at h
    omega

theorem write₂ (hb : M C 0 = some (!d,1,some S)) (hs : M S 1 = some (!d,v,some C))
    (sw : Sweep M (!d) (some S) [1,0,1] ys (some C)) : ys = [v,1,v] := by
  cases sw with
  | cons h t =>
    rw [hs] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    cases t with
    | cons h t =>
      rw [hb] at h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      cases t with
      | cons h t =>
        rw [hs] at h
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        cases t
        rfl

/-- For length 26 the crossing period divides four, the trailing path
leaves a state for the rightward one, and its length is even. -/
theorem interior {pp uu vv : List (Fin 2)} {y : Fin 2}
    (ch : Chain M d C) (ne : S ≠ C) (hb : M C 0 = some (!d,y,some S))
    (hp : pp.length = 3) (hy : ys.length = 8)
    (sw₂ : Sweep M (!d) (some S) pp uu (some C))
    (sw₃ : Sweep M d (some S) (0::y::(uu.reverse ++ [y] ++ List.replicate 3 0))
      (u::ys) (some C))
    (sw₄ : Sweep M (!d) (some S) ys.reverse vv none) : False := by
  have y1 := common_one hb sw₃
  subst y
  have z : Reset M (!d) C S := by
    intro q w t h
    have := unique_turn ch _ _ _ h
    subst q
    rw [hb] at h
    simp at h
    exact ⟨rfl,h.2.symm⟩
  obtain ⟨i,p⟩ := crossing_path z sw₂
  obtain ⟨D,e⟩ := halt_path z sw₄
  have hi : 1 ≤ i := by
    cases i with
    | zero => cases p; contradiction
    | succ => omega
  have hd := crossing_dvd z sw₂ p e
  rw [hp] at hd
  have hD := reserve (d := d) e (by
    cases sw₃ with
    | cons _ t =>
      cases t with
      | cons h _ => exact ⟨_,_,_,h⟩)
  obtain ⟨t,ht,pathC⟩ := path_residual p e
  have hi1 : i = 1 := by
    by_cases h : i = 2
    · rw [h] at hd
      omega
    omega
  subst i
  have rem := (final_word z sw₄ p e).1
  rw [List.length_reverse,hy] at rem
  have hD2 : D = 2 := by omega
  subst D
  have ht0 : t = 0 := by omega
  subst t
  have middle := word₂ z p e sw₂ hp
  have last := word₄ z p e sw₄ (by simpa using hy)
  rw [middle] at sw₂
  have tail := congrArg List.reverse last
  rw [List.reverse_reverse] at tail
  rw [tail] at sw₃
  cases p with
  | cons hs r =>
    cases r
    rw [write₂ hb hs sw₂] at sw₃
    cases pathC with
    | cons hc t =>
      cases t
      exact conflict ch hb hs hc sw₃

/-- The last sweep sees all but the first output of the third. -/
theorem twentySix (total : ∀ q x, M q x ≠ none)
    (run : Runs M d (some 0) [] [] [3,5,9,9]) : False := by
  obtain ⟨C,S,y,pp,uu,ch,ne,hb,hp,hu,sw₂,runs⟩ := prepare (n := 4) run
  change pp.length = 3 at hp
  change uu.length = 3 at hu
  have len : (0::y::(uu.reverse ++ [y])).length = 6 := by simp [hu]
  have le : (0::y::(uu.reverse ++ [y])).length ≤ 9 := by omega
  cases runs with
  | @more _ _ _ _ _ zz _ _ _ sw₃ rest =>
    rw [full_read le,len,List.cons_append,List.cons_append] at sw₃
    have hz : zz.length = 9 := by
      rw [← sweep_length sw₃]
      simp [hu]
    rw [beyond le,List.append_nil] at rest
    cases zz with
    | nil => contradiction
    | cons u ys =>
      have hy : ys.length = 8 := by simp at hz; omega
      have read : readCells (0::(u::ys).reverse) 9 = 0::ys.reverse := by
        have l : ys.reverse.length = 8 := by simpa using hy
        rw [readCells,List.reverse_cons,List.take_succ_cons,
          show 9 - (0::(ys.reverse ++ [u])).length = 0 by simp [hy],
          List.replicate_zero,List.append_nil]
        change 0 :: (ys.reverse ++ [u]).take 8 = 0 :: ys.reverse
        rw [← l, List.take_left]
      cases rest with
      | @more _ _ _ _ _ _ q _ _ sw₄ done =>
        rw [read] at sw₄
        cases done with
        | done stop =>
          have hq : q = none := by
            cases q with
            | none => rfl
            | some f => exact (total f _ stop).elim
          subst q
          cases sw₄ with
          | cons turn mid =>
            have tc := unique_turn ch _ _ _ turn
            subst_vars
            rw [hb] at turn
            simp at turn
            obtain ⟨rfl,rfl⟩ := turn
            exact interior ch ne hb hp hy sw₂ sw₃ mid

end Four

theorem four_exclude {M : Tab 4 2} {d : Bool} {j : ℕ} (hj : j = 9 ∨ j = 10)
    (run : Runs M d (some 0) [] [] [3,5,9,j]) : False := by
  obtain ⟨N,k,hk,total,g⟩ := complete4 run
  have h := Upper.upper g (show [3,5,9,k].length ≤ 4 by simp)
  rw [U_four] at h
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
  rcases (show k = 9 ∨ k = 10 by omega) with rfl|rfl
  · exact Four.twentySix total g
  · have := (four_shape N d g).1
    omega

end Reversal.L5
