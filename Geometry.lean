module

public import Skeleton
public import Necessary

@[expose] public section

namespace Reversal
namespace Geometry

variable {n k : ℕ} {M : Tab n k} {d : Bool}
variable {q r : Option (Fin n)} {C S : Fin n} {x y : Fin k}
variable {l j : ℕ} {xs ys zs : List (Fin k)}

theorem lengths (h : Sweep M d q xs ys r) : xs.length = ys.length := by
  induction h <;> simp_all

theorem last_cell (h : Sweep M d q (xs ++ [x]) ys r) :
    ∃ f w us, ys = us ++ [w] ∧ M f x = some (d,w,r) ∧ Sweep M d q xs us (some f) := by
  induction xs generalizing q ys with
  | nil =>
    cases h with
    | cons g t =>
      cases t
      exact ⟨_,_,[],rfl,g,.nil _⟩
  | cons a xs ih =>
    cases h with
    | cons g t =>
      obtain ⟨f,w,us,rfl,hf,sw⟩ := ih t
      exact ⟨f,w,_ :: us,rfl,hf,.cons g sw⟩

theorem nonempty (g : Sweep M d none xs ys (some C)) : False := by cases g

variable [NeZero k]

theorem first_cell {ts : List ℕ} (h : Runs M d q (x :: xs) ys (l :: ts)) :
    ∃ f w r, q = some f ∧ M f x = some (d,w,r) := by
  cases h with
  | more pos sw _ =>
    cases l with
    | zero => omega
    | succ i =>
      simp only [readCells,List.take_succ_cons,List.cons_append] at sw
      cases sw with
      | cons g _ => exact ⟨_,_,_,rfl,g⟩

theorem full_read (h : xs.length ≤ l) :
    readCells xs l = xs ++ List.replicate (l-xs.length) 0 := by
  rw [readCells,List.take_of_length_le h]

theorem beyond (h : xs.length ≤ l) : headAt xs l = 0 := by
  rw [headAt,List.drop_eq_nil_of_le h,List.headD_nil]

/-- The blank distance from a state to the reversing state. -/
def Dist (M : Tab n k) (d : Bool) (C f : Fin n) (l : ℕ) : Prop :=
  ∃ ys, Sweep M d (some f) (List.replicate l 0) ys (some C)

theorem suffix (h : Sweep M d q (List.replicate l 0) ys (some C)) (le : j ≤ l) :
    ∃ f, Dist M d C f j := by
  induction l generalizing q ys with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact ⟨C,[],.nil _⟩
  | succ l ih =>
    rw [List.replicate_succ] at h
    cases h with
    | @cons f _ y r _ vs _ g t =>
      by_cases e : j = l + 1
      · subst j
        exact ⟨f,y::vs,by rw [List.replicate_succ]; exact .cons g t⟩
      · exact ih t (by omega)

theorem dist_unique (hb : M C 0 = some (!d,y,r))
    (g : Sweep M d q (List.replicate l 0) xs (some C))
    (h : Sweep M d q (List.replicate j 0) ys (some C)) : l = j := by
  induction l generalizing q xs ys j with
  | zero =>
    cases g
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.replicate_succ] at h
      cases h with
      | cons t _ => rw [hb] at t; simp at t
  | succ l ih =>
    rw [List.replicate_succ] at g
    cases g with
    | cons a b =>
      cases j with
      | zero =>
        cases h
        rw [hb] at a
        simp at a
      | succ j =>
        rw [List.replicate_succ] at h
        cases h with
        | cons c e =>
          rw [a] at c
          simp at c
          obtain ⟨rfl,rfl⟩ := c
          exact congrArg Nat.succ (ih b e)

variable [NeZero n]

def Chain (M : Tab n k) (d : Bool) (C : Fin n) : Prop :=
  ∃ a : Fin n → Fin n, Function.Bijective a ∧ a 0 = 0 ∧
    (∀ (i : Fin n) (h : i.val+1 < n), ∃ w, M (a i) 0 = some (d,w,some (a ⟨i.val+1,h⟩))) ∧
    ∀ i : Fin n, i.val+1 = n → a i = C

theorem chain (g : Sweep M d (some 0) (List.replicate (n-1) 0) xs (some C))
    (hb : M C 0 = some (!d,y,r)) : Chain M d C := by
  have ex (i : Fin n) : ∃ f, Dist M d C f (n-1-i.val) := suffix g (by omega)
  choose a ha using ex
  have inj : Function.Injective a := by
    intro i j eq
    obtain ⟨_,pi⟩ := ha i
    obtain ⟨_,pj⟩ := ha j
    rw [eq] at pi
    have := dist_unique hb pi pj
    exact Fin.ext (by omega)
  have sur := Finite.surjective_of_injective inj
  have identify {f : Fin n} {i : Fin n} (p : Dist M d C f (n-1-i.val)) : a i = f := by
    obtain ⟨j,rfl⟩ := sur f
    obtain ⟨_,pi⟩ := p
    obtain ⟨_,pj⟩ := ha j
    have := dist_unique hb pi pj
    rw [show i = j by omega]
  refine ⟨a,⟨inj,sur⟩,identify ⟨_,by simpa using g⟩,?_,?_⟩
  · intro i h
    let j : Fin n := ⟨i.val+1,h⟩
    obtain ⟨_,pi⟩ := ha i
    rw [show n-1-i.val = n-1-j.val+1 by dsimp [j]; omega, List.replicate_succ] at pi
    cases pi with
    | @cons _ _ w t _ vs _ z b =>
      cases t with
      | none => exact (nonempty b).elim
      | some f =>
        have eq : a j = f := identify ⟨vs,b⟩
        exact ⟨w,by rw [z]; change _ = some (d,w,some (a j)); rw [eq]⟩
  · intro i e
    apply identify
    rw [show n-1-i.val = 0 by omega]
    exact ⟨[],.nil _⟩

theorem other (g : Chain M d C) {f : Fin n} (ne : f ≠ C) :
    ∃ w t, M f 0 = some (d,w,some t) := by
  obtain ⟨a,bij,_,step,last⟩ := g
  obtain ⟨i,rfl⟩ := bij.surjective f
  have h : i.val+1 < n := by
    by_contra! le
    exact ne (last _ (by omega))
  obtain ⟨w,hw⟩ := step i h
  exact ⟨w,_,hw⟩

theorem unique_turn (g : Chain M d C) (f : Fin n) (w : Fin k) (t : Option (Fin n))
    (h : M f 0 = some (!d,w,t)) : f = C := by
  by_contra ne
  obtain ⟨_,_,p⟩ := other g ne
  rw [h] at p
  simp at p

theorem final_stop (g : Chain M d C) (hb : M C 0 = some (!d,y,some S))
    (h : Stopped M q 0) : q = none := by
  cases q with
  | none => rfl
  | some f =>
    change M f 0 = none at h
    by_cases eq : f = C
    · subst f; rw [hb] at h; contradiction
    · obtain ⟨_,_,p⟩ := other g eq
      rw [p] at h
      contradiction

/-- A maximal pair of initial runs forces every entry in the blank column
and exposes the portion rewritten by the second run. -/
theorem prepare {t : ℕ} {ts : List ℕ}
    (h : Runs M d (some 0) [] [] ((n-1)::(n+1)::t::ts)) :
    ∃ C S y pp uu, Chain M d C ∧ S ≠ C ∧ M C 0 = some (!d,y,some S) ∧
      pp.length = n-1 ∧ uu.length = n-1 ∧ Sweep M (!d) (some S) pp uu (some C) ∧
      Runs M d (some S) (0 :: y :: (uu.reverse ++ [y])) [] (t::ts) := by
  cases h with
  | @more _ _ _ _ _ vs _ _ pos sw₁ next =>
    simp only [readCells,List.take_nil,List.length_nil,Nat.sub_zero,List.nil_append] at sw₁
    simp only [headAt,List.drop_nil,List.headD_nil,List.append_nil] at next
    have hv : vs.length = n-1 := by rw [← lengths sw₁,List.length_replicate]
    have le : (0 :: vs.reverse).length ≤ n+1 := by simp [hv]
    cases next with
    | more _ sw₂ rest =>
      rw [full_read le,show n+1-(0::vs.reverse).length = 1 by simp [hv]; omega,
        List.replicate_one, List.cons_append] at sw₂
      rw [beyond le,List.drop_eq_nil_of_le (Nat.le_succ_of_le le),
        Bool.not_not,List.append_nil] at rest
      cases sw₂ with
      | @cons C _ y _ _ _ _ hb mid =>
        have ch := chain sw₁ hb
        obtain ⟨f,w,us,rfl,hr,b⟩ := last_cell mid
        obtain ⟨S,v,r,rfl,hd⟩ := first_cell rest
        have eq := unique_turn ch _ _ _ hr
        subst f
        rw [hb] at hr
        simp only [Option.some.injEq,Prod.mk.injEq,true_and] at hr
        obtain ⟨rfl,rfl⟩ := hr
        have ne : S ≠ C := by
          intro g
          subst S
          rw [hb] at hd
          simp at hd
        have hl : vs.reverse.length = n-1 := by simpa using hv
        refine ⟨C,S,y,vs.reverse,us,ch,ne,hb,hl,(lengths b).symm.trans hl,b,?_⟩
        simpa using rest

end Geometry
open Geometry

/-- Rigidity of the entire blank column, for any alphabet. -/
theorem blank_shape {n k : ℕ} [NeZero n] [NeZero k] (M : Tab n k) (d : Bool)
    {t : ℕ} {ts : List ℕ}
    (h : Runs M d (some 0) [] [] ((n-1)::(n+1)::t::ts)) : BlankSkeleton M d := by
  obtain ⟨C,S,y,_,_,⟨a,bij,az,step,last⟩,ne,hb,_⟩ := prepare h
  exact ⟨a,bij,az,step,C,S,y,ne,hb,last⟩

/-- The four forced lengths imply the state-count obstruction. -/
theorem four_shape {n : ℕ} (M : Tab n 2) [NeZero n] (d : Bool)
    (h : Runs M d (some 0) [] [] [n-1,n+1,2*n+1,2*n+2]) : 6 ≤ n ∧ Composite n := by
  obtain ⟨C,S,y,pp,uu,ch,hne,hb,hp,hu,sw₂,runs⟩ := prepare h
  have nz := C.isLt
  have le : (0 :: y :: (uu.reverse ++ [y])).length ≤ 2*n+1 := by simp [hu]; omega
  cases runs with
  | @more _ _ _ _ _ zz _ _ _ sw₃ rest =>
    rw [full_read le,show 2*n+1-(0 :: y :: (uu.reverse ++ [y])).length = n-1 by
      simp [hu]; omega, List.cons_append,List.cons_append] at sw₃
    have hz : zz.length = 2*n+1 := by rw [← lengths sw₃]; simp [hu]; omega
    rw [beyond le,List.drop_eq_nil_of_le (Nat.le_succ_of_le le),List.append_nil] at rest
    have eq : (0 :: zz.reverse).length = 2*n+2 := by simp [hz]
    cases rest with
    | more _ sw₄ done =>
      rw [full_read eq.le,eq,Nat.sub_self,List.replicate_zero,List.append_nil] at sw₄
      rw [beyond eq.le] at done
      cases done with
      | done stop =>
        simp only [headAt,List.drop_zero,List.headD_cons] at stop
        have hr := final_stop ch hb stop
        subst_vars
        cases sw₄ with
        | cons turn mid =>
          have tc := unique_turn ch _ _ _ turn
          subst_vars
          rw [hb] at turn
          simp at turn
          obtain ⟨rfl,rfl⟩ := turn
          exact fourNecessary hne hb (unique_turn ch) hp (by simpa using hu) sw₂ sw₃ mid

end Reversal
