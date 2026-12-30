module
public import Spec

/-!
The linear weight of a blank extension is the number of sweeps that
can benefit from it. The final blank path has weight one and has its
own capacity c, disjoint from the two turning capacities.
-/

@[expose] public section
namespace Reversal

variable {a b c n m j : ℕ}

theorem U_zero (n : ℕ) : U n 0 = 0 := rfl

theorem U_one (n : ℕ) : U n 1 = n := rfl

theorem U_even (n h : ℕ) (hh : 1 ≤ h) :
    U n (2*h) = h*(h+1)*n + 2*h*(h-1) - 1 := by
  simp only [U, ite_eq_right (show 2*h ≠ 0 by omega), ite_eq_right (show 2*h ≠ 1 by omega),
    show 2*h/2 = h by omega, show 2*h%2 = 0 by omega, ite_true]

theorem U_odd (n h : ℕ) (hh : 1 ≤ h) :
    U n (2*h+1) = h*(h+2)*n + 2*h^2 := by
  simp only [U, ite_eq_right (show 2*h+1 ≠ 0 by omega), ite_eq_right (show 2*h+1 ≠ 1 by omega),
    show (2*h+1)/2 = h by omega, ite_eq_right (show (2*h+1)%2 ≠ 0 by omega)]

theorem U_two (n : ℕ) : U n 2 = 2*n-1 := rfl
theorem U_three (n : ℕ) : U n 3 = 3*n+2 := rfl
theorem U_four (n : ℕ) : U n 4 = 6*n+3 := by
  rw [show 4 = 2*2 by rfl, U_even n 2 (by decide)]
  omega

theorem U_step (n : ℕ) (hm : 2 ≤ m) : U n m < U n (m+1) := by
  let j := m/2-1
  have e : m = 2*(j+1) ∨ m = 2*(j+1)+1 := by unfold j; omega
  rcases e with e|e
  · rw [e, U_even n _ (by omega), U_odd n _ (by omega), Nat.add_sub_cancel]
    have g : (j+1)*(j+1+2)*n + 2*(j+1)^2 =
        (j+1)*(j+1+1)*n + 2*(j+1)*j + ((j+1)*n + 2*j + 2) := by grind
    omega
  · rw [e, show 2*(j+1)+1+1 = 2*(j+2) by omega, U_odd n _ (by omega),
      U_even n _ (by omega), show j+2-1 = j+1 by omega]
    have g : (j+2)*(j+2+1)*n + 2*(j+2)*(j+1) =
        (j+1)*(j+1+2)*n + 2*(j+1)^2 + ((j+3)*n + 2*j + 2) := by grind
    omega

theorem U_mono (hn : 1 ≤ n) (h : j ≤ m) : U n j ≤ U n m := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    apply Nat.le_trans ih
    by_cases hi : 2 ≤ i
    · exact Nat.le_of_lt (U_step _ hi)
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · rw [U_zero, U_one]; omega
    · rw [U_one, U_two]; omega

theorem U_strict (hn : 1 ≤ n) (hm : 3 ≤ m) (h : j < m) : U n j < U n m := by
  cases m with
  | zero => omega
  | succ m => exact Nat.lt_of_le_of_lt (U_mono hn (show j ≤ m by omega)) (U_step _ (by omega))

theorem ideal_pair (a b c w j : ℕ) :
    (ideal a b c w (j+3)).sum = w+a + (w+a+1+b +
      (ideal a b c (w+a+1+b+1) (j+1)).sum) := by
  rw [ideal, List.sum_cons, ideal, List.sum_cons]

theorem ideal_odd (a b c w j : ℕ) :
    (ideal a b c w (2*j+1)).sum =
      (2*j+1)*w + j*(2*j+1) + j*(j+2)*a + j*(j+1)*b + c := by
  induction j generalizing w with
  | zero => simp [ideal]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+3 by omega, ideal_pair, ih]
    grind

theorem ideal_even (a b c w j : ℕ) :
    (ideal a b c w (2*(j+1))).sum =
      2*(j+1)*w + (j+1)*(2*j+1) + (j+1)*(j+2)*a + j*(j+2)*b + c := by
  induction j generalizing w with
  | zero => simp [ideal]; omega
  | succ j ih =>
    rw [show 2*(j+1+1) = (2*j+1)+3 by omega, ideal_pair, show 2*j+1+1 = 2*(j+1) by omega, ih]
    grind

/-- Split P into the common weight Q and the extra weight D on a.
A lost unit of common capacity costs at least two, so allocating one
unit to the final run (weight one) is strictly suboptimal. -/
theorem weight_bound (a b c n E Q D : ℕ) (hq : 2 ≤ Q) (hd : 1 ≤ D)
    (ha : a < n) (hc : a+b+c ≤ n) :
    E + (Q+D)*a + Q*b + c ≤ E + Q*n + D*(n-1) ∧
    (E + (Q+D)*a + Q*b + c = E + Q*n + D*(n-1) → a=n-1 ∧ b=1 ∧ c=0) := by
  have h1 := Nat.mul_le_mul_left Q hc
  have h2 := Nat.mul_le_mul_left D (show a ≤ n-1 by omega)
  have h3 := Nat.mul_le_mul_right c hq
  rw [Nat.mul_add] at h1
  rw [Nat.add_mul, Nat.mul_add Q a b] at *
  constructor
  · omega
  · intro h
    have eq₁ : Q*(a+b) = Q*n := by rw [Nat.mul_add]; omega
    have eq₂ : D*a = D*(n-1) := by omega
    have ab := Nat.eq_of_mul_eq_mul_left (by omega) eq₁
    have an := Nat.eq_of_mul_eq_mul_left (by omega) eq₂
    omega

theorem ideal_bound (hm : 3 ≤ m) (ha : a < n) (hc : a+b+c ≤ n) :
    (ideal a b c 0 m).sum ≤ U n m ∧
    ((ideal a b c 0 m).sum = U n m → a=n-1 ∧ b=1 ∧ c=0) := by
  cases n with
  | zero => omega
  | succ n =>
    let j := m / 2
    have e : m = 2*j+1 ∨ m = 2*((j-1)+1) := by unfold j; omega
    rcases e with e|e
    · have hj : 1 ≤ j := by omega
      have q : 2 ≤ j*(j+1) := by
        have := Nat.mul_le_mul_right (j+1) hj
        omega
      have target : U (n+1) (2*j+1) =
          j*(2*j+1) + j*(j+1)*(n+1) + j*((n+1)-1) := by
        rw [U_odd _ _ hj, Nat.add_sub_cancel]
        grind
      rw [e, target, ideal_odd, Nat.mul_zero, Nat.zero_add,
        show j*(j+2) = j*(j+1) + j by grind]
      exact weight_bound _ _ _ _ _ _ _ q hj ha hc
    · let i := j-1
      have hi : 1 ≤ i := by unfold i; omega
      have q : 2 ≤ i*(i+2) := by
        have := Nat.mul_le_mul_right (i+2) hi
        omega
      have target : U (n+1) (2*(i+1)) =
          (i+1)*(2*i+1) + i*(i+2)*(n+1) + (i+2)*((n+1)-1) := by
        rw [U_even _ _ (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
        have eq : (i+1)*(i+1+1)*(n+1) + 2*(i+1)*i =
            (i+1)*(2*i+1) + i*(i+2)*(n+1) + (i+2)*n + 1 := by grind
        omega
      change m = 2*(i+1) at e
      rw [e, target, ideal_even, Nat.mul_zero, Nat.zero_add,
        show (i+1)*(i+2) = i*(i+2) + (i+2) by grind]
      exact weight_bound _ _ _ _ _ _ _ q (by omega) ha hc

end Reversal
