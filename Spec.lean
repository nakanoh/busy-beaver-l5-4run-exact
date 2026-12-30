module
public import Model

@[expose] public section
namespace Reversal

def U (n m : ℕ) : ℕ :=
  if m = 0 then 0 else if m = 1 then n else
    let h := m / 2
    if m % 2 = 0 then h*(h+1)*n + 2*h*(h-1) - 1
    else h*(h+2)*n + 2*h^2

def ideal (a b c w : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [w+c]
  | j+2 => (w+a) :: ideal b a c (w+a+1) (j+1)

end Reversal
