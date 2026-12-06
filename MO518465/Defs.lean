import Mathlib

namespace MO518465

/-- `S n = n^(n+1) + (n+1)^(n+2)`. -/
def S (n : ℕ) : ℕ := n ^ (n + 1) + (n + 1) ^ (n + 2)

/-- The auxiliary equation produced by the factorisation step. -/
def AuxEq (n N D F T : ℕ) : Prop :=
  (N = if n % 2 = 0 then n else n + 1) ∧
  T ^ 2 = (if n % 2 = 0 then (n + 1) ^ (n + 2) else n ^ (n + 1)) ∧
  D * F = N ∧ Nat.Coprime D F ∧ Even F ∧
  ((F : ℤ) ^ (N + 1) - 4 * (D : ℤ) ^ (N + 1)).natAbs = 4 * T

end MO518465
