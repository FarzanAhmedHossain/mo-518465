import MO518465.Defs

namespace MO518465

theorem small_cases (n : ℕ) (h1 : 2 ≤ n) (h2 : n < 200) : ¬ IsSquare (S n) := by
  have key : ∀ n < 200, 2 ≤ n → Nat.sqrt (S n) * Nat.sqrt (S n) ≠ S n := by decide +kernel
  rintro ⟨y, hy⟩
  apply key n h2 h1
  rw [hy, Nat.sqrt_eq]

end MO518465
