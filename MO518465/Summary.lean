import MO518465.Main
import MO518465.OddLarge

namespace MO518465

/-- Everything proved so far about `n^(n+1) + (n+1)^(n+2) = y^k`:
any solution other than `(1, 3, 2)` has `k` odd and every prime factor `p` of `k`
satisfies `3 * p ≤ n` (in particular `n ≥ 9`). -/
theorem summary (n y k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) :
    (n = 1 ∧ y = 3 ∧ k = 2) ∨ (Odd k ∧ ∀ p, p.Prime → p ∣ k → 3 * p ≤ n) := by
  rcases Nat.even_or_odd k with he | ho
  · exact Or.inl (even_exponent n y k hn he hk h)
  · refine Or.inr ⟨ho, fun p hp hpk => ?_⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hpk)
    exact OddLarge.odd_prime_factor_bound n y k p hn hp hp2 hpk h

end MO518465

#print axioms MO518465.summary
