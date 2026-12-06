import MO518465.Reduction
import MO518465.Analytic
import MO518465.SmallCases

namespace MO518465

theorem square_iff (n : ℕ) (hn : 1 ≤ n) : IsSquare (S n) ↔ n = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra hne
    have h2 : 2 ≤ n := by omega
    by_cases hsmall : n < 200
    · exact small_cases n h2 hsmall ⟨y, hy⟩
    · obtain ⟨N, D, F, T, hA⟩ := reduction n y h2 (by rw [hy]; ring)
      have hN : 200 ≤ N := by
        have := hA.1; split_ifs at this <;> omega
      exact no_large_solution n N D F T hN hA
  · rintro rfl; exact ⟨3, by decide⟩

/-- The original equation has no solution with `k` even except `(n, y, k) = (1, 3, 2)`. -/
theorem even_exponent (n y k : ℕ) (hn : 1 ≤ n) (hk : Even k) (hk2 : 2 ≤ k)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : n = 1 ∧ y = 3 ∧ k = 2 := by
  obtain ⟨m, rfl⟩ := hk
  have hm : 1 ≤ m := by omega
  have hsq : IsSquare (S n) := ⟨y ^ m, by unfold S; rw [h]; ring⟩
  have hn1 : n = 1 := (square_iff n hn).1 hsq
  subst hn1
  have h9 : (y ^ m) ^ 2 = 3 ^ 2 := by
    rw [← pow_mul, mul_two]; norm_num at h; omega
  have h3 : y ^ m = 3 := Nat.pow_left_injective (by norm_num) h9
  have hy : y ≤ 3 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ m := Nat.pow_le_pow_right (by
          rcases Nat.eq_zero_or_pos y with h0 | h0
          · subst h0; rw [zero_pow (by omega)] at h3; omega
          · exact h0) hm
      _ = 3 := h3
  interval_cases y
  · rw [zero_pow (by omega)] at h3; omega
  · simp at h3
  · rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m; simp at h3
    · have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      omega
  · rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m; simp
    · have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      omega

end MO518465

#print axioms MO518465.square_iff
#print axioms MO518465.even_exponent
