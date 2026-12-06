import Mathlib

namespace MO518465KDiv

def S (n : ℕ) : ℕ := n ^ (n + 1) + (n + 1) ^ (n + 2)

lemma binom_three (u : ℤ) : ∀ M : ℕ, ∃ t : ℤ,
    (1 + u) ^ M = 1 + (M : ℤ) * u + ((M.choose 2 : ℕ) : ℤ) * u ^ 2 + t * u ^ 3 := by
  intro M
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(M.choose 2 : ℤ) + t + t * u, ?_⟩
    rw [pow_succ, ht, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; ring

lemma two_choose (P : ℕ) : 2 * (P + 1).choose 2 = (P + 1) * P := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring


/-- For `N = 2(P+1)` with `P ≥ 1`: `N^3` does not divide `(N-1)^N - 1`. -/
lemma not_cube_dvd (P : ℕ) (hP : 1 ≤ P) :
    ¬ ((2 * (P : ℤ) + 2) ^ 3 ∣ (2 * (P : ℤ) + 1) ^ (2 * (P + 1)) - 1) := by
  intro h
  set u : ℤ := 4 * (P : ℤ) * ((P : ℤ) + 1) with hu
  have hsq : (2 * (P : ℤ) + 1) ^ (2 * (P + 1)) = (1 + u) ^ (P + 1) := by
    rw [pow_mul]; congr 1; rw [hu]; ring
  obtain ⟨t, ht⟩ := binom_three u (P + 1)
  have hc : (2 : ℤ) * (((P + 1).choose 2 : ℕ) : ℤ) = ((P : ℤ) + 1) * P := by
    have := two_choose P; exact_mod_cast this
  rw [hsq, ht] at h
  -- remove the terms divisible by N^3
  have h2 : (2 * (P : ℤ) + 2) ^ 3 ∣ ((((P + 1).choose 2 : ℕ) : ℤ)) * u ^ 2 + t * u ^ 3 := by
    refine ⟨(P : ℤ) ^ 3 + 8 * t * (P : ℤ) ^ 3, ?_⟩
    have e : ((((P + 1).choose 2 : ℕ) : ℤ)) * u ^ 2
        = (2 * (((P + 1).choose 2 : ℕ) : ℤ)) * (8 * (P : ℤ) ^ 2 * ((P : ℤ) + 1) ^ 2) := by
      rw [hu]; ring
    rw [e, hc, hu]; ring
  have h3 : (2 * (P : ℤ) + 2) ^ 3 ∣ ((P + 1 : ℕ) : ℤ) * u := by
    have := dvd_sub h h2
    have e : (1 + ((P + 1 : ℕ) : ℤ) * u + (((P + 1).choose 2 : ℕ) : ℤ) * u ^ 2 + t * u ^ 3 - 1)
        - ((((P + 1).choose 2 : ℕ) : ℤ) * u ^ 2 + t * u ^ 3) = ((P + 1 : ℕ) : ℤ) * u := by ring
    rwa [e] at this
  -- N^3 = 4(P+1)^2 * (2(P+1)),  (P+1) u = 4 (P+1)^2 * P
  have h4 : (4 * ((P : ℤ) + 1) ^ 2) * (2 * ((P : ℤ) + 1)) ∣ (4 * ((P : ℤ) + 1) ^ 2) * P := by
    have e1 : (2 * (P : ℤ) + 2) ^ 3 = (4 * ((P : ℤ) + 1) ^ 2) * (2 * ((P : ℤ) + 1)) := by ring
    have e2 : ((P + 1 : ℕ) : ℤ) * u = (4 * ((P : ℤ) + 1) ^ 2) * P := by rw [hu]; push_cast; ring
    rwa [e1, e2] at h3
  have hne : (4 * ((P : ℤ) + 1) ^ 2) ≠ 0 := by positivity
  have h5 := (mul_dvd_mul_iff_left hne).mp h4
  have hPpos : (0 : ℤ) < P := by exact_mod_cast hP
  have := Int.le_of_dvd hPpos h5
  linarith

/-- Case `k ∣ n+2`, sub-case `y - (n+1)^m = 1`: impossible (no hypothesis on `k` needed). -/
theorem caseA_d_one (n m k : ℕ) (hn : 2 ≤ n) (hmk : m * k = n + 2) :
    S n ≠ ((n + 1) ^ m + 1) ^ k := by
  intro hS
  have hm0 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  -- integer form of the equation
  have hZ : (n : ℤ) ^ (n + 1) + ((n : ℤ) + 1) ^ (n + 2) = (((n : ℤ) + 1) ^ m + 1) ^ k := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hS; simp only [S] at this; push_cast at this; exact this
  -- Y^k - 1 is divisible by (n+1)^m
  have hY : ((n : ℤ) + 1) ^ m ∣ (((n : ℤ) + 1) ^ m + 1) ^ k - 1 := by
    have := sub_dvd_pow_sub_pow (((n : ℤ) + 1) ^ m + 1) 1 k
    simpa using this
  -- Step 1: n is odd
  have hodd : Odd n := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have h1 : ((n : ℤ) + 1) ∣ (n : ℤ) ^ (n + 1) + 1 := by
      have := sub_dvd_pow_sub_pow (n : ℤ) (-1) (n + 1)
      have hp : (-1 : ℤ) ^ (n + 1) = -1 := by
        rw [pow_succ, hev.neg_one_pow]; ring
      rw [hp] at this; simpa [sub_neg_eq_add] using this
    have h2 : ((n : ℤ) + 1) ∣ (n : ℤ) ^ (n + 1) - 1 := by
      have a := dvd_trans (dvd_pow_self ((n : ℤ) + 1) (by omega)) hY
      have b : ((n : ℤ) + 1) ∣ ((n : ℤ) + 1) ^ (n + 2) := dvd_pow_self _ (by omega)
      have := dvd_sub a b
      rw [← hZ] at this
      have e : (n : ℤ) ^ (n + 1) + ((n : ℤ) + 1) ^ (n + 2) - 1 - ((n : ℤ) + 1) ^ (n + 2)
          = (n : ℤ) ^ (n + 1) - 1 := by ring
      rwa [e] at this
    have h3 := dvd_sub h1 h2
    have e : (n : ℤ) ^ (n + 1) + 1 - ((n : ℤ) ^ (n + 1) - 1) = 2 := by ring
    rw [e] at h3
    have := Int.le_of_dvd (by norm_num) h3
    omega
  have hmodd : Odd m := by
    have : Odd (m * k) := by rw [hmk]; exact hodd.add_even even_two
    exact (Nat.odd_mul.mp this).1
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · -- m = 1, k = n + 2
    have hm1 : m = 1 := by
      rcases hmodd with ⟨j, hj⟩; omega
    subst hm1
    have hk : k = n + 2 := by omega
    subst hk
    have e : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    rw [pow_one, e] at hZ
    have a1 : ((n : ℤ) + 1) ^ (n + 1) ≤ ((n : ℤ) + 2) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have a2 : (n : ℤ) ^ (n + 1) < ((n : ℤ) + 2) ^ (n + 1) :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    have e2 : ((n : ℤ) + 2) ^ (n + 2) = ((n : ℤ) + 2) * ((n : ℤ) + 2) ^ (n + 1) := by ring
    have e3 : ((n : ℤ) + 1) ^ (n + 2) = ((n : ℤ) + 1) * ((n : ℤ) + 1) ^ (n + 1) := by ring
    rw [e2, e3] at hZ
    have hn0 : (0 : ℤ) ≤ n := by positivity
    nlinarith
  · -- m ≥ 3: work modulo (n+1)^3
    obtain ⟨j, hj⟩ := hodd
    have hP : 1 ≤ j := by omega
    have hN : (n : ℤ) + 1 = 2 * (j : ℤ) + 2 := by rw [hj]; push_cast; ring
    have hn' : (n : ℤ) = 2 * (j : ℤ) + 1 := by rw [hj]; push_cast; ring
    have c1 : ((n : ℤ) + 1) ^ 3 ∣ (((n : ℤ) + 1) ^ m + 1) ^ k - 1 :=
      dvd_trans (pow_dvd_pow _ hm3) hY
    have c2 : ((n : ℤ) + 1) ^ 3 ∣ ((n : ℤ) + 1) ^ (n + 2) := pow_dvd_pow _ (by omega)
    have c3 := dvd_sub c1 c2
    rw [← hZ] at c3
    have e : (n : ℤ) ^ (n + 1) + ((n : ℤ) + 1) ^ (n + 2) - 1 - ((n : ℤ) + 1) ^ (n + 2)
        = (n : ℤ) ^ (n + 1) - 1 := by ring
    rw [e] at c3
    have e4 : n + 1 = 2 * (j + 1) := by omega
    rw [e4, hN, hn'] at c3
    exact not_cube_dvd j hP c3

end MO518465KDiv

#print axioms MO518465KDiv.caseA_d_one

