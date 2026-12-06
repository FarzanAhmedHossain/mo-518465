import Mathlib

namespace NoCovering

/-- S(n) = n^(n+1) + (n+1)^(n+2). -/
def S (n : ℕ) : ℕ := n ^ (n + 1) + (n + 1) ^ (n + 2)

/-- S(n) ≡ 1 (mod n). -/
theorem S_modEq_one_self (n : ℕ) : S n ≡ 1 [MOD n] := by
  have h1 : n ^ (n + 1) ≡ 0 [MOD n] :=
    (Nat.modEq_zero_iff_dvd).2 (dvd_pow_self n (Nat.succ_ne_zero n))
  have h2 : (n + 1) ^ (n + 2) ≡ 1 [MOD n] := by
    have : n + 1 ≡ 1 [MOD n] := Nat.add_modEq_left
    simpa using this.pow (n + 2)
  simpa [S] using h1.add h2

/-- If m ∣ n then S(n) ≡ 1 (mod m). -/
theorem S_modEq_one_of_dvd {m n : ℕ} (h : m ∣ n) : S n ≡ 1 [MOD m] :=
  (S_modEq_one_self n).of_dvd h

/-- For every k and every modulus m, S(n) is congruent to a k-th power (namely 1^k)
modulo m whenever m ∣ n. -/
theorem S_kth_power_mod_of_dvd (k : ℕ) {m n : ℕ} (h : m ∣ n) :
    ∃ x : ℕ, x ^ k ≡ S n [MOD m] :=
  ⟨1, by simpa using (S_modEq_one_of_dvd h).symm⟩

/-- **No finite covering certificate exists.**
A covering certificate for exponent `k` would consist of a period `N > 0`, a threshold `n₀`,
and for each residue class `r` mod `N` a positive modulus `m r` such that for every
`n ≥ n₀` with `n % N = r`, `S n` is not congruent to any `k`-th power modulo `m r`.
No such data exists, for any `k` whatsoever. -/
theorem no_covering_certificate (k N n₀ : ℕ) (hN : 0 < N) (m : ℕ → ℕ) (hm : ∀ r, 0 < m r)
    (cert : ∀ n, n₀ ≤ n → ¬ ∃ x : ℕ, x ^ k ≡ S n [MOD m (n % N)]) : False := by
  set n := N * m 0 * (n₀ + 1) with hn
  have hge : n₀ ≤ n := by
    have h1 : 1 ≤ N * m 0 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hN.ne' (hm 0).ne')
    calc n₀ ≤ n₀ + 1 := Nat.le_succ _
      _ = 1 * (n₀ + 1) := (one_mul _).symm
      _ ≤ N * m 0 * (n₀ + 1) := Nat.mul_le_mul_right _ h1
  have hr : n % N = 0 := by
    rw [hn, mul_assoc]; exact Nat.mul_mod_right _ _
  have hd : m 0 ∣ n := ⟨N * (n₀ + 1), by rw [hn]; ring⟩
  apply cert n hge
  rw [hr]
  exact S_kth_power_mod_of_dvd k hd

/-- Stronger form: for any finite set of positive moduli, there are arbitrarily large `n`
such that `S n` is congruent to a `k`-th power modulo every one of them simultaneously. -/
theorem simultaneous_kth_power (k : ℕ) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (B : ℕ) :
    ∃ n, B ≤ n ∧ ∀ m ∈ M, ∃ x : ℕ, x ^ k ≡ S n [MOD m] := by
  have hP : 0 < ∏ m ∈ M, m := Finset.prod_pos hM
  refine ⟨(∏ m ∈ M, m) * (B + 1), ?_, fun m hm => ?_⟩
  · calc B ≤ B + 1 := Nat.le_succ _
      _ = 1 * (B + 1) := (one_mul _).symm
      _ ≤ (∏ m ∈ M, m) * (B + 1) := Nat.mul_le_mul_right _ hP
  · exact S_kth_power_mod_of_dvd k
      (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun m => m) hm) _)

end NoCovering
