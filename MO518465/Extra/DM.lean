import Mathlib

namespace MO518465KDivDM

def S (n : ℕ) : ℕ := n ^ (n + 1) + (n + 1) ^ (n + 2)

/-- Statement "x^p + y^p = z^r has no non-trivial primitive solution" in the sense of
Darmon–Merel (trivial means `x*y*z ∈ {0, 1, -1}`). -/
def NoNontrivPrimitive (p r : ℕ) : Prop :=
  ∀ x y z : ℤ, (∀ d : ℤ, d ∣ x → d ∣ y → d ∣ z → IsUnit d) →
    x ^ p + y ^ p = z ^ r → x * y * z = 0 ∨ x * y * z = 1 ∨ x * y * z = -1

/-- Darmon–Merel, Main Theorem part 2 (with Fermat n=4 and Poonen n=5,6,9):
`x^p + y^p = z^2` has no non-trivial primitive solution for `p ≥ 4`. Taken as hypothesis. -/
def DM2 : Prop := ∀ p : ℕ, 4 ≤ p → NoNontrivPrimitive p 2
/-- Darmon–Merel, Main Theorem part 3 (conditional there on modularity of all elliptic curves
over ℚ, now a theorem of Breuil–Conrad–Diamond–Taylor): `x^p+y^p=z^3`, `p ≥ 3`. -/
def DM3 : Prop := ∀ p : ℕ, 3 ≤ p → NoNontrivPrimitive p 3

/-- Generic reduction: `Y^k = X^k + Z^r` with `k` odd, `X, Z` coprime and `≥ 2` gives a
non-trivial primitive solution `(Y, -X, Z)` of `x^k + y^k = z^r`. -/
lemma generic (k r Y X Z : ℕ) (hk : Odd k) (hX : 2 ≤ X) (hZ : 2 ≤ Z) (hXZ : Nat.Coprime X Z)
    (h : Y ^ k = X ^ k + Z ^ r) (H : NoNontrivPrimitive k r) : False := by
  have hY : 2 ≤ Y := by
    by_contra hY; push Not at hY
    have hk1 : 1 ≤ k := hk.pos
    have h1 : Y ^ k ≤ 1 := by
      calc Y ^ k ≤ 1 ^ k := Nat.pow_le_pow_left (by omega) _
        _ = 1 := one_pow _
    have h2 : 2 ≤ X ^ k := le_trans hX (Nat.le_self_pow (by omega) _)
    omega
  have hcop : IsCoprime (X : ℤ) (Z : ℤ) := Nat.isCoprime_iff_coprime.mpr hXZ
  have hprim : ∀ d : ℤ, d ∣ (Y : ℤ) → d ∣ -(X : ℤ) → d ∣ (Z : ℤ) → IsUnit d := by
    intro d _ h2 h3
    exact hcop.isUnit_of_dvd' (by simpa using h2) h3
  have heq : (Y : ℤ) ^ k + (-(X : ℤ)) ^ k = (Z : ℤ) ^ r := by
    rw [hk.neg_pow]
    have := congrArg (fun x : ℕ => (x : ℤ)) h; push_cast at this; linarith
  have hY' : (2 : ℤ) ≤ Y := by exact_mod_cast hY
  have hX' : (2 : ℤ) ≤ X := by exact_mod_cast hX
  have hZ' : (2 : ℤ) ≤ Z := by exact_mod_cast hZ
  have hprod : (Y : ℤ) * -(X : ℤ) * (Z : ℤ) ≤ -8 := by
    have : (8 : ℤ) ≤ (Y : ℤ) * X * Z := by
      have a : (4 : ℤ) ≤ (Y : ℤ) * X := by nlinarith
      nlinarith
    nlinarith
  rcases H _ _ _ hprim heq with h | h | h <;> omega

lemma cop_pow (n a b : ℕ) : Nat.Coprime ((n + 1) ^ a) (n ^ b) := by
  apply Nat.Coprime.pow; simp

/-- Case `k ∣ n+2`, `n` odd, `k ≥ 5` odd: impossible given Darmon–Merel (z^2). -/
theorem caseA_odd (n y k m : ℕ) (hn : 2 ≤ n) (hk : Odd k) (hk5 : 5 ≤ k) (hmk : m * k = n + 2)
    (hodd : Odd n) (h : S n = y ^ k) (H : DM2) : False := by
  obtain ⟨j, hj⟩ := hodd
  have hm : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with h0 | h0 <;> [simp [h0] at hmk; exact h0]
  refine generic k 2 y ((n + 1) ^ m) (n ^ (j + 1)) hk ?_ ?_ ?_ ?_ (H k (by omega))
  · calc 2 ≤ n + 1 := by omega
      _ ≤ (n + 1) ^ m := Nat.le_self_pow (by omega) _
  · calc 2 ≤ n := hn
      _ ≤ n ^ (j + 1) := Nat.le_self_pow (by omega) _
  · exact cop_pow n m (j + 1)
  · rw [← h, S, ← pow_mul, ← pow_mul, hmk]
    have : (j + 1) * 2 = n + 1 := by omega
    rw [this]; ring

/-- Case `k ∣ n+2`, `3 ∣ n+1`, `k ≥ 3` odd: impossible given Darmon–Merel (z^3). -/
theorem caseA_three (n y k m : ℕ) (hn : 2 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) (hmk : m * k = n + 2)
    (h3 : 3 ∣ n + 1) (h : S n = y ^ k) (H : DM3) : False := by
  obtain ⟨j, hj⟩ := h3
  have hm : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with h0 | h0 <;> [simp [h0] at hmk; exact h0]
  have hj1 : 1 ≤ j := by omega
  refine generic k 3 y ((n + 1) ^ m) (n ^ j) hk ?_ ?_ ?_ ?_ (H k hk3)
  · calc 2 ≤ n + 1 := by omega
      _ ≤ (n + 1) ^ m := Nat.le_self_pow (by omega) _
  · calc 2 ≤ n := hn
      _ ≤ n ^ j := Nat.le_self_pow (by omega) _
  · exact cop_pow n m j
  · rw [← h, S, ← pow_mul, ← pow_mul, hmk]
    have : j * 3 = n + 1 := by omega
    rw [this]; ring

lemma cop_pow' (n a b : ℕ) : Nat.Coprime (n ^ a) ((n + 1) ^ b) := (cop_pow n b a).symm

/-- Case `k ∣ n+1`, `n` even, `k ≥ 5` odd: impossible given Darmon–Merel (z^2). -/
theorem caseB_even (n y k l : ℕ) (hn : 2 ≤ n) (hk : Odd k) (hk5 : 5 ≤ k) (hlk : l * k = n + 1)
    (hev : Even n) (h : S n = y ^ k) (H : DM2) : False := by
  obtain ⟨j, hj⟩ := hev
  have hl : 1 ≤ l := by rcases Nat.eq_zero_or_pos l with h0 | h0 <;> [simp [h0] at hlk; exact h0]
  refine generic k 2 y (n ^ l) ((n + 1) ^ (j + 1)) hk ?_ ?_ ?_ ?_ (H k (by omega))
  · calc 2 ≤ n := hn
      _ ≤ n ^ l := Nat.le_self_pow (by omega) _
  · calc 2 ≤ n + 1 := by omega
      _ ≤ (n + 1) ^ (j + 1) := Nat.le_self_pow (by omega) _
  · exact cop_pow' n l (j + 1)
  · rw [← h, S, ← pow_mul, ← pow_mul, hlk]
    have : (j + 1) * 2 = n + 2 := by omega
    rw [this]

/-- Case `k ∣ n+1`, `3 ∣ n+2`, `k ≥ 3` odd: impossible given Darmon–Merel (z^3). -/
theorem caseB_three (n y k l : ℕ) (hn : 2 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) (hlk : l * k = n + 1)
    (h3 : 3 ∣ n + 2) (h : S n = y ^ k) (H : DM3) : False := by
  obtain ⟨j, hj⟩ := h3
  have hl : 1 ≤ l := by rcases Nat.eq_zero_or_pos l with h0 | h0 <;> [simp [h0] at hlk; exact h0]
  have hj1 : 1 ≤ j := by omega
  refine generic k 3 y (n ^ l) ((n + 1) ^ j) hk ?_ ?_ ?_ ?_ (H k hk3)
  · calc 2 ≤ n := hn
      _ ≤ n ^ l := Nat.le_self_pow (by omega) _
  · calc 2 ≤ n + 1 := by omega
      _ ≤ (n + 1) ^ j := Nat.le_self_pow (by omega) _
  · exact cop_pow' n l j
  · rw [← h, S, ← pow_mul, ← pow_mul, hlk]
    have : j * 3 = n + 2 := by omega
    rw [this]

end MO518465KDivDM

#print axioms MO518465KDivDM.caseA_odd
#print axioms MO518465KDivDM.caseA_three
#print axioms MO518465KDivDM.caseB_even
#print axioms MO518465KDivDM.caseB_three
