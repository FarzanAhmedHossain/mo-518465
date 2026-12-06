import Mathlib

/-!
# Odd prime exponents `k > n/2`

We prove: if `k` is an odd prime with `n < 2 * k` and `n ≥ 1`, then
`n^(n+1) + (n+1)^(n+2)` is not a `k`-th power.
-/

namespace MO518465.OddLarge

/-- The `k`-th power map is injective on units of `ZMod m` when `gcd(k, φ(m)) = 1`. -/
lemma zmod_pow_inj {m k : ℕ} [NeZero m] (hk : Nat.Coprime k m.totient) {x a : ZMod m}
    (hx : IsUnit x) (ha : IsUnit a) (h : x ^ k = a ^ k) : x = a := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := ha
  have hc : (Nat.card (ZMod m)ˣ).Coprime k := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; exact hk.symm
  have h' : (powCoprime hc) u = (powCoprime hc) w := by
    rw [powCoprime_apply, powCoprime_apply]
    apply Units.ext; push_cast; exact h
  rw [(powCoprime hc).injective h']

/-- If `k` is an odd prime and `m < 2k`, `m ≥ 1`, then `k ∤ φ(m)`. -/
lemma not_dvd_totient {k m : ℕ} (hk : k.Prime) (hk2 : k ≠ 2) (hm : 1 ≤ m) (hmk : m ≤ 2 * k) :
    ¬ k ∣ m.totient := by
  intro hd
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hlt : m.totient < 2 * k := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have := Nat.totient_lt m h1; omega
    · have : m = 1 := by omega
      subst this; simp at hd; exact absurd hd (Nat.Prime.one_lt hk).ne'
  obtain ⟨c, hc⟩ := hd
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  subst hc1
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  rcases Nat.lt_or_ge 2 m with h3 | h3
  · have he := Nat.totient_even h3
    rw [hc, mul_one] at he
    exact (Nat.not_even_iff_odd.mpr hkodd) he
  · have hk1 : k = 1 := by interval_cases m <;> simp_all
    exact hk.one_lt.ne' hk1

lemma coprime_of_not_dvd {k m : ℕ} (hk : k.Prime) (h : ¬ k ∣ m) : Nat.Coprime k m :=
  (Nat.Prime.coprime_iff_not_dvd hk).mpr h

/-- Congruence modulo `n`: `y ≡ 1`. -/
lemma y_mod_n (n y k : ℕ) (hn : 2 ≤ n) (hk0 : k ≠ 0) (hk : Nat.Coprime k n.totient)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : (y : ZMod n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : ((y : ZMod n)) ^ k = 1 := by
    have := congrArg (fun z : ℕ => (z : ZMod n)) h
    simp only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, Nat.cast_one] at this
    rw [← this]; simp
  have hu : IsUnit (y : ZMod n) := (isUnit_pow_iff hk0).mp (by rw [h1]; exact isUnit_one)
  exact zmod_pow_inj hk hu isUnit_one (by rw [h1, one_pow])

/-- Congruence modulo `(n+1)^2`: `y ≡ (-1)^(n+1)`. -/
lemma y_mod_t2 (n y k : ℕ) (hk0 : k ≠ 0) (hkodd : Odd k)
    (hk : Nat.Coprime k ((n + 1) * (n + 1)).totient)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) :
    (y : ZMod ((n + 1) * (n + 1))) = (-1) ^ (n + 1) := by
  set M := (n + 1) * (n + 1) with hM
  have : NeZero M := ⟨by positivity⟩
  -- (n+1)^2 ∣ n^(n+1) - (-1)^(n+1)
  have hd : ((n + 1 : ℕ) : ℤ) ^ (1 + 1) ∣ (n : ℤ) ^ (n + 1) ^ 1 - (-1) ^ (n + 1) ^ 1 :=
    dvd_sub_pow_of_dvd_sub (p := n + 1) (by push_cast; ring_nf; exact dvd_refl _) 1
  simp only [pow_one] at hd
  have hA : ((n : ZMod M)) ^ (n + 1) = (-1) ^ (n + 1) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ (n + 1) - (-1) ^ (n + 1)) M).mpr
      (by rw [hM]; push_cast; rw [← pow_two]; exact hd)
    push_cast at this
    exact sub_eq_zero.mp this
  have hB : ((n + 1 : ℕ) : ZMod M) ^ (n + 2) = 0 := by
    have : ((M : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
    rw [hM] at this
    calc ((n + 1 : ℕ) : ZMod M) ^ (n + 2)
        = (((n + 1) * (n + 1) : ℕ) : ZMod M) * ((n + 1 : ℕ) : ZMod M) ^ n := by
          push_cast; ring
      _ = 0 := by rw [this, zero_mul]
  have h1 : ((y : ZMod M)) ^ k = (-1) ^ (n + 1) := by
    have := congrArg (fun z : ℕ => (z : ZMod M)) h
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
    rw [← this, hA]
    have hB' : ((n : ZMod M) + 1) ^ (n + 2) = 0 := by simpa using hB
    rw [hB', add_zero]
  have hunit : IsUnit ((-1 : ZMod M) ^ (n + 1)) := (isUnit_neg_one (α := ZMod M)).pow _
  have hu : IsUnit (y : ZMod M) := (isUnit_pow_iff hk0).mp (by rw [h1]; exact hunit)
  apply zmod_pow_inj hk hu hunit
  rw [h1, ← pow_mul, mul_comm, pow_mul, hkodd.neg_one_pow]


/-- The raw congruence `y^k ≡ (-1)^(n+1) (mod (n+1)^2)`. -/
lemma ypow_mod_t2 (n y k : ℕ) (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) :
    ((y : ZMod ((n + 1) * (n + 1)))) ^ k = (-1) ^ (n + 1) := by
  set M := (n + 1) * (n + 1) with hM
  have hd : ((n + 1 : ℕ) : ℤ) ^ (1 + 1) ∣ (n : ℤ) ^ (n + 1) ^ 1 - (-1) ^ (n + 1) ^ 1 :=
    dvd_sub_pow_of_dvd_sub (p := n + 1) (by push_cast; ring_nf; exact dvd_refl _) 1
  simp only [pow_one] at hd
  have hA : ((n : ZMod M)) ^ (n + 1) = (-1) ^ (n + 1) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ (n + 1) - (-1) ^ (n + 1)) M).mpr
      (by rw [hM]; push_cast; rw [← pow_two]; exact hd)
    push_cast at this
    exact sub_eq_zero.mp this
  have hB : ((n + 1 : ℕ) : ZMod M) ^ (n + 2) = 0 := by
    have : ((M : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
    rw [hM] at this
    calc ((n + 1 : ℕ) : ZMod M) ^ (n + 2)
        = (((n + 1) * (n + 1) : ℕ) : ZMod M) * ((n + 1 : ℕ) : ZMod M) ^ n := by
          push_cast; ring
      _ = 0 := by rw [this, zero_mul]
  have := congrArg (fun z : ℕ => (z : ZMod M)) h
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
  rw [← this, hA]
  have hB' : ((n : ZMod M) + 1) ^ (n + 2) = 0 := by simpa using hB
  rw [hB', add_zero]

lemma ineq_a (k : ℕ) (hk : 5 ≤ k) : 2 ^ k * (k + 1) ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]; nlinarith [pow_pos (show 0 < 2 by norm_num) m]

lemma ineq_b (k : ℕ) (hk : 5 ≤ k) : 10 ^ k * (2 * k + 1) ≤ 18 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, pow_succ]; nlinarith [pow_pos (show 0 < 10 by norm_num) m]

lemma big1 (k : ℕ) (hk : 5 ≤ k) : k ^ k * (k + 1) ≤ (2 * k - 1) ^ k := by
  have h1 : (3 * k) ^ k ≤ (2 * (2 * k - 1)) ^ k := Nat.pow_le_pow_left (by omega) k
  rw [mul_pow, mul_pow] at h1
  have h2 := ineq_a k hk
  have h3 : 2 ^ k * (k ^ k * (k + 1)) ≤ 2 ^ k * (2 * k - 1) ^ k := by
    calc 2 ^ k * (k ^ k * (k + 1)) = (2 ^ k * (k + 1)) * k ^ k := by ring
      _ ≤ 3 ^ k * k ^ k := Nat.mul_le_mul_right _ h2
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

lemma big2 (k : ℕ) (hk : 5 ≤ k) : k ^ k * (2 * k + 1) ≤ (2 * k - 1) ^ k := by
  have h1 : (18 * k) ^ k ≤ (10 * (2 * k - 1)) ^ k := Nat.pow_le_pow_left (by omega) k
  rw [mul_pow, mul_pow] at h1
  have h2 := ineq_b k hk
  have h3 : 10 ^ k * (k ^ k * (2 * k + 1)) ≤ 10 ^ k * (2 * k - 1) ^ k := by
    calc 10 ^ k * (k ^ k * (2 * k + 1)) = (10 ^ k * (2 * k + 1)) * k ^ k := by ring
      _ ≤ 18 ^ k * k ^ k := Nat.mul_le_mul_right _ h2
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- Upper bound `S < t^t (t+1)`. -/
lemma S_lt (n : ℕ) : n ^ (n + 1) + (n + 1) ^ (n + 2) < (n + 1) ^ (n + 1) * (n + 2) := by
  have : n ^ (n + 1) < (n + 1) ^ (n + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
  calc n ^ (n + 1) + (n + 1) ^ (n + 2) < (n + 1) ^ (n + 1) + (n + 1) ^ (n + 2) := by omega
    _ = (n + 1) ^ (n + 1) * (n + 2) := by ring

lemma dvd_of_zmod_eq_one {m y : ℕ} (hy : 1 ≤ y) (h : (y : ZMod m) = 1) : m ∣ y - 1 := by
  have : (y : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff] at this
  exact (Nat.modEq_iff_dvd' hy).mp this.symm


/-! ### Auxiliary lemmas for the range `n/3 < k ≤ n/2` -/

lemma binomA (a : ℤ) (k : ℕ) : a ^ 2 ∣ (1 + a) ^ k - 1 - k * a := by
  induction k with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(1 + a) * q + m, ?_⟩
    have : (1 + a) ^ (m + 1) = (1 + a) * ((1 + a) ^ m - 1 - m * a) + (1 + a) * (1 + m * a) := by
      ring
    rw [this, hq]; push_cast; ring

lemma binomB (a : ℤ) (k : ℕ) :
    a ^ 3 ∣ 2 * (1 + a) ^ k - 2 - 2 * k * a - k * (k - 1) * a ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(1 + a) * q + m * (m - 1), ?_⟩
    have : 2 * (1 + a) ^ (m + 1) = (1 + a) * (2 * (1 + a) ^ m - 2 - 2 * m * a - m * (m - 1) * a ^ 2)
        + (1 + a) * (2 + 2 * m * a + m * (m - 1) * a ^ 2) := by ring
    push_cast
    rw [this, hq]; ring

lemma totient_char {k m : ℕ} (hk : k.Prime) (hk2 : k ≠ 2) (hm : 1 ≤ m) (hmk : m ≤ 3 * k)
    (hd : k ∣ m.totient) : m = 2 * k + 1 ∨ (k = 3 ∧ m = 9) := by
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  have hk3 : 3 ≤ k := by have := hk.two_le; rcases hkodd with ⟨a, ha⟩; omega
  rw [Nat.totient_eq_prod_factorization (by omega)] at hd
  obtain ⟨p, hp, hdp⟩ := (Nat.Prime.prime hk).dvd_finsuppProd_iff.mp hd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have he : 1 ≤ m.factorization p := by
    have := (Nat.Prime.dvd_iff_one_le_factorization hpp (by omega)).mp hpm; exact this
  rcases (Nat.Prime.prime hk).dvd_or_dvd hdp with h1 | h1
  · -- k ∣ p^(e-1)
    have hkp : k ∣ p := (Nat.Prime.prime hk).dvd_of_dvd_pow h1
    have hkp' : k = p := (Nat.prime_dvd_prime_iff_eq hk hpp).mp hkp
    subst hkp'
    have he2 : 2 ≤ m.factorization k := by
      by_contra hc; push Not at hc
      have : m.factorization k - 1 = 0 := by omega
      rw [this, pow_zero] at h1
      exact hk.one_lt.ne' (Nat.dvd_one.mp h1)
    have hk2m : k ^ 2 ∣ m := (Nat.Prime.pow_dvd_iff_le_factorization hk (by omega)).mpr he2
    obtain ⟨c, hc⟩ := hk2m
    have hc0 : 1 ≤ c := by
      rcases c with _ | c
      · simp at hc; omega
      · omega
    have hkm : k * k ≤ 3 * k := by
      have : k ^ 2 * 1 ≤ k ^ 2 * c := Nat.mul_le_mul_left _ hc0
      nlinarith
    have hk3' : k = 3 := by
      have := Nat.le_of_mul_le_mul_right hkm (by omega); omega
    subst hk3'
    right
    norm_num at hc
    omega
  · -- k ∣ p - 1
    obtain ⟨c, hc⟩ := h1
    have hp2 := hpp.two_le
    have hc2 : 2 ≤ c := by
      rcases c with _ | _ | c
      · omega
      · exfalso
        have hpk : p = k + 1 := by omega
        have hev : Even p := by rw [hpk]; exact hkodd.add_one
        rcases hpp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp hev) with h | h
        · omega
        · omega
      · omega
    have hp' : 2 * k + 1 ≤ p := by
      have := Nat.mul_le_mul_left k hc2; omega
    obtain ⟨d, hd⟩ := hpm
    have hd1 : d = 1 := by
      rcases d with _ | _ | d
      · omega
      · rfl
      · have := Nat.mul_le_mul_left p (show 2 ≤ d + 1 + 1 by omega); omega
    subst hd1
    left
    have : c = 2 := by
      rcases c with _ | _ | _ | c
      · omega
      · omega
      · rfl
      · have := Nat.mul_le_mul_left k (show 3 ≤ c + 1 + 1 + 1 by omega); omega
    subst this
    omega

lemma not_pow_between (S y k r : ℕ) (h1 : r ^ k < S) (h2 : S < (r + 1) ^ k) (h : S = y ^ k) :
    False := by
  rcases Nat.lt_or_ge r y with hy | hy
  · have := Nat.pow_le_pow_left (show r + 1 ≤ y by omega) k; omega
  · have := Nat.pow_le_pow_left hy k; omega

lemma big3 (k : ℕ) (hk : 5 ≤ k) : k ^ k * (3 * k + 1) ≤ (2 * k - 1) ^ k := by
  have hb : 10 ^ k * (3 * k + 1) ≤ 18 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ, pow_succ]; nlinarith [pow_pos (show 0 < 10 by norm_num) m]
  have h1 : (18 * k) ^ k ≤ (10 * (2 * k - 1)) ^ k := Nat.pow_le_pow_left (by omega) k
  rw [mul_pow, mul_pow] at h1
  have h3 : 10 ^ k * (k ^ k * (3 * k + 1)) ≤ 10 ^ k * (2 * k - 1) ^ k := by
    calc 10 ^ k * (k ^ k * (3 * k + 1)) = (10 ^ k * (3 * k + 1)) * k ^ k := by ring
      _ ≤ 18 ^ k * k ^ k := Nat.mul_le_mul_right _ hb
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

lemma pow2_big (k : ℕ) (hk : 17 ≤ k) : (2 * k + 2) ^ 2 * (2 * k + 3) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (2 * (m + 1) + 2) ^ 2 * (2 * (m + 1) + 3) ≤ 2 * ((2 * m + 2) ^ 2 * (2 * m + 3)) := by
      nlinarith
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]; omega

lemma bern (a b m : ℕ) : a ^ (m + 1) + (m + 1) * a ^ m * b ≤ (a + b) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ m ≤ (a + b) ^ m := Nat.pow_le_pow_left (by omega) m
    calc a ^ (m + 1 + 1) + (m + 1 + 1) * a ^ (m + 1) * b
        = a * (a ^ (m + 1) + (m + 1) * a ^ m * b) + a ^ (m + 1) * b := by ring
      _ ≤ a * (a + b) ^ (m + 1) + (a + b) ^ (m + 1) * b := by
          apply Nat.add_le_add
          · exact Nat.mul_le_mul_left _ ih
          · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + b) ^ (m + 1 + 1) := by ring

lemma succ_pow_le' (N : ℕ) (hN : 1 ≤ N) : (N + 1) ^ (N + 1) ≤ 8 * N ^ (N + 1) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have h1 : ((N : ℝ) + 1) / N ≤ Real.exp (1 / N) := by
    have := Real.add_one_le_exp (1 / (N : ℝ))
    have e : ((N : ℝ) + 1) / N = 1 / N + 1 := by field_simp; ring
    rw [e]; exact this
  have h2 : (((N : ℝ) + 1) / N) ^ (N + 1) ≤ Real.exp (1 / N) ^ (N + 1) :=
    pow_le_pow_left₀ (by positivity) h1 _
  rw [← Real.exp_natCast_mul] at h2
  have h3 : (((N + 1 : ℕ) : ℝ) * (1 / (N : ℝ))) ≤ 2 := by
    push_cast
    rw [mul_one_div, div_le_iff₀ hpos]; linarith
  have h4 : Real.exp 2 < 8 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_pos 1]
  have h5 : (((N : ℝ) + 1) / N) ^ (N + 1) ≤ 8 :=
    h2.trans ((Real.exp_le_exp.2 h3).trans h4.le)
  rw [div_pow, div_le_iff₀ (by positivity)] at h5
  exact_mod_cast h5

/-- For odd `t = n+1`: `y^k ≡ -1 + t^2 (mod t^3)`. -/
lemma ypow_mod_t3 (n y k : ℕ) (hn : 1 ≤ n) (hodd : Odd (n + 1))
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) :
    ((n : ℤ) + 1) ^ 3 ∣ (y : ℤ) ^ k + 1 - ((n : ℤ) + 1) ^ 2 := by
  set t : ℤ := (n : ℤ) + 1 with ht
  have hB := binomB (-t) (n + 1)
  have e1 : (1 + -t) ^ (n + 1) = -(n : ℤ) ^ (n + 1) := by
    rw [show (1 + -t) = -(n : ℤ) by rw [ht]; ring, hodd.neg_pow]
  rw [e1] at hB
  have hB' : t ^ 3 ∣ 2 * ((n : ℤ) ^ (n + 1) + 1 - t ^ 2) := by
    have : (-t) ^ 3 = -(t ^ 3) := by ring
    rw [this, neg_dvd] at hB
    have e2 : 2 * ((n : ℤ) ^ (n + 1) + 1 - t ^ 2) =
        -(2 * -(n : ℤ) ^ (n + 1) - 2 - 2 * ((n + 1 : ℕ) : ℤ) * -t
          - ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) * (-t) ^ 2) - t ^ 3 * (n : ℤ) := by
      push_cast; rw [ht]; ring
    rw [e2]
    exact dvd_sub (dvd_neg.mpr hB) (dvd_mul_right _ _)
  have hcop : IsCoprime (t ^ 3) 2 := by
    apply IsCoprime.pow_left
    obtain ⟨a, ha⟩ := hodd
    refine ⟨1, -(a : ℤ), ?_⟩
    rw [ht]; have : (n : ℤ) = 2 * a := by omega
    rw [this]; ring
  have h1 : t ^ 3 ∣ (n : ℤ) ^ (n + 1) + 1 - t ^ 2 := hcop.dvd_of_dvd_mul_left hB'
  have h2 : t ^ 3 ∣ t ^ (n + 2) := pow_dvd_pow t (by omega)
  have hz : (y : ℤ) ^ k = (n : ℤ) ^ (n + 1) + t ^ (n + 2) := by
    rw [ht]; exact_mod_cast h.symm
  rw [hz]
  have : (n : ℤ) ^ (n + 1) + t ^ (n + 2) + 1 - t ^ 2 = ((n : ℤ) ^ (n + 1) + 1 - t ^ 2) + t ^ (n + 2) := by
    ring
  rw [this]
  exact dvd_add h1 h2

/-- **Theorem.** If `k` is an odd prime with `n < 2k`, then `n^(n+1) + (n+1)^(n+2)` is not a
`k`-th power. -/
theorem no_solution_large_k (n y k : ℕ) (hn : 1 ≤ n) (hk : k.Prime) (hk2 : k ≠ 2)
    (hnk : n < 2 * k) (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  have hk3 : 3 ≤ k := by
    have := hk.two_le; rcases hkodd with ⟨a, ha⟩; omega
  have hk0 : k ≠ 0 := by omega
  have hSlt := S_lt n
  rw [h] at hSlt
  -- n = 1
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have : n = 1 := by omega
    subst this
    norm_num at h
    have hy3 : y < 3 := by
      by_contra hc; push Not at hc
      have : 3 ^ 3 ≤ y ^ k :=
        le_trans (Nat.pow_le_pow_left hc 3) (Nat.pow_le_pow_right (by omega) hk3)
      omega
    interval_cases y
    · rw [zero_pow hk0] at h; omega
    · rw [one_pow] at h; omega
    · rcases Nat.lt_or_ge k 4 with h4 | h4
      · have : k = 3 := by omega
        subst this; norm_num at h
      · have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h4
        omega
  -- n ≥ 2
  have hcn : Nat.Coprime k n.totient :=
    coprime_of_not_dvd hk (not_dvd_totient hk hk2 (by omega) (by omega))
  have hyn : (y : ZMod n) = 1 := y_mod_n n y k hn2 hk0 hcn h
  have hy2 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with hy | hy
    · interval_cases y
      · rw [zero_pow hk0] at h
        have : 0 < (n + 1) ^ (n + 2) := by positivity
        omega
      · rw [one_pow] at h
        have : 2 ≤ n ^ (n + 1) := le_trans hn2 (Nat.le_self_pow (by omega) n)
        omega
    · exact hy
  have hdn : n ∣ y - 1 := dvd_of_zmod_eq_one (by omega) hyn
  have hcop_nt : Nat.Coprime n (n + 1) := by
    simp [Nat.coprime_self_add_right]
  by_cases hkt : k ∣ n + 1
  · obtain ⟨c, hc⟩ := hkt
    have hc12 : c = 1 ∨ c = 2 := by
      rcases c with _ | _ | _ | c
      · omega
      · left; rfl
      · right; rfl
      · nlinarith
    rcases hc12 with rfl | rfl
    · -- n + 1 = k
      rw [mul_one] at hc
      rcases Nat.lt_or_ge k 5 with hk5 | hk5
      · have hk3' : k = 3 := by
          rcases hkodd with ⟨a, ha⟩; omega
        subst hk3'
        have hn' : n = 2 := by omega
        subst hn'
        norm_num at h
        have : y < 5 := by
          by_contra hc'; push Not at hc'
          have := Nat.pow_le_pow_left hc' 3; omega
        interval_cases y <;> omega
      · -- y ≡ -1 mod k
        have : Fact k.Prime := ⟨hk⟩
        have hyk : (y : ZMod k) = -1 := by
          have := congrArg (fun z : ℕ => (z : ZMod k)) h
          simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
          have hk' : ((n : ZMod k) + 1) = 0 := by
            have : ((n + 1 : ℕ) : ZMod k) = 0 := by rw [hc]; exact ZMod.natCast_self k
            exact_mod_cast this
          have hn' : ((n : ℕ) : ZMod k) = -1 := eq_neg_of_add_eq_zero_left hk'
          rw [show n + 1 = k by omega, ZMod.pow_card, ZMod.pow_card, hk',
            zero_pow (by omega), add_zero, hn'] at this
          exact this.symm
        have hdk : k ∣ y + 1 := by
          have : ((y + 1 : ℕ) : ZMod k) = 0 := by push_cast; rw [hyk]; ring
          exact (ZMod.natCast_eq_zero_iff _ _).mp this
        obtain ⟨a, ha⟩ := hdk
        have ha2 : 2 ≤ a := by
          by_contra ha'; push Not at ha'
          interval_cases a
          · omega
          · have hy' : y = n := by omega
            rw [hy'] at hdn
            have : n ∣ (n - 1) + 1 := by rw [Nat.sub_add_cancel (by omega)]
            have h1 : n ∣ 1 := (Nat.dvd_add_right hdn).mp this
            have := Nat.le_of_dvd one_pos h1; omega
        have hyk2 : 2 * k - 1 ≤ y := by
          have : k * 2 ≤ k * a := Nat.mul_le_mul_left k ha2
          omega
        have := big1 k hk5
        have h3 : (2 * k - 1) ^ k ≤ y ^ k := Nat.pow_le_pow_left hyk2 k
        rw [show n + 1 = k by omega, show n + 2 = k + 1 by omega] at hSlt
        omega
    · -- n + 1 = 2k
      rcases Nat.lt_or_ge k 5 with hk5 | hk5
      · have hk3' : k = 3 := by
          rcases hkodd with ⟨a, ha⟩; omega
        subst hk3'
        have hn' : n = 5 := by omega
        subst hn'
        norm_num at h
        have h1 : y < 67 := by
          by_contra hc'; push Not at hc'
          have := Nat.pow_le_pow_left hc' 3; omega
        have h2 : 66 < y := by
          by_contra hc'; push Not at hc'
          have := Nat.pow_le_pow_left hc' 3; omega
        omega
      · have hraw := ypow_mod_t2 n y k h
        have hev : Even (n + 1) := ⟨k, by omega⟩
        rw [hev.neg_one_pow] at hraw
        -- mod 4
        have h4dvd : 4 ∣ (n + 1) * (n + 1) := ⟨k * k, by rw [hc]; ring⟩
        have hy4 : (y : ZMod 4) = 1 := by
          have := congrArg (ZMod.castHom h4dvd (ZMod 4)) hraw
          simp only [map_pow, map_natCast, map_one] at this
          have hc4 : Nat.Coprime k (Nat.totient 4) := by
            rw [show Nat.totient 4 = 2 by decide]
            exact Nat.Coprime.symm ((Nat.coprime_two_left).mpr hkodd)
          have hu : IsUnit (y : ZMod 4) :=
            (isUnit_pow_iff hk0).mp (by rw [this]; exact isUnit_one)
          exact zmod_pow_inj hc4 hu isUnit_one (by rw [this, one_pow])
        -- mod k
        have : Fact k.Prime := ⟨hk⟩
        have hkdvd : k ∣ (n + 1) * (n + 1) := ⟨2 * (n + 1), by rw [hc]; ring⟩
        have hyk : (y : ZMod k) = 1 := by
          have := congrArg (ZMod.castHom hkdvd (ZMod k)) hraw
          simp only [map_pow, map_natCast, map_one] at this
          rwa [ZMod.pow_card] at this
        have hd4 := dvd_of_zmod_eq_one (by omega) hy4
        have hdk := dvd_of_zmod_eq_one (by omega) hyk
        have hnodd : ¬ 2 ∣ n := by omega
        have hc1 : Nat.Coprime 4 k := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hkodd)
        have hkn : Nat.Coprime k n := by
          rw [Nat.Prime.coprime_iff_not_dvd hk]
          intro hkn'
          have hd : k ∣ n + 1 := ⟨2, by omega⟩
          have : k ∣ 1 := (Nat.dvd_add_right hkn').mp hd
          exact hk.one_lt.ne' (Nat.dvd_one.mp this)
        have hc2 : Nat.Coprime (4 * k) n := by
          apply Nat.coprime_mul_iff_left.mpr
          constructor
          · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
            apply Nat.Coprime.pow_left
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnodd
          · exact hkn
        have hall : 4 * k * n ∣ y - 1 :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd hc2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc1 hd4 hdk) hdn
        have hle : 4 * k * n ≤ y - 1 := Nat.le_of_dvd (by omega) hall
        -- size
        have hb := big2 k hk5
        have hn' : n = 2 * k - 1 := by omega
        have h5 : (4 * k * n) ^ k ≤ y ^ k := Nat.pow_le_pow_left (by omega) k
        have h6 : (4 * k * n) ^ k = (2 * k) ^ k * 2 ^ k * (2 * k - 1) ^ k := by
          rw [hn', show 4 * k * (2 * k - 1) = (2 * k) * 2 * (2 * k - 1) by ring, mul_pow, mul_pow]
        have h7 : (n + 1) ^ (n + 1) * (n + 2) = (2 * k) ^ k * (2 * k) ^ k * (2 * k + 1) := by
          rw [show n + 1 = 2 * k by omega, show n + 2 = 2 * k + 1 by omega, show 2 * k = k + k by ring,
            pow_add]
        have h8 : (2 * k) ^ k * (2 * k) ^ k * (2 * k + 1) ≤ (2 * k) ^ k * 2 ^ k * (2 * k - 1) ^ k := by
          rw [mul_assoc, mul_assoc]
          apply Nat.mul_le_mul_left
          rw [mul_pow]
          calc 2 ^ k * k ^ k * (2 * k + 1) = 2 ^ k * (k ^ k * (2 * k + 1)) := by ring
            _ ≤ 2 ^ k * (2 * k - 1) ^ k := Nat.mul_le_mul_left _ hb
        omega
  · -- k ∤ n+1: y ≡ (-1)^(n+1) mod (n+1)^2
    have hct : Nat.Coprime k ((n + 1) * (n + 1)).totient := by
      rw [Nat.totient_mul_of_dvd (dvd_refl _)]
      apply Nat.Coprime.mul_right
      · exact coprime_of_not_dvd hk hkt
      · exact coprime_of_not_dvd hk (not_dvd_totient hk hk2 (by omega) (by omega))
    have hyt := y_mod_t2 n y k hk0 hkodd hct h
    rcases Nat.even_or_odd n with hne | hno
    · -- n even: y ≡ -1 mod t^2
      have hodd : Odd (n + 1) := hne.add_one
      rw [hodd.neg_one_pow] at hyt
      have hdt : (n + 1) * (n + 1) ∣ y + 1 := by
        have : ((y + 1 : ℕ) : ZMod ((n + 1) * (n + 1))) = 0 := by push_cast; rw [hyt]; ring
        exact (ZMod.natCast_eq_zero_iff _ _).mp this
      obtain ⟨j, hj⟩ := hdt
      have hj2 : 2 ≤ j := by
        by_contra hj'; push Not at hj'
        interval_cases j
        · omega
        · -- y = n(n+2)
          have hy' : y - 1 + 1 = n * (n + 2) := by
            have : y + 1 = (n + 1) * (n + 1) := by omega
            have : y = n * (n + 2) := by nlinarith
            omega
          have : n ∣ y - 1 + 1 := by rw [hy']; exact dvd_mul_right n _
          have h1 : n ∣ 1 := (Nat.dvd_add_right hdn).mp this
          have := Nat.le_of_dvd one_pos h1; omega
      obtain ⟨a, ha⟩ := hne
      -- t = 2a+1, k ≥ a+1
      have hka : a + 1 ≤ k := by omega
      have hyl : 2 * ((n + 1) * (n + 1)) - 1 ≤ y := by
        have : (n + 1) * (n + 1) * 2 ≤ (n + 1) * (n + 1) * j := Nat.mul_le_mul_left _ hj2
        omega
      set t := n + 1 with ht
      have ht1 : t * (t + 1) ≤ 2 * (t * t) - 1 := by
        have : 2 ≤ t := by omega
        have : t * (t + 1) + 1 ≤ 2 * (t * t) := by nlinarith
        omega
      have h1 : y ^ (a + 1) ≤ y ^ k := Nat.pow_le_pow_right (by omega) hka
      have h2 : (2 * (t * t) - 1) ^ (a + 1) ≤ y ^ (a + 1) := Nat.pow_le_pow_left hyl _
      have h3 : (t * t) ^ a * (2 * (t * t) - 1) ≤ (2 * (t * t) - 1) ^ (a + 1) := by
        rw [pow_succ]
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_left; omega
      have h4 : t ^ t * (n + 2) ≤ (t * t) ^ a * (2 * (t * t) - 1) := by
        have e1 : (t * t) ^ a = t ^ (2 * a) := by rw [← pow_two, ← pow_mul]
        have e2 : t ^ t = t ^ (2 * a) * t := by rw [ht, ha, ← pow_succ]; ring_nf
        rw [e1, e2, mul_assoc]
        apply Nat.mul_le_mul_left
        rw [show n + 2 = t + 1 by omega]; exact ht1
      omega
    · -- n odd: y ≡ 1 mod t^2
      have hev : Even (n + 1) := hno.add_one
      rw [hev.neg_one_pow] at hyt
      have hdt := dvd_of_zmod_eq_one (by omega) hyt
      have hcop : Nat.Coprime n ((n + 1) * (n + 1)) := Nat.Coprime.mul_right hcop_nt hcop_nt
      have hall : n * ((n + 1) * (n + 1)) ∣ y - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdn hdt
      have hle : n * ((n + 1) * (n + 1)) ≤ y := by
        exact le_trans (Nat.le_of_dvd (by omega) hall) (Nat.sub_le y 1)
      have hn3 : 3 ≤ n := by rcases hno with ⟨a, ha⟩; omega
      have h2k : n + 1 ≤ 2 * k := by omega
      -- square both sides
      have hsq : (y ^ k) ^ 2 < ((n + 1) ^ (n + 1) * (n + 2)) ^ 2 := by
        exact Nat.pow_lt_pow_left hSlt (by norm_num)
      have h1 : y ^ (n + 1) ≤ (y ^ k) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (n * ((n + 1) * (n + 1))) ^ (n + 1) ≤ y ^ (n + 1) := Nat.pow_le_pow_left hle _
      have h3 : (n + 2) ^ 2 ≤ n ^ (n + 1) := by
        calc (n + 2) ^ 2 ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
          _ = n ^ 4 := by ring
          _ ≤ n ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : ((n + 1) ^ (n + 1) * (n + 2)) ^ 2 ≤ (n * ((n + 1) * (n + 1))) ^ (n + 1) := by
        have e : ((n + 1) ^ (n + 1) * (n + 2)) ^ 2 = ((n + 1) ^ 2) ^ (n + 1) * (n + 2) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n + 1) 2]
        have e2 : (n * ((n + 1) * (n + 1))) ^ (n + 1) = ((n + 1) ^ 2) ^ (n + 1) * n ^ (n + 1) := by
          rw [mul_pow, ← sq, mul_comm]
        rw [e, e2]; exact Nat.mul_le_mul_left _ h3
      omega


/-! ### The range `n/3 < k ≤ n/2` -/

lemma int_dvd_sub_one {m y : ℕ} (hy : 1 ≤ y) (h : m ∣ y - 1) : (m : ℤ) ∣ (y : ℤ) - 1 := by
  have := Int.natCast_dvd_natCast.mpr h
  rwa [Nat.cast_sub hy, Nat.cast_one] at this

/-- Case `n = 2k`. -/
lemma case_n2k (n y k : ℕ) (hk : k.Prime) (hk2 : k ≠ 2) (hn : n = 2 * k)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  have hk3 : 3 ≤ k := by have := hk.two_le; rcases hkodd with ⟨a, ha⟩; omega
  have hz : (y : ℤ) ^ k = (n : ℤ) ^ (n + 1) + ((n : ℤ) + 1) ^ (n + 2) := by exact_mod_cast h.symm
  -- n^2 ∣ y^k - 1 - (n+2) n
  have h1 : (n : ℤ) ^ 2 ∣ (y : ℤ) ^ k - 1 - ((n : ℤ) + 2) * n := by
    have hA := binomA (n : ℤ) (n + 2)
    have hB : (n : ℤ) ^ 2 ∣ (n : ℤ) ^ (n + 1) := pow_dvd_pow _ (by omega)
    have : (y : ℤ) ^ k - 1 - ((n : ℤ) + 2) * n =
        (n : ℤ) ^ (n + 1) + ((1 + (n : ℤ)) ^ (n + 2) - 1 - ((n + 2 : ℕ) : ℤ) * n) := by
      rw [hz]; push_cast; ring
    rw [this]; exact dvd_add hB hA
  have h2 : (k : ℤ) ^ 2 ∣ (y : ℤ) ^ k - 1 - ((n : ℤ) + 2) * n :=
    dvd_trans (pow_dvd_pow_of_dvd (by rw [hn]; push_cast; exact dvd_mul_left _ _) 2) h1
  -- y ≡ 1 mod k
  have : Fact k.Prime := ⟨hk⟩
  have hyk : (y : ZMod k) = 1 := by
    have := congrArg (fun z : ℕ => (z : ZMod k)) h
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
    have hn0 : (n : ZMod k) = 0 := by
      rw [hn]; push_cast; rw [ZMod.natCast_self]; ring
    rw [hn0, ZMod.pow_card] at this
    simpa using this.symm
  have hy1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy; simp at hyk
    · exact hy
  have hdk : (k : ℤ) ∣ (y : ℤ) - 1 := int_dvd_sub_one hy1 (dvd_of_zmod_eq_one hy1 hyk)
  obtain ⟨m, hm⟩ := hdk
  have h3 : (k : ℤ) ^ 2 ∣ (y : ℤ) ^ k - 1 := by
    have hA := binomA ((k : ℤ) * m) k
    have e : (1 + (k : ℤ) * m) = (y : ℤ) := by linarith
    rw [e] at hA
    have : (y : ℤ) ^ k - 1 = ((y : ℤ) ^ k - 1 - k * (k * m)) + (k : ℤ) ^ 2 * m := by ring
    rw [this]
    exact dvd_add (dvd_trans (by rw [mul_pow]; exact dvd_mul_right _ _) hA) (dvd_mul_right _ _)
  have h4 : (k : ℤ) ^ 2 ∣ ((n : ℤ) + 2) * n := by
    have := dvd_sub h3 h2
    simpa using this
  rw [hn] at h4; push_cast at h4
  have h5 : (k : ℤ) * k ∣ (k : ℤ) * (4 * k + 4) := by
    have e : ((2 * (k : ℤ) + 2) * (2 * k)) = (k : ℤ) * (4 * k + 4) := by ring
    rw [← e, ← pow_two]; exact h4
  have h6 : (k : ℤ) ∣ 4 * k + 4 := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast (by omega : k ≠ 0)) h5
  have h7 : (k : ℤ) ∣ 4 := by
    have := dvd_sub h6 (dvd_mul_left (k : ℤ) 4)
    simpa using this
  have h8 : k ∣ 4 := by exact_mod_cast h7
  have := Nat.le_of_dvd (by norm_num) h8
  have hk3' : k = 3 := by rcases hkodd with ⟨a, ha⟩; omega
  subst hk3'; norm_num at h8


/-- Lower bound `S > (n+1)^(n+2)`. -/
lemma S_gt (n : ℕ) (hn : 1 ≤ n) : (n + 1) ^ (n + 2) < n ^ (n + 1) + (n + 1) ^ (n + 2) := by
  have : 0 < n ^ (n + 1) := by positivity
  omega

lemma y_ge_two (n y k : ℕ) (hn : 1 ≤ n) (hk0 : k ≠ 0)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : 2 ≤ y := by
  rcases Nat.lt_or_ge y 2 with hy | hy
  · interval_cases y
    · rw [zero_pow hk0] at h
      have : 0 < (n + 1) ^ (n + 2) := by positivity
      omega
    · rw [one_pow] at h
      have : 2 ≤ (n + 1) ^ (n + 2) := le_trans (by omega : 2 ≤ n + 1) (Nat.le_self_pow (by omega) _)
      omega
  · exact hy

/-- Case `n = 2k + 1`. -/
lemma case_n2k1 (n y k : ℕ) (hk : k.Prime) (hk2 : k ≠ 2) (hn : n = 2 * k + 1)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  have hk3 : 3 ≤ k := by have := hk.two_le; rcases hkodd with ⟨a, ha⟩; omega
  have hk0 : k ≠ 0 := by omega
  rcases Nat.lt_or_ge k 17 with hk17 | hk17
  · interval_cases k <;> first | (norm_num at hk; done) | skip
    all_goals subst hn
    · exact not_pow_between _ y 3 519 (by norm_num) (by norm_num) h
    · exact not_pow_between _ y 5 643 (by norm_num) (by norm_num) h
    · exact not_pow_between _ y 7 842 (by norm_num) (by norm_num) h
    · exact not_pow_between _ y 11 1372 (by norm_num) (by norm_num) h
    · exact not_pow_between _ y 13 1693 (by norm_num) (by norm_num) h
  have hSlt := S_lt n
  have hSgt := S_gt n (by omega)
  rw [h] at hSlt hSgt
  have hy2 := y_ge_two n y k (by omega) hk0 h
  -- y ≡ 1 mod (n+1)^2
  have hct : Nat.Coprime k ((n + 1) * (n + 1)).totient := by
    rw [Nat.totient_mul_of_dvd (dvd_refl _)]
    apply Nat.Coprime.mul_right
    · apply coprime_of_not_dvd hk
      intro hd
      have : k ∣ 2 * k + 2 - 2 * k := Nat.dvd_sub (by rw [hn] at hd; exact hd) (dvd_mul_left k 2)
      rw [show 2 * k + 2 - 2 * k = 2 by omega] at this
      have := Nat.le_of_dvd (by norm_num) this; omega
    · apply coprime_of_not_dvd hk
      intro hd
      rcases totient_char hk hk2 (by omega) (by omega) hd with h1 | h1 <;> omega
  have hyt := y_mod_t2 n y k hk0 hkodd hct h
  have hev : Even (n + 1) := ⟨k + 1, by omega⟩
  rw [hev.neg_one_pow] at hyt
  have hdt := dvd_of_zmod_eq_one (by omega) hyt
  obtain ⟨j, hj⟩ := hdt
  set T := n + 1 with hT
  have hT36 : 36 ≤ T := by omega
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · omega
    · -- y = T^2 + 1 is too small
      have hy : y = T * T + 1 := by omega
      have e1 : T + 1 = k + (k + 3) := by omega
      have h8 : (T + 1) ^ (k + (k + 3)) ≤ 8 * T ^ (k + (k + 3)) := by
        rw [← e1]; exact succ_pow_le' T (by omega)
      rw [pow_add (T + 1) k (k + 3), pow_add T k (k + 3)] at h8
      have h9 : (T + 1) ^ k * T ^ (k + 3) ≤ (T + 1) ^ k * (T + 1) ^ (k + 3) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have h10 : (T + 1) ^ k ≤ 8 * T ^ k := by
        have : (T + 1) ^ k * T ^ (k + 3) ≤ (8 * T ^ k) * T ^ (k + 3) := by
          calc _ ≤ _ := h9
            _ ≤ 8 * (T ^ k * T ^ (k + 3)) := h8
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_right this (by positivity)
      have h11 : y ^ k ≤ T ^ k * (T + 1) ^ k := by
        rw [hy, ← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) _
      have h12 : T ^ (n + 2) = T ^ k * T ^ k * T ^ 3 := by
        rw [show n + 2 = k + k + 3 by omega, pow_add, pow_add]
      have h13 : 8 < T ^ 3 := by
        have : 36 ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hT36 3
        omega
      have h14 : T ^ k * (T + 1) ^ k ≤ T ^ k * T ^ k * 8 := by
        rw [mul_assoc]; apply Nat.mul_le_mul_left; omega
      have h15 : T ^ k * T ^ k * 8 < T ^ k * T ^ k * T ^ 3 :=
        Nat.mul_lt_mul_of_pos_left h13 (by positivity)
      omega
  · have hy : 2 * (T * T) ≤ y := by
      have : T * T * 2 ≤ T * T * j := Nat.mul_le_mul_left _ hj2
      omega
    have h1 : (2 * (T * T)) ^ k ≤ y ^ k := Nat.pow_le_pow_left hy k
    have h2 := pow2_big k hk17
    have hT2 : T = 2 * k + 2 := by omega
    have e0 : T ^ T = (T * T) ^ k * T ^ 2 := by
      calc T ^ T = T ^ (2 * k + 2) := by rw [← hT2]
        _ = (T * T) ^ k * T ^ 2 := by rw [← pow_two, ← pow_mul, ← pow_add]
    have e : T ^ T * (n + 2) = (T * T) ^ k * (T ^ 2 * (T + 1)) := by
      rw [e0, show n + 2 = T + 1 by omega]; ring
    have h3 : (T * T) ^ k * (T ^ 2 * (T + 1)) ≤ (2 * (T * T)) ^ k := by
      rw [mul_pow 2 (T * T) k, mul_comm (2 ^ k)]
      apply Nat.mul_le_mul_left
      rw [hT2]; exact h2
    omega


/-- Case `n = 3k - 1`, i.e. `n + 1 = 3k`. -/
lemma case_n3k (n y k : ℕ) (hk : k.Prime) (hk2 : k ≠ 2) (hn : n + 1 = 3 * k)
    (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  have hk3 : 3 ≤ k := by have := hk.two_le; rcases hkodd with ⟨a, ha⟩; omega
  have hk0 : k ≠ 0 := by omega
  rcases Nat.lt_or_ge k 5 with hk5 | hk5
  · have : k = 3 := by rcases hkodd with ⟨a, ha⟩; omega
    subst this
    have : n = 8 := by omega
    subst this
    exact not_pow_between _ y 3 1535 (by norm_num) (by norm_num) h
  have hSlt := S_lt n
  rw [h] at hSlt
  have hy2 := y_ge_two n y k (by omega) hk0 h
  -- y ≡ 1 mod n
  have hcn : Nat.Coprime k n.totient := by
    apply coprime_of_not_dvd hk
    intro hd
    rcases totient_char hk hk2 (by omega) (by omega) hd with h1 | h1 <;> omega
  have hyn := y_mod_n n y k (by omega) hk0 hcn h
  have hdn : (n : ℤ) ∣ (y : ℤ) - 1 := int_dvd_sub_one (by omega) (dvd_of_zmod_eq_one (by omega) hyn)
  have hodd : Odd (n + 1) := by rw [hn]; exact Nat.odd_mul.mpr ⟨by decide, hkodd⟩
  have h3 := ypow_mod_t3 n y k (by omega) hodd h
  have ht : (n : ℤ) + 1 = 3 * k := by exact_mod_cast hn
  rw [ht] at h3
  -- mod 27
  have h27 : (27 : ℤ) ∣ (y : ℤ) + 1 - 9 * k := by
    have hd27 : (27 : ℤ) ∣ (y : ℤ) ^ k + 1 - 9 * (k : ℤ) ^ 2 := by
      have : (27 : ℤ) ∣ (3 * (k : ℤ)) ^ 3 := ⟨(k : ℤ) ^ 3, by ring⟩
      have := dvd_trans this h3
      rwa [show (y : ℤ) ^ k + 1 - (3 * (k : ℤ)) ^ 2 = (y : ℤ) ^ k + 1 - 9 * (k : ℤ) ^ 2 by ring] at this
    have hA := binomA (-(9 * (k : ℤ))) k
    have hA27 : (27 : ℤ) ∣ (1 + -(9 * (k : ℤ))) ^ k - 1 - k * -(9 * (k : ℤ)) :=
      dvd_trans ⟨3 * (k : ℤ) ^ 2, by ring⟩ hA
    -- work in ZMod 27
    have hx : (y : ZMod 27) ^ k = -1 + 9 * (k : ZMod 27) ^ 2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mpr hd27
      push_cast at this
      linear_combination this
    have ha : ((-1 + 9 * (k : ℤ) : ℤ) : ZMod 27) ^ k = -1 + 9 * (k : ZMod 27) ^ 2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mpr hA27
      push_cast at this
      have e : (-1 + 9 * (k : ZMod 27)) = -(1 + -(9 * (k : ZMod 27))) := by ring
      push_cast
      rw [e, hkodd.neg_pow]
      linear_combination -this
    have hc27 : Nat.Coprime k (Nat.totient 27) := by
      rw [show Nat.totient 27 = 18 by decide]
      apply coprime_of_not_dvd hk
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      interval_cases k <;> first | (exact absurd hd (by decide)) | (exact absurd hk (by decide))
    have hu1 : IsUnit ((y : ZMod 27)) := by
      apply (isUnit_pow_iff hk0).mp
      rw [hx]
      refine IsUnit.of_mul_eq_one (-1 - 9 * (k : ZMod 27) ^ 2) ?_
      have : (81 : ZMod 27) = 0 := by decide
      linear_combination (-(k : ZMod 27) ^ 4) * this
    have hu2 : IsUnit (((-1 + 9 * (k : ℤ) : ℤ) : ZMod 27)) := by
      push_cast
      refine IsUnit.of_mul_eq_one (-1 - 9 * (k : ZMod 27)) ?_
      have : (81 : ZMod 27) = 0 := by decide
      linear_combination (-(k : ZMod 27) ^ 2) * this
    have hxa := zmod_pow_inj hc27 hu1 hu2 (by rw [hx, ha])
    have hxa' : ((y : ℤ) : ZMod 27) = ((-1 + 9 * (k : ℤ) : ℤ) : ZMod 27) := by
      push_cast at hxa ⊢; exact hxa
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 27).mp hxa'.symm
    have e : (y : ℤ) - (-1 + 9 * (k : ℤ)) = (y : ℤ) + 1 - 9 * k := by ring
    rw [e] at this
    exact_mod_cast this
  -- mod k^2
  have hk2' : (k : ℤ) ^ 2 ∣ (y : ℤ) + 1 - 9 * k := by
    have hk3d : (k : ℤ) ^ 3 ∣ (y : ℤ) ^ k + 1 - 9 * (k : ℤ) ^ 2 := by
      have : (k : ℤ) ^ 3 ∣ (3 * (k : ℤ)) ^ 3 := ⟨27, by ring⟩
      have := dvd_trans this h3
      rwa [show (y : ℤ) ^ k + 1 - (3 * (k : ℤ)) ^ 2 = (y : ℤ) ^ k + 1 - 9 * (k : ℤ) ^ 2 by ring] at this
    have : Fact k.Prime := ⟨hk⟩
    have hky : (k : ℤ) ∣ (y : ℤ) + 1 := by
      have h1 : (k : ℤ) ∣ (y : ℤ) ^ k + 1 - 9 * (k : ℤ) ^ 2 :=
        dvd_trans (dvd_pow_self _ (by norm_num)) hk3d
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr h1
      push_cast at h2
      rw [ZMod.natCast_self, ZMod.pow_card] at h2
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
      push_cast
      linear_combination h2
    obtain ⟨m, hm⟩ := hky
    have hB := binomB (-((k : ℤ) * m)) k
    have e1 : (1 + -((k : ℤ) * m)) ^ k = -((y : ℤ) ^ k) := by
      rw [show (1 + -((k : ℤ) * m)) = -(y : ℤ) by linarith, hkodd.neg_pow]
    rw [e1] at hB
    have hB' : (k : ℤ) ^ 3 ∣ 2 * -((y : ℤ) ^ k) - 2 - 2 * (k : ℤ) * -((k : ℤ) * m) :=
      by
        have hh : (k : ℤ) ^ 3 ∣ (-((k : ℤ) * m)) ^ 3 := ⟨-(m ^ 3), by ring⟩
        have hh2 := dvd_trans hh hB
        have hh3 : (k : ℤ) ^ 3 ∣ (k : ℤ) * ((k : ℤ) - 1) * (-((k : ℤ) * m)) ^ 2 :=
          ⟨((k : ℤ) - 1) * m ^ 2, by ring⟩
        have := dvd_add hh2 hh3
        rwa [sub_add_cancel] at this
    have hsum : (k : ℤ) ^ 3 ∣ 2 * (k : ℤ) ^ 2 * (m - 9) := by
      have := dvd_add hB' (dvd_mul_of_dvd_right hk3d 2)
      have e : 2 * -((y : ℤ) ^ k) - 2 - 2 * (k : ℤ) * -((k : ℤ) * m)
          + 2 * ((y : ℤ) ^ k + 1 - 9 * (k : ℤ) ^ 2) = 2 * (k : ℤ) ^ 2 * (m - 9) := by ring
      rwa [e] at this
    have hkm : (k : ℤ) ∣ 2 * (m - 9) := by
      have e : 2 * (k : ℤ) ^ 2 * (m - 9) = (k : ℤ) ^ 2 * (2 * (m - 9)) := by ring
      rw [e, show (k : ℤ) ^ 3 = (k : ℤ) ^ 2 * k by ring] at hsum
      exact Int.dvd_of_mul_dvd_mul_left (by positivity) hsum
    have hkp : Prime (k : ℤ) := Nat.prime_iff_prime_int.mp hk
    have hk2n : ¬ (k : ℤ) ∣ 2 := by
      intro hd
      have : k ∣ 2 := by exact_mod_cast hd
      have := Nat.le_of_dvd (by norm_num) this; omega
    have hkm9 : (k : ℤ) ∣ m - 9 := (hkp.dvd_or_dvd hkm).resolve_left hk2n
    obtain ⟨r, hr⟩ := hkm9
    exact ⟨r, by rw [hm]; linear_combination (k : ℤ) * hr⟩
  -- combine: 27 k^2 ∣ y + 1 - 9k
  have hcop : IsCoprime (27 : ℤ) ((k : ℤ) ^ 2) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 27 k := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      apply Nat.Coprime.pow_left
      apply (Nat.coprime_primes (by norm_num) hk).mpr; omega
    exact_mod_cast this
  obtain ⟨s, hs⟩ := hcop.mul_dvd h27 hk2'
  -- n ∣ 3 (s - 2k + 1)
  have hn' : (n : ℤ) = 3 * k - 1 := by linarith
  have h3s : (n : ℤ) ∣ 3 * (s - 2 * k + 1) := by
    have e : 3 * (s - 2 * k + 1) = ((y : ℤ) - 1) - (n : ℤ) * (3 * s * (3 * k + 1) + 5) := by
      have : (y : ℤ) = 27 * (k : ℤ) ^ 2 * s + 9 * k - 1 := by linarith
      rw [this, hn']; ring
    rw [e]; exact dvd_sub hdn (dvd_mul_right _ _)
  have hcop3 : IsCoprime (n : ℤ) 3 := by
    rw [hn']; exact ⟨-1, k, by ring⟩
  obtain ⟨r, hr⟩ := hcop3.dvd_of_dvd_mul_left h3s
  have hs0 : 0 ≤ s := by
    by_contra hc; push Not at hc
    have : 27 * (k : ℤ) ^ 2 * s ≤ -(27 * (k : ℤ) ^ 2) := by nlinarith
    have hk1 : (5 : ℤ) ≤ k := by exact_mod_cast hk5
    nlinarith
  have hr0 : 0 ≤ r := by
    by_contra hc; push Not at hc
    have hk1 : (5 : ℤ) ≤ k := by exact_mod_cast hk5
    have : (n : ℤ) * r ≤ -(n : ℤ) := by nlinarith
    nlinarith
  have hsk : 2 * (k : ℤ) - 1 ≤ s := by
    have hk1 : (5 : ℤ) ≤ k := by exact_mod_cast hk5
    nlinarith
  have hyl : 27 * (k : ℤ) ^ 2 * (2 * k - 1) ≤ (y : ℤ) := by
    have hk1 : (5 : ℤ) ≤ k := by exact_mod_cast hk5
    nlinarith
  have hyl' : 27 * k ^ 2 * (2 * k - 1) ≤ y := by
    have : ((27 * k ^ 2 * (2 * k - 1) : ℕ) : ℤ) = 27 * (k : ℤ) ^ 2 * (2 * k - 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; ring
    exact_mod_cast (this ▸ hyl)
  -- size
  have h1 : (27 * k ^ 2 * (2 * k - 1)) ^ k ≤ y ^ k := Nat.pow_le_pow_left hyl' k
  have h2 := big3 k hk5
  have e : (n + 1) ^ (n + 1) * (n + 2) = 27 ^ k * (k ^ k) ^ 2 * (k ^ k * (3 * k + 1)) := by
    rw [show n + 2 = 3 * k + 1 by omega, hn, pow_mul, show (3 * k) ^ 3 = 27 * k ^ 3 by ring]
    ring
  have e2 : (27 * k ^ 2 * (2 * k - 1)) ^ k = 27 ^ k * (k ^ k) ^ 2 * (2 * k - 1) ^ k := by
    rw [mul_pow, mul_pow]; ring
  have h3' : 27 ^ k * (k ^ k) ^ 2 * (k ^ k * (3 * k + 1)) ≤ 27 ^ k * (k ^ k) ^ 2 * (2 * k - 1) ^ k :=
    Nat.mul_le_mul_left _ h2
  omega


/-- Generic case, `n` even. -/
lemma case_gen_even (n y k : ℕ) (hk : k.Prime) (hk2 : k ≠ 2) (hlo : 2 * k + 2 ≤ n)
    (hhi : n + 2 ≤ 3 * k) (hne : Even n) (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  have hk3 : 3 ≤ k := by have := hk.two_le; rcases hkodd with ⟨a, ha⟩; omega
  have hk0 : k ≠ 0 := by omega
  have hSlt := S_lt n
  rw [h] at hSlt
  have hy2 := y_ge_two n y k (by omega) hk0 h
  have hcn : Nat.Coprime k n.totient := by
    apply coprime_of_not_dvd hk
    intro hd
    rcases totient_char hk hk2 (by omega) (by omega) hd with h1 | h1 <;> omega
  have hct : Nat.Coprime k ((n + 1) * (n + 1)).totient := by
    rw [Nat.totient_mul_of_dvd (dvd_refl _)]
    apply Nat.Coprime.mul_right
    · apply coprime_of_not_dvd hk
      rintro ⟨c, hc⟩
      rcases Nat.lt_or_ge c 3 with h1 | h1
      · have := Nat.mul_le_mul_left k (show c ≤ 2 by omega); omega
      · have := Nat.mul_le_mul_left k h1; omega
    · apply coprime_of_not_dvd hk
      intro hd
      rcases totient_char hk hk2 (by omega) (by omega) hd with h1 | h1 <;> omega
  have hyn := y_mod_n n y k (by omega) hk0 hcn h
  have hdn : (n : ℤ) ∣ (y : ℤ) - 1 := int_dvd_sub_one (by omega) (dvd_of_zmod_eq_one (by omega) hyn)
  have hyt := y_mod_t2 n y k hk0 hkodd hct h
  have hodd : Odd (n + 1) := hne.add_one
  rw [hodd.neg_one_pow] at hyt
  have hdt : (n + 1) * (n + 1) ∣ y + 1 := by
    have : ((y + 1 : ℕ) : ZMod ((n + 1) * (n + 1))) = 0 := by push_cast; rw [hyt]; ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  obtain ⟨j, hj⟩ := hdt
  have hjz : (y : ℤ) + 1 = ((n : ℤ) + 1) ^ 2 * j := by
    have : ((y + 1 : ℕ) : ℤ) = (((n + 1) * (n + 1) * j : ℕ) : ℤ) := by rw [hj]
    push_cast at this; linear_combination this
  -- n ∣ j - 2
  have hnj : (n : ℤ) ∣ (j : ℤ) - 2 := by
    have e : (j : ℤ) - 2 = ((y : ℤ) - 1) - (n : ℤ) * ((n + 2) * j) := by linear_combination -hjz
    rw [e]; exact dvd_sub hdn (dvd_mul_right _ _)
  -- t ∣ k j - 1
  have h3 := ypow_mod_t3 n y k (by omega) hodd h
  set T : ℤ := (n : ℤ) + 1 with hT
  have hA := binomA (-(T ^ 2 * j)) k
  have e1 : (1 + -(T ^ 2 * j)) ^ k = -((y : ℤ) ^ k) := by
    rw [show (1 + -(T ^ 2 * j)) = -(y : ℤ) by linear_combination hjz, hkodd.neg_pow]
  rw [e1] at hA
  have hA' : T ^ 3 ∣ -((y : ℤ) ^ k) - 1 - k * -(T ^ 2 * j) :=
    dvd_trans ⟨T * j ^ 2, by ring⟩ hA
  have hsum : T ^ 2 * T ∣ T ^ 2 * ((k : ℤ) * j - 1) := by
    have := dvd_add hA' h3
    rw [show T ^ 2 * T = T ^ 3 by ring]
    convert this using 1; ring
  have hTpos : (0 : ℤ) < T := by rw [hT]; positivity
  have hTkj : T ∣ (k : ℤ) * j - 1 := Int.dvd_of_mul_dvd_mul_left (by positivity) hsum
  have hj3 : n + 2 ≤ j := by
    rcases Nat.lt_or_ge j 3 with hj | hj
    · interval_cases j
      · omega
      · have : (n : ℤ) ∣ 1 := by
          have := dvd_neg.mpr hnj; norm_num at this; exact this
        have := Int.le_of_dvd one_pos this; omega
      · exfalso
        have hk3z : (3 : ℤ) ≤ k := by exact_mod_cast hk3
        have hpos : (0 : ℤ) < (k : ℤ) * 2 - 1 := by linarith
        have := Int.le_of_dvd hpos (by simpa using hTkj)
        rw [hT] at this
        have : (k : ℤ) * 2 + 2 ≤ n := by exact_mod_cast (by omega : k * 2 + 2 ≤ n)
        linarith
    · have hj3z : (3 : ℤ) ≤ j := by exact_mod_cast hj
      have hpos : (0 : ℤ) < (j : ℤ) - 2 := by linarith
      have := Int.le_of_dvd hpos hnj
      omega
  -- size
  have hyl : (n + 1) ^ 3 + ((n + 1) ^ 2 - 1) ≤ y := by
    have : (n + 1) * (n + 1) * (n + 2) ≤ (n + 1) * (n + 1) * j := Nat.mul_le_mul_left _ hj3
    have e : (n + 1) * (n + 1) * (n + 2) = (n + 1) ^ 3 + (n + 1) ^ 2 := by ring
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hb := bern ((n + 1) ^ 3) ((n + 1) ^ 2 - 1) (n + 1)
  have h1 : ((n + 1) ^ 3 + ((n + 1) ^ 2 - 1)) ^ (n + 1 + 1) ≤ y ^ (n + 1 + 1) :=
    Nat.pow_le_pow_left hyl _
  have h2 : y ^ (n + 1 + 1) ≤ (y ^ k) ^ 3 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : ((n + 1) ^ (n + 1) * (n + 2)) ^ 3 ≤
      ((n + 1) ^ 3) ^ (n + 1 + 1) + (n + 1 + 1) * ((n + 1) ^ 3) ^ (n + 1) * ((n + 1) ^ 2 - 1) := by
    have e : ((n + 1) ^ (n + 1) * (n + 2)) ^ 3 = ((n + 1) ^ 3) ^ (n + 1) * (n + 2) ^ 3 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n + 1) 3]
    have e2 : ((n + 1) ^ 3) ^ (n + 1 + 1) + (n + 1 + 1) * ((n + 1) ^ 3) ^ (n + 1) * ((n + 1) ^ 2 - 1)
        = ((n + 1) ^ 3) ^ (n + 1) * ((n + 1) ^ 3 + (n + 2) * ((n + 1) ^ 2 - 1)) := by
      rw [pow_succ]; ring
    rw [e, e2]
    apply Nat.mul_le_mul_left
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have e3 : (n + 2) * ((n + 1) ^ 2 - 1) = (n + 2) * (n + 1) ^ 2 - (n + 2) := by
      rw [Nat.mul_sub, mul_one]
    rw [e3]
    have : (n + 2) ≤ (n + 2) * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    zify [this]
    push_cast
    nlinarith
  have h5 : (y ^ k) ^ 3 < ((n + 1) ^ (n + 1) * (n + 2)) ^ 3 := Nat.pow_lt_pow_left hSlt (by norm_num)
  omega

/-- Generic case, `n` odd. -/
lemma case_gen_odd (n y k : ℕ) (hk : k.Prime) (hk2 : k ≠ 2) (hlo : 2 * k + 2 ≤ n)
    (hhi : n + 2 ≤ 3 * k) (hno : Odd n) (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  have hkodd : Odd k := hk.odd_of_ne_two hk2
  have hk3 : 3 ≤ k := by have := hk.two_le; rcases hkodd with ⟨a, ha⟩; omega
  have hk5 : 5 ≤ k := by rcases hkodd with ⟨a, ha⟩; omega
  have hk0 : k ≠ 0 := by omega
  have hSlt := S_lt n
  have hSgt := S_gt n (by omega)
  rw [h] at hSlt hSgt
  have hy2 := y_ge_two n y k (by omega) hk0 h
  have hcn : Nat.Coprime k n.totient := by
    apply coprime_of_not_dvd hk
    intro hd
    rcases totient_char hk hk2 (by omega) (by omega) hd with h1 | h1 <;> omega
  have hct : Nat.Coprime k ((n + 1) * (n + 1)).totient := by
    rw [Nat.totient_mul_of_dvd (dvd_refl _)]
    apply Nat.Coprime.mul_right
    · apply coprime_of_not_dvd hk
      rintro ⟨c, hc⟩
      rcases Nat.lt_or_ge c 3 with h1 | h1
      · have := Nat.mul_le_mul_left k (show c ≤ 2 by omega); omega
      · have := Nat.mul_le_mul_left k h1; omega
    · apply coprime_of_not_dvd hk
      intro hd
      rcases totient_char hk hk2 (by omega) (by omega) hd with h1 | h1 <;> omega
  have hyn := y_mod_n n y k (by omega) hk0 hcn h
  have hdn := dvd_of_zmod_eq_one (by omega) hyn
  have hyt := y_mod_t2 n y k hk0 hkodd hct h
  have hev : Even (n + 1) := hno.add_one
  rw [hev.neg_one_pow] at hyt
  have hdt := dvd_of_zmod_eq_one (by omega) hyt
  have hcop_nt : Nat.Coprime n (n + 1) := by simp [Nat.coprime_self_add_right]
  have hcop : Nat.Coprime n ((n + 1) * (n + 1)) := Nat.Coprime.mul_right hcop_nt hcop_nt
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdn hdt
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · interval_cases i
    · omega
    · have hy : y = n * ((n + 1) * (n + 1)) + 1 := by omega
      rcases Nat.lt_or_ge (3 * k) (n + 3) with h3 | h3
      · -- y < (n+1)^3, so y^k < (n+1)^(3k) ≤ (n+1)^(n+2)
        have hlt : y < (n + 1) ^ 3 := by
          rw [hy]
          have : n * ((n + 1) * (n + 1)) + (n + 1) * (n + 1) = (n + 1) ^ 3 := by ring
          have : 1 < (n + 1) * (n + 1) := by nlinarith
          omega
        have h1 : y ^ k < ((n + 1) ^ 3) ^ k := Nat.pow_lt_pow_left hlt hk0
        have h2 : ((n + 1) ^ 3) ^ k ≤ (n + 1) ^ (n + 2) := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hyn3 : n ^ 3 ≤ y := by
          rw [hy]
          have : n ^ 3 ≤ n * ((n + 1) * (n + 1)) := by
            rw [show n ^ 3 = n * (n * n) by ring]
            apply Nat.mul_le_mul_left; nlinarith
          omega
        have h1 : (n ^ 3) ^ k ≤ y ^ k := Nat.pow_le_pow_left hyn3 k
        have h2 : n ^ (n + 3) ≤ (n ^ 3) ^ k := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have h3' := succ_pow_le' n (by omega)
        have h4 : (n + 1) ^ (n + 1) * (n + 2) ≤ 8 * n ^ (n + 1) * (n + 2) :=
          Nat.mul_le_mul_right _ h3'
        have h5 : 8 * n ^ (n + 1) * (n + 2) ≤ n ^ (n + 3) := by
          calc 8 * n ^ (n + 1) * (n + 2) = n ^ (n + 1) * (8 * (n + 2)) := by ring
            _ ≤ n ^ (n + 1) * n ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
            _ = n ^ (n + 3) := by ring
        omega
  · have hyl : 2 * n * ((n + 1) * (n + 1)) ≤ y := by
      have : n * ((n + 1) * (n + 1)) * 2 ≤ n * ((n + 1) * (n + 1)) * i := Nat.mul_le_mul_left _ hi2
      have : n * ((n + 1) * (n + 1)) * 2 = 2 * n * ((n + 1) * (n + 1)) := by ring
      omega
    have h1 : (2 * n * ((n + 1) * (n + 1))) ^ (n + 2) ≤ y ^ (n + 2) := Nat.pow_le_pow_left hyl _
    have h2 : y ^ (n + 2) ≤ (y ^ k) ^ 3 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (y ^ k) ^ 3 < ((n + 1) ^ (n + 1) * (n + 2)) ^ 3 := Nat.pow_lt_pow_left hSlt (by norm_num)
    have h6 : ((n + 1) ^ (n + 1) * (n + 2)) ^ 3 ≤ (2 * n * ((n + 1) * (n + 1))) ^ (n + 2) := by
      have e : (2 * n * ((n + 1) * (n + 1))) ^ (n + 2) = (2 * n) ^ (n + 2) * ((n + 1) ^ 2) ^ (n + 2) := by
        rw [mul_pow, ← sq]
      have e2 : ((n + 1) ^ (n + 1) * (n + 2)) ^ 3
          = (n + 1) ^ (n - 1) * (n + 2) ^ 3 * ((n + 1) ^ 2) ^ (n + 2) := by
        have hx : (n + 1) ^ ((n + 1) * 3) = (n + 1) ^ (n - 1) * ((n + 1) ^ 2) ^ (n + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [mul_pow, ← pow_mul, hx]; ring
      rw [e, e2]
      apply Nat.mul_le_mul_right
      have h7 : (n + 2) ^ (n + 2) ≤ (2 * n) ^ (n + 2) := Nat.pow_le_pow_left (by omega) _
      have h8 : (n + 1) ^ (n - 1) * (n + 2) ^ 3 ≤ (n + 2) ^ (n - 1) * (n + 2) ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      have h9 : (n + 2) ^ (n - 1) * (n + 2) ^ 3 = (n + 2) ^ (n + 2) := by
        rw [← pow_add]; congr 1; omega
      omega
    omega


/-- **Theorem.** If `k` is an odd prime with `2k ≤ n < 3k`, then `n^(n+1) + (n+1)^(n+2)` is not a
`k`-th power. -/
theorem no_solution_mid_k (n y k : ℕ) (hk : k.Prime) (hk2 : k ≠ 2) (h2k : 2 * k ≤ n)
    (h3k : n < 3 * k) (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  by_cases hA : n = 2 * k
  · exact case_n2k n y k hk hk2 hA h
  by_cases hB : n = 2 * k + 1
  · exact case_n2k1 n y k hk hk2 hB h
  by_cases hC : n + 1 = 3 * k
  · exact case_n3k n y k hk hk2 hC h
  rcases Nat.even_or_odd n with hne | hno
  · exact case_gen_even n y k hk hk2 (by omega) (by omega) hne h
  · exact case_gen_odd n y k hk hk2 (by omega) (by omega) hno h

/-- **Main theorem.** If `k` is an odd prime and `n < 3k` (`n ≥ 1`), then
`n^(n+1) + (n+1)^(n+2)` is not a `k`-th power. -/
theorem no_solution_odd_prime (n y k : ℕ) (hn : 1 ≤ n) (hk : k.Prime) (hk2 : k ≠ 2)
    (h3k : n < 3 * k) (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : False := by
  rcases Nat.lt_or_ge n (2 * k) with h2 | h2
  · exact no_solution_large_k n y k hn hk hk2 h2 h
  · exact no_solution_mid_k n y k hk hk2 h2 h3k h

/-- **Corollary.** If `n^(n+1) + (n+1)^(n+2) = y^k` with `n ≥ 1`, then every odd prime
factor `p` of `k` satisfies `3p ≤ n`. -/
theorem odd_prime_factor_bound (n y k p : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpk : p ∣ k) (h : n ^ (n + 1) + (n + 1) ^ (n + 2) = y ^ k) : 3 * p ≤ n := by
  by_contra hc
  obtain ⟨c, rfl⟩ := hpk
  exact no_solution_odd_prime n (y ^ c) p hn hp hp2 (by omega) (by rw [h, ← pow_mul, mul_comm])

end MO518465.OddLarge

#print axioms MO518465.OddLarge.no_solution_odd_prime
#print axioms MO518465.OddLarge.odd_prime_factor_bound
