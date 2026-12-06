import MO518465.Defs

namespace MO518465

lemma binom_term (x y M j : ℕ) (hj : j ≤ M) :
    M.choose j * x ^ j * y ^ (M - j) ≤ (x + y) ^ M := by
  rw [add_pow]
  have hmem : j ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
  have := Finset.single_le_sum (f := fun m => x ^ m * y ^ (M - m) * M.choose m)
    (fun i _ => Nat.zero_le _) hmem

  calc M.choose j * x ^ j * y ^ (M - j) = x ^ j * y ^ (M - j) * M.choose j := by ring
    _ ≤ _ := this

lemma succ_pow_le (N : ℕ) (hN : 1 ≤ N) : (N + 1) ^ (N + 1) ≤ 8 * N ^ (N + 1) := by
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

lemma final_even (N a : ℕ) (hN : 200 ≤ N) (ha : a * a < N)
    (h : (N - 8) ^ 10 ≤ 3628800 * (200 * (N + 1) * a ^ 10)) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, N = t + 8 := ⟨N - 8, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have ht : 192 ≤ t := by omega
  have ha10 : a ^ 10 ≤ (t + 8) ^ 5 := by
    rw [show a ^ 10 = (a * a) ^ 5 by ring]
    exact Nat.pow_le_pow_left ha.le 5
  have h1 : 20 * (t + 9) ≤ 21 * t := by omega
  have h2 : 20 * (t + 8) ≤ 21 * t := by omega
  have h3 : 20 ^ 6 * ((t + 9) * (t + 8) ^ 5) ≤ 21 ^ 6 * t ^ 6 := by
    calc 20 ^ 6 * ((t + 9) * (t + 8) ^ 5) = (20 * (t + 9)) * (20 * (t + 8)) ^ 5 := by ring
      _ ≤ (21 * t) * (21 * t) ^ 5 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 5)
      _ = 21 ^ 6 * t ^ 6 := by ring
  have h4 : 192 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
  have h5 : 0 < t ^ 6 := by positivity
  have hA : 20 ^ 6 * t ^ 10 ≤ 3628800 * 200 * (21 ^ 6 * t ^ 6) := by
    calc 20 ^ 6 * t ^ 10 ≤ 20 ^ 6 * (3628800 * (200 * (t + 8 + 1) * a ^ 10)) :=
          Nat.mul_le_mul_left _ h
      _ ≤ 20 ^ 6 * (3628800 * (200 * (t + 9) * (t + 8) ^ 5)) := by
          gcongr
      _ = 3628800 * 200 * (20 ^ 6 * ((t + 9) * (t + 8) ^ 5)) := by ring
      _ ≤ 3628800 * 200 * (21 ^ 6 * t ^ 6) := Nat.mul_le_mul_left _ h3
  have hB : 20 ^ 6 * (192 ^ 4 * t ^ 6) ≤ 20 ^ 6 * t ^ 10 := by
    rw [show t ^ 10 = t ^ 4 * t ^ 6 by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
  have := hB.trans hA
  nlinarith

lemma setup (N D F T : ℕ) (hN : 2 ≤ N) (hDF : D * F = N) (hcop : D.Coprime F)
    (habs : ((F : ℤ) ^ (N + 1) - 4 * (D : ℤ) ^ (N + 1)).natAbs = 4 * T) :
    ∃ a b s L : ℕ, 1 ≤ a ∧ a < b ∧ a * b = N ∧ 0 < s ∧ L = s + 4 * T ∧
      s * L = 4 * N ^ (N + 1) ∧ b ^ (N + 1) * s ≤ 4 * a ^ (N + 1) * L := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; omega
    · exact h
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; omega
    · exact h
  have hne : D ≠ F := by
    rintro rfl
    have : D = 1 := (Nat.coprime_self D).1 hcop
    subst this; omega
  set P := F ^ (N + 1) with hPdef
  set Q := 4 * D ^ (N + 1) with hQdef
  have hPpos : 0 < P := by positivity
  have hQpos : 0 < Q := by positivity
  have hPQ : P * Q = 4 * N ^ (N + 1) := by
    rw [hPdef, hQdef, ← hDF, mul_pow]; ring
  have hcase : P = Q + 4 * T ∨ Q = P + 4 * T := by
    have h1 := Int.natAbs_eq ((F : ℤ) ^ (N + 1) - 4 * (D : ℤ) ^ (N + 1))
    rw [habs] at h1
    have hP : ((P : ℕ) : ℤ) = (F : ℤ) ^ (N + 1) := by rw [hPdef]; push_cast; rfl
    have hQ : ((Q : ℕ) : ℤ) = 4 * (D : ℤ) ^ (N + 1) := by rw [hQdef]; push_cast; rfl
    push_cast at h1
    omega
  obtain ⟨s, L, hs, hL, hsL, hPs, hQs⟩ : ∃ s L : ℕ, 0 < s ∧ L = s + 4 * T ∧
      s * L = 4 * N ^ (N + 1) ∧ P * s ≤ Q * L ∧ Q * s ≤ P * L := by
    rcases hcase with h | h
    · refine ⟨Q, P, hQpos, h, by rw [mul_comm]; exact hPQ, le_of_eq (mul_comm _ _), ?_⟩
      have : Q ≤ P := by omega
      exact Nat.mul_le_mul this this
    · refine ⟨P, Q, hPpos, h, hPQ, ?_, le_of_eq (mul_comm _ _)⟩
      have : P ≤ Q := by omega
      exact Nat.mul_le_mul this this
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨D, F, s, L, hD, hlt, hDF, hs, hL, hsL, ?_⟩
    calc F ^ (N + 1) * s = P * s := rfl
      _ ≤ Q * L := hPs
      _ = 4 * D ^ (N + 1) * L := rfl
  · refine ⟨F, D, s, L, hF, hlt, by rw [mul_comm]; exact hDF, hs, hL, hsL, ?_⟩
    have h1 : Q * s ≤ P * L := hQs
    rw [hQdef, hPdef] at h1
    calc D ^ (N + 1) * s ≤ 4 * D ^ (N + 1) * s := by
          apply Nat.mul_le_mul_right; omega
      _ ≤ F ^ (N + 1) * L := h1
      _ ≤ 4 * F ^ (N + 1) * L := by
          apply Nat.mul_le_mul_right; omega

lemma case_even (N T a b s L : ℕ) (hN : 200 ≤ N) (hT : T ^ 2 = (N + 1) ^ (N + 2))
    (ha : 1 ≤ a) (hab : a < b) (habN : a * b = N) (_hs : 0 < s) (hL : L = s + 4 * T)
    (hsL : s * L = 4 * N ^ (N + 1)) (hr : b ^ (N + 1) * s ≤ 4 * a ^ (N + 1) * L) : False := by
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h
      have : 0 < (N + 1) ^ (N + 2) := by positivity
      simp at hT; omega
    · exact h
  have hNT : N ^ (N + 1) ≤ T ^ 2 := by
    rw [hT]
    calc N ^ (N + 1) ≤ (N + 1) ^ (N + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (N + 1) ^ (N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsT : s * T ≤ N ^ (N + 1) := by
    subst hL; nlinarith
  have hLT : L ≤ 5 * T := by
    have : L * T ≤ 5 * T * T := by subst hL; nlinarith
    exact Nat.le_of_mul_le_mul_right this hTpos
  have hNpos : 0 < N ^ (N + 1) := by positivity
  have hapos : 0 < a ^ (N + 1) := by positivity
  have k1 : b ^ (N + 1) * N ^ (N + 1) ≤ a ^ (N + 1) * L ^ 2 := by
    have := Nat.mul_le_mul_right L hr
    have e1 : b ^ (N + 1) * s * L = 4 * (b ^ (N + 1) * N ^ (N + 1)) := by
      rw [mul_assoc, hsL]; ring
    have e2 : 4 * a ^ (N + 1) * L * L = 4 * (a ^ (N + 1) * L ^ 2) := by ring
    rw [e1, e2] at this; omega
  have hL2 : L ^ 2 ≤ 25 * T ^ 2 := by
    calc L ^ 2 ≤ (5 * T) ^ 2 := Nat.pow_le_pow_left hLT 2
      _ = 25 * T ^ 2 := by ring
  have h8 := succ_pow_le N (by omega)
  have k2 : b ^ (N + 1) * N ^ (N + 1) ≤ (200 * (N + 1) * a ^ (N + 1)) * N ^ (N + 1) := by
    calc b ^ (N + 1) * N ^ (N + 1) ≤ a ^ (N + 1) * L ^ 2 := k1
      _ ≤ a ^ (N + 1) * (25 * T ^ 2) := Nat.mul_le_mul_left _ hL2
      _ = 25 * (N + 1) * a ^ (N + 1) * (N + 1) ^ (N + 1) := by rw [hT]; ring
      _ ≤ 25 * (N + 1) * a ^ (N + 1) * (8 * N ^ (N + 1)) := Nat.mul_le_mul_left _ h8
      _ = (200 * (N + 1) * a ^ (N + 1)) * N ^ (N + 1) := by ring
  have k3 : b ^ (N + 1) ≤ 200 * (N + 1) * a ^ (N + 1) := Nat.le_of_mul_le_mul_right k2 hNpos
  have k4 : (a + 1) ^ (N + 1) ≤ b ^ (N + 1) := Nat.pow_le_pow_left hab _
  have k5 := binom_term 1 a (N + 1) 10 (by omega)
  rw [one_pow, mul_one, add_comm 1 a] at k5
  have hsplit : a ^ (N + 1) = a ^ 10 * a ^ (N + 1 - 10) := by
    rw [← pow_add]; congr 1; omega
  have hpos' : 0 < a ^ (N + 1 - 10) := by positivity
  have k6 : (N + 1).choose 10 * a ^ (N + 1 - 10) ≤ (200 * (N + 1) * a ^ 10) * a ^ (N + 1 - 10) := by
    calc (N + 1).choose 10 * a ^ (N + 1 - 10) ≤ b ^ (N + 1) := k5.trans k4
      _ ≤ 200 * (N + 1) * a ^ (N + 1) := k3
      _ = (200 * (N + 1) * a ^ 10) * a ^ (N + 1 - 10) := by rw [hsplit]; ring
  have k7 : (N + 1).choose 10 ≤ 200 * (N + 1) * a ^ 10 := Nat.le_of_mul_le_mul_right k6 hpos'
  have k8 : (N - 8) ^ 10 ≤ 3628800 * (N + 1).choose 10 := by
    have h1 := Nat.pow_sub_le_descFactorial (N + 1) 10
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    have e : N + 1 + 1 - 10 = N - 8 := by omega
    rw [e] at h1
    have : Nat.factorial 10 = 3628800 := by decide
    rwa [this] at h1
  have haa : a * a < N := by
    calc a * a < a * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      _ = N := habN
  exact final_even N a hN haa (k8.trans (Nat.mul_le_mul_left _ k7))

lemma case_odd (N T a b s L : ℕ) (hN : 200 ≤ N) (hT : T ^ 2 ≤ N ^ N)
    (ha : 1 ≤ a) (hab : a < b) (habN : a * b = N) (_hs : 0 < s) (hL : L = s + 4 * T)
    (hsL : s * L = 4 * N ^ (N + 1)) (hr : b ^ (N + 1) * s ≤ 4 * a ^ (N + 1) * L) : False := by
  have hNpos : 0 < N ^ N := by positivity
  have h16 : 16 * T < s := by
    by_contra hc
    replace hc := not_lt.1 hc
    have h1 : s * L ≤ 320 * T ^ 2 := by
      subst hL
      calc s * (s + 4 * T) ≤ (16 * T) * (16 * T + 4 * T) := Nat.mul_le_mul hc (by omega)
        _ = 320 * T ^ 2 := by ring
    have h2 : 4 * N ^ (N + 1) = 4 * N * N ^ N := by ring
    have h3 : 800 * N ^ N ≤ 4 * N * N ^ N := Nat.mul_le_mul_right _ (by omega)
    omega
  have h4L : 4 * L < 5 * s := by omega
  have hapos : 0 < a ^ (N + 1) := by positivity
  have k1 : b ^ (N + 1) * s * 4 < (5 * a ^ (N + 1)) * s * 4 := by
    calc b ^ (N + 1) * s * 4 ≤ 4 * a ^ (N + 1) * L * 4 := Nat.mul_le_mul_right _ hr
      _ = 4 * a ^ (N + 1) * (4 * L) := by ring
      _ < 4 * a ^ (N + 1) * (5 * s) := Nat.mul_lt_mul_of_pos_left h4L (by positivity)
      _ = (5 * a ^ (N + 1)) * s * 4 := by ring
  have k2 : b ^ (N + 1) < 5 * a ^ (N + 1) :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right k1)
  have k4 : (a + 1) ^ (N + 1) ≤ b ^ (N + 1) := Nat.pow_le_pow_left hab _
  have k5 := binom_term 1 a (N + 1) 1 (by omega)
  rw [one_pow, mul_one, add_comm 1 a, Nat.choose_one_right] at k5
  have hsplit : a ^ (N + 1) = a * a ^ (N + 1 - 1) := by
    rw [← pow_succ']; congr 1
  have hpos' : 0 < a ^ (N + 1 - 1) := by positivity
  have k6 : (N + 1) * a ^ (N + 1 - 1) < (5 * a) * a ^ (N + 1 - 1) := by
    calc (N + 1) * a ^ (N + 1 - 1) ≤ b ^ (N + 1) := k5.trans k4
      _ < 5 * a ^ (N + 1) := k2
      _ = (5 * a) * a ^ (N + 1 - 1) := by rw [hsplit]; ring
  have k7 : N + 1 < 5 * a := Nat.lt_of_mul_lt_mul_right k6
  have haa : a * a < N := by
    calc a * a < a * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      _ = N := habN
  nlinarith

/-- Size step. DO NOT change this statement. -/
theorem no_large_solution (n N D F T : ℕ) (hN : 200 ≤ N) (h : AuxEq n N D F T) : False := by
  obtain ⟨hNdef, hT, hDF, hcop, -, habs⟩ := h
  obtain ⟨a, b, s, L, ha, hab, habN, hs, hL, hsL, hr⟩ :=
    setup N D F T (by omega) hDF hcop habs
  by_cases hpar : n % 2 = 0
  · simp only [hpar, ite_true] at hNdef hT
    subst hNdef
    exact case_even N T a b s L hN hT ha hab habN hs hL hsL hr
  · simp only [hpar, ite_false] at hNdef hT
    subst hNdef
    refine case_odd (n + 1) T a b s L hN ?_ ha hab habN hs hL hsL hr
    rw [hT]; exact Nat.pow_le_pow_left (by omega) _ |>.trans (Nat.pow_le_pow_right (by omega) (by omega))

end MO518465
