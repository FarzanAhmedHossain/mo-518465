import MO518465.Defs

namespace MO518465

/-- Root extraction in `ℕ` for coprime factors of a perfect power. -/
lemma reduction_roots (N o e : ℕ) (hN : 0 < N) (hmul : o * (4 * e) = N ^ (N + 1))
    (hcop : Nat.Coprime o (4 * e)) :
    ∃ D F : ℕ, D ^ (N + 1) = o ∧ F ^ (N + 1) = 4 * e ∧ D * F = N ∧
      Nat.Coprime D F ∧ Even F := by
  have hu1 : IsUnit (gcd o (4 * e)) := by
    rw [Nat.isUnit_iff]; exact hcop
  have hu2 : IsUnit (gcd (4 * e) o) := by
    rw [Nat.isUnit_iff]; exact hcop.symm
  obtain ⟨D, hD⟩ := exists_eq_pow_of_mul_eq_pow hu1 hmul
  obtain ⟨F, hF⟩ := exists_eq_pow_of_mul_eq_pow hu2 (by rw [mul_comm]; exact hmul)
  refine ⟨D, F, hD.symm, hF.symm, ?_, ?_, ?_⟩
  · have : (D * F) ^ (N + 1) = N ^ (N + 1) := by rw [mul_pow, ← hD, ← hF, hmul]
    exact (Nat.pow_left_injective (by omega : N + 1 ≠ 0)) this
  · rw [hD, hF] at hcop
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega)] at hcop
    exact hcop
  · have h4 : Even (F ^ (N + 1)) := by rw [← hF]; exact ⟨2 * e, by ring⟩
    exact (Nat.even_pow.mp h4).1

/-- Core lemma: factorisation of `y^2 - T^2 = N^(N+1)`. -/
lemma reduction_core (N T y : ℕ) (hNe : Even N) (hN : 2 ≤ N) (hT : Odd T)
    (hTN : Nat.Coprime T N) (hy : y ^ 2 = T ^ 2 + N ^ (N + 1)) :
    ∃ D F : ℕ, D * F = N ∧ Nat.Coprime D F ∧ Even F ∧
      ((F : ℤ) ^ (N + 1) - 4 * (D : ℤ) ^ (N + 1)).natAbs = 4 * T := by
  set M := N ^ (N + 1) with hM
  have hMpos : 0 < M := by positivity
  have hMeven : Even M := (Nat.even_pow.mpr ⟨hNe, by omega⟩)
  have hyT : T < y := by
    by_contra hc
    replace hc := Nat.le_of_not_lt hc
    have : y ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  obtain ⟨u, rfl⟩ : ∃ u, y = T + u := ⟨y - T, by omega⟩
  have hu : u * (2 * T + u) = M := by
    have : (T + u) ^ 2 = T ^ 2 + u * (2 * T + u) := by ring
    omega
  -- y odd
  have hyodd : Odd (T + u) := by
    have h1 : Odd ((T + u) ^ 2) := by
      rw [hy]; exact (hT.pow).add_even hMeven
    rcases Nat.even_or_odd (T + u) with h2 | h2
    · exact absurd (Nat.even_pow.mpr ⟨h2, by norm_num⟩) (Nat.not_even_iff_odd.mpr h1)
    · exact h2
  have hueven : Even u := by
    rcases Nat.even_or_odd u with h | h
    · exact h
    · exfalso
      have := hT.add_odd h
      rw [Nat.odd_iff] at hyodd; rw [Nat.even_iff] at this; omega
  obtain ⟨a, rfl⟩ := hueven
  set b := T + a with hb
  have hab : a * (4 * b) = M := by rw [← hu]; ring
  have habodd : Odd (a + b) := by
    have : T + (a + a) = a + b := by omega
    rw [← this]; exact hyodd
  -- coprimality
  have hTM : Nat.Coprime T M := Nat.Coprime.pow_right _ hTN
  have hadvd : a ∣ M := ⟨4 * b, hab.symm⟩
  have haT : Nat.Coprime a T := (Nat.Coprime.coprime_dvd_right hadvd hTM).symm
  have hab' : Nat.Coprime a b := by
    have : Nat.Coprime a (T + a) := Nat.coprime_add_self_right.mpr haT
    exact this
  rcases Nat.even_or_odd a with ha | ha
  · -- b odd: o = b, e = a
    have hbodd : Odd b := by
      rcases Nat.even_or_odd b with hb2 | hb2
      · exfalso; exact (Nat.not_even_iff_odd.mpr habodd) (ha.add hb2)
      · exact hb2
    have hc : Nat.Coprime b (4 * a) :=
      Nat.Coprime.mul_right (by
        have := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hbodd)
        norm_num at this; exact this) hab'.symm
    obtain ⟨D, F, hD, hF, hDF, hcDF, hFe⟩ :=
      reduction_roots N b a (by omega) (by rw [← hM, ← hab]; ring) hc
    refine ⟨D, F, hDF, hcDF, hFe, ?_⟩
    have hD' : ((D : ℤ)) ^ (N + 1) = (b : ℤ) := by exact_mod_cast hD
    have hF' : ((F : ℤ)) ^ (N + 1) = 4 * (a : ℤ) := by exact_mod_cast hF
    rw [hD', hF', hb]; push_cast
    have : (4 * (a : ℤ) - 4 * ((T : ℤ) + a)) = -((4 * T : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  · -- a odd: o = a, e = b
    have hc : Nat.Coprime a (4 * b) :=
      Nat.Coprime.mul_right (by
        have := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr ha)
        norm_num at this; exact this) hab'
    obtain ⟨D, F, hD, hF, hDF, hcDF, hFe⟩ := reduction_roots N a b (by omega) hab hc
    refine ⟨D, F, hDF, hcDF, hFe, ?_⟩
    have hD' : ((D : ℤ)) ^ (N + 1) = (a : ℤ) := by exact_mod_cast hD
    have hF' : ((F : ℤ)) ^ (N + 1) = 4 * (b : ℤ) := by exact_mod_cast hF
    rw [hD', hF', hb]; push_cast
    have : (4 * ((T : ℤ) + a) - 4 * (a : ℤ)) = ((4 * T : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]

/-- Factorisation step. DO NOT change this statement. -/
theorem reduction (n y : ℕ) (hn : 2 ≤ n) (h : S n = y ^ 2) :
    ∃ N D F T : ℕ, AuxEq n N D F T := by
  unfold S at h
  rcases Nat.even_or_odd n with hne | hno
  · have hmod : n % 2 = 0 := Nat.even_iff.mp hne
    obtain ⟨k, hk⟩ := hne
    set T := (n + 1) ^ (k + 1) with hTdef
    have hT2 : T ^ 2 = (n + 1) ^ (n + 2) := by
      rw [hTdef, ← pow_mul]; congr 1; omega
    have hTodd : Odd T := by
      rw [hTdef]; apply Odd.pow; exact ⟨k, by omega⟩
    have hTN : Nat.Coprime T n := by
      rw [hTdef]; apply Nat.Coprime.pow_left
      rw [Nat.coprime_comm, Nat.coprime_self_add_right] ; exact Nat.coprime_one_right _
    obtain ⟨D, F, h1, h2, h3, h4⟩ := reduction_core n T y ⟨k, hk⟩ hn hTodd hTN
      (by rw [hT2]; linarith)
    refine ⟨n, D, F, T, ?_⟩
    exact ⟨by simp [hmod], by simp only [hmod, ↓reduceIte]; exact hT2, h1, h2, h3, h4⟩
  · have hmod : n % 2 = 1 := Nat.odd_iff.mp hno
    obtain ⟨k, hk⟩ := hno
    set T := n ^ (k + 1) with hTdef
    have hT2 : T ^ 2 = n ^ (n + 1) := by
      rw [hTdef, ← pow_mul]; congr 1; omega
    have hTodd : Odd T := by
      rw [hTdef]; apply Odd.pow; exact ⟨k, hk⟩
    have hTN : Nat.Coprime T (n + 1) := by
      rw [hTdef]; apply Nat.Coprime.pow_left
      rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
    obtain ⟨D, F, h1, h2, h3, h4⟩ := reduction_core (n + 1) T y ⟨k + 1, by omega⟩
      (by omega) hTodd hTN (by rw [hT2]; linarith)
    refine ⟨n + 1, D, F, T, ?_⟩
    have hne : ¬ (n % 2 = 0) := by omega
    exact ⟨by simp [hne], by simp only [hne, ↓reduceIte]; exact hT2, h1, h2, h3, h4⟩

end MO518465
