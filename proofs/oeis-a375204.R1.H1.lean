import OMAReductions.R_oeis_a375204_R1

/- The value at 3 · 4^k was observed at
https://math.stackexchange.com/questions/4985056/large-smallest-square-in-a-sum-of-three-squares.
The comparison with every smaller index establishes the record. -/

open OMA.S_oeis_a375204

private lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = (if Even x then 0 else 1) := by
  split_ifs with hx
  · obtain ⟨t, ht⟩ := hx
    have h : x ^ 2 = 4 * t ^ 2 := by rw [ht]; ring
    simp [h]
  · exact Int.sq_mod_four_eq_one_of_odd (Int.not_even_iff_odd.mp hx)

-- If a sum of three squares is divisible by four, all its coordinates are even.
private lemma even_coordinates {x y z : ℤ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    Even x ∧ Even y ∧ Even z := by
  rw [Int.add_emod, Int.add_emod (x ^ 2) (y ^ 2), sq_mod_four, sq_mod_four, sq_mod_four] at h
  by_cases hx : Even x <;> by_cases hy : Even y <;> by_cases hz : Even z <;>
    simp_all

private lemma small_square {x y z : ℤ} (h : 3 = x ^ 2 + y ^ 2 + z ^ 2) : x ^ 2 ≤ 1 := by
  have hlt : x ^ 2 < (2 : ℤ) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
  obtain ⟨hl, hu⟩ := abs_lt.mp (abs_lt_of_sq_lt_sq hlt (by decide))
  interval_cases x <;> norm_num

private lemma coordinate_square (k : ℕ) (x y z : ℤ)
    (h : 3 * ((2 : ℤ) ^ k) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) : x ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
  induction k generalizing x y z with
  | zero =>
    norm_num only [pow_zero, one_pow, mul_one] at h ⊢
    have hx := small_square h
    have hy := small_square (x := y) (y := z) (z := x) (by linarith)
    have hz := small_square (x := z) (y := x) (z := y) (by linarith)
    exact le_antisymm hx (by omega)
  | succ k ih =>
    have hs : 3 * ((2 : ℤ) ^ (k + 1)) ^ 2 = 4 * (3 * ((2 : ℤ) ^ k) ^ 2) := by
      rw [pow_succ]
      ring
    rw [hs] at h
    have hd : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by rw [← h]; simp
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_coordinates hd
    have hr : 3 * ((2 : ℤ) ^ k) ^ 2 = x' ^ 2 + y' ^ 2 + z' ^ 2 := by linarith only [h]
    rw [show (2 : ℤ) ^ (k + 1) = 2 ^ k * 2 from pow_succ _ _]
    nlinarith only [ih x' y' z' hr]

open Classical in
private lemma least_coordinate_le {n : ℕ}
    (h : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2)
    (u v w : ℤ) (hu : (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2) : (Nat.find h : ℤ) ≤ |u| := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Nat.find_min' h (show ∃ y z : ℤ, (n : ℤ) = (u.natAbs : ℤ) ^ 2 + y ^ 2 + z ^ 2 from
    ⟨v, w, by simpa only [Int.natCast_natAbs, sq_abs] using hu⟩))

theorem OMA.solution : OMA.R_oeis_a375204_R1.H1 := by
  classical
  intro k
  let b : ℕ := 2 ^ k
  have hb : (b : ℤ) = (2 : ℤ) ^ k := by simp [b]
  have hbpos : 0 < (b : ℤ) := by rw [hb]; positivity
  refine ⟨3 * b ^ 2, ?_, ?_⟩
  · have h : ∃ x : ℕ, ∃ y z : ℤ, ((3 * b ^ 2 : ℕ) : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 :=
      ⟨b, b, b, by push_cast; ring⟩
    obtain ⟨y, z, hyz⟩ := Nat.find_spec h
    have hcast : 3 * ((2 : ℤ) ^ k) ^ 2 = (Nat.find h : ℤ) ^ 2 + y ^ 2 + z ^ 2 := by
      push_cast at hyz
      simpa only [hb] using hyz
    rw [a, dif_pos h]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (coordinate_square k _ _ _ hcast)
  · intro j hj
    unfold a
    split_ifs with h
    · rw [← hb]
      by_contra! hc
      obtain ⟨y, z, hf⟩ := Nat.find_spec h
      let x : ℤ := Nat.find h
      change (b : ℤ) ≤ x at hc
      change (j : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 at hf
      have hY := hc.trans (least_coordinate_le h y x z (by linarith only [hf]))
      have hZ := hc.trans (least_coordinate_le h z x y (by linarith only [hf]))
      have hx2 := (sq_le_sq₀ hbpos.le (hbpos.le.trans hc)).mpr hc
      have hy2 := (sq_le_sq₀ hbpos.le (abs_nonneg y)).mpr hY
      have hz2 := (sq_le_sq₀ hbpos.le (abs_nonneg z)).mpr hZ
      rw [sq_abs] at hy2 hz2
      have hj' : (j : ℤ) < 3 * (b : ℤ) ^ 2 := by exact_mod_cast hj
      linarith
    · exact (by decide : (-1 : ℤ) < 0).trans (by positivity)
