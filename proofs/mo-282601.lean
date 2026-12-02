import OMAStatements.S_mo_282601

open OMA.S_mo_282601

theorem OMA.solution : type_of% @OMA.S_mo_282601.main := by
  have formula (r : ℝ) (hr : 0 < r) : roundIntegral r = 4 * Real.pi / r := by
    have integrand (θ : ℝ) :
        sphereK r * sphereH r * sphereAreaDensity r θ = (1 / r) * Real.sin θ := by
      unfold sphereK sphereH sphereAreaDensity
      field_simp
      <;> ring
    simp_rw [roundIntegral, integrand]
    rw [intervalIntegral.integral_const_mul, integral_sin]
    simp [Real.cos_zero, Real.cos_pi]
    <;> ring
  refine ⟨formula, ?_⟩
  rintro ⟨c, hc⟩
  have h₁ := hc 1 (by norm_num)
  have h₂ := hc 2 (by norm_num)
  rw [formula 1 (by norm_num)] at h₁
  rw [formula 2 (by norm_num)] at h₂
  nlinarith [Real.pi_pos]
