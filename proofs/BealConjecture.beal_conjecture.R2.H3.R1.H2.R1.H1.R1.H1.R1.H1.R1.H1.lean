import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Positivity of the fifth-power root follows from the positive cube-sum factorization. -/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y z _ _ _ heq hs
  have hA : 0 < x ^ 2 - x * y + y ^ 2 := by
    nlinarith [sq_pos_of_pos hs, sq_nonneg (x - y)]
  have hprod : (x + y) * (x ^ 2 - x * y + y ^ 2) = z ^ 5 := by
    nlinarith only [heq]
  have hz : 0 < z ^ 5 := by
    rw [← hprod]
    exact mul_pos hs hA
  exact (show Odd (5 : ℕ) by decide).pow_pos_iff.mp hz
