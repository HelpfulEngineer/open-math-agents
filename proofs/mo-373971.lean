import OMAStatements.S_mo_373971
import Mathlib

/-! Shorter verification of the existing pseudoinverse instability example. -/

open OMA.S_mo_373971

private def rowM (a : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := fun _ => ![a,0]

private theorem pinv_row (a : ℝ) (ha : a ≠ 0) :
    pinv (rowM a) = (rowM a⁻¹).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pinv, rowM, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.inv_subsingleton, Ring.inverse_eq_inv, ha]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373971.main) := by
  intro h
  obtain ⟨C, hb⟩ := h 1 2 (by decide) 1 zero_lt_one
  let t := max C 0 + 2
  have ht : 1 < t := by dsimp [t]; linarith [le_max_right C 0]
  have htC : C < t - 1 := by dsimp [t]; linarith [le_max_left C 0]
  have hpos : 0 < t := by linarith
  have hi : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.le
  have hd (a : ℝ) (ha : a ≠ 0) : (rowM a * (rowM a).transpose).det ≠ 0 := by
    simpa [rowM, Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_two] using mul_ne_zero ha ha
  have close : frob (rowM 1 - rowM t⁻¹) ≤ 1 := by
    simp [frob, rowM, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
    positivity
  have bad := hb (rowM 1) (rowM t⁻¹) (hd 1 one_ne_zero) (hd _ (inv_ne_zero hpos.ne')) close
  rw [pinv_row 1 one_ne_zero, pinv_row _ (inv_ne_zero hpos.ne')] at bad
  simp [frob, rowM, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.le)] at bad
  linarith
