import OMAStatements.S_mo_489778
import Mathlib

/-! Shorter verification of the existing O(1,2) counterexample from
Iosif Pinelis's answer to MathOverflow 489778. -/

open Matrix OMA.S_mo_489778

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489778.main) := by
  intro h
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![3/2, 1, 1/2; 1, 1, 1; -1/2, -1, 1/2]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, -1/2; -1, 0, 1]
  refine h 1 2 (by decide) (by decide) Q ?_ ?_ ⟨S, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det]
    norm_num [Q, det_fin_three, cons_val_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, signature, mul_apply, Fin.sum_univ_three, diagonal] <;> norm_num
  · rw [isUnit_iff_isUnit_det]
    norm_num [S, det_fin_three, cons_val_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, S, jordan, mul_apply, Fin.sum_univ_three] <;> norm_num
