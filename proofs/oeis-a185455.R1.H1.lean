import OMAReductions.R_oeis_a185455_R1

open OMA.S_oeis_a185455

-- The 160th iterate is 1329318938708, exceeding the finite cutoff.
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a185455_R1.H1 := by
  have reached : 1000000000000 < f^[160] 7 := by decide +kernel
  intro M hM
  exact ⟨160, lt_of_le_of_lt hM reached⟩
