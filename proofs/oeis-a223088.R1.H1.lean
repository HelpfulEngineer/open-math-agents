import OMAReductions.R_oeis_a223088_R1

open OMA.S_oeis_a223088

-- Every equality in the finite table is reduced by the Lean kernel.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  have table : ∀ i : Fin 301, 2 ≤ i.val → a i.val ≠ a 1 := by
    decide +kernel
  intro n hn htwo
  exact table ⟨n, by omega⟩ htwo
