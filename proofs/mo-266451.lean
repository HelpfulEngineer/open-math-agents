import OMAStatements.S_mo_266451

open OMA.S_mo_266451

-- The equal cohomology pairs yield different tensor-product indices.
theorem OMA.solution : type_of% @OMA.S_mo_266451.main := by
  rintro ⟨f, h⟩
  have h₁ := h [1] [-1]
  have h₂ := h [0, 0] [-1]
  norm_num [cohom, tensorDegrees, index] at h₁ h₂
  change f (2, 0) (0, 0) = 1 at h₁
  omega
