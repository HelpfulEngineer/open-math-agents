import OMAStatements.S_mo_326200

open OMA.S_mo_326200

theorem OMA.solution : type_of% @OMA.S_mo_326200.main := by
  intro ah
  obtain ⟨q, hq, hr⟩ := ah 3 5 15 (by decide) (by decide) (by simp)
  refine ⟨q, hq, ?_⟩
  intro p hp f hv hg
  obtain ⟨b⟩ := hr p hp
  norm_num [Nat.choose] at b
  have hm : f ∈ LinearMap.ker (jet (d := 5) p) := by
    change jet p f = 0
    ext ⟨i,j⟩
    cases j with
    | none => exact hv i
    | some j => exact hg i j
  exact congrArg Subtype.val (b.repr.injective
    (Subsingleton.elim (b.repr ⟨f, hm⟩) (b.repr 0)))
