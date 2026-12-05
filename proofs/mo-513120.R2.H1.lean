import OMAReductions.R_mo_513120_R2

-- Credit: @n1stal

/-- The factor 2 and the two remaining odd primes together contribute at least 30. -/
theorem OMA.solution : OMA.R_mo_513120_R2.H1 := by
  intro n p hn card hp pdiv hp7
  have nz : n ≠ 0 := by rintro rfl; simp at card
  let A := n.primeFactors.erase 2
  have pp : p ∈ A := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hp, pdiv, nz⟩⟩
  have two : 1 < (A.erase p).card := by
    rw [Finset.card_erase_of_mem pp]
    change 1 < (n.primeFactors.erase 2).card - 1
    omega
  obtain ⟨q,hq,r,hr,qr⟩ := Finset.one_lt_card.mp two
  obtain ⟨qp,q2,qm⟩ := Finset.mem_erase.mp hq |>.imp_right Finset.mem_erase.mp
  obtain ⟨rp,r2,rm⟩ := Finset.mem_erase.mp hr |>.imp_right Finset.mem_erase.mp
  have pm := (Nat.mem_primeFactors.mp qm).1
  have pr := (Nat.mem_primeFactors.mp rm).1
  have sub : ({2,p,q,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hn, nz⟩
    · exact (Finset.mem_erase.mp pp).2
    · exact qm
    · exact rm
  have dv := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd n)
  have le : 2 * (p * (q*r)) ≤ n := by
    simpa [Ne.symm q2, Ne.symm r2, Ne.symm qp, Ne.symm rp, qr, show 2 ≠ p by omega] using Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv
  have small (a : ℕ) (pa : a.Prime) (a2 : a ≠ 2) : a = 3 ∨ 5 ≤ a := by
    by_cases h : 5 ≤ a
    · exact Or.inr h
    · have ha : a ≤ 4 := by omega
      interval_cases a <;> norm_num at *
  have hqr : 15 ≤ q*r := by
    rcases small q pm q2 with rfl | hq5 <;> rcases small r pr r2 with rfl | hr5 <;> first | contradiction | nlinarith
  nlinarith
