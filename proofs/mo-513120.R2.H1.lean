import OMAReductions.R_mo_513120_R2

theorem OMA.solution : OMA.R_mo_513120_R2.H1 := by
  intro n p hn hc hp hd h7
  have nz : n ≠ 0 := by rintro rfl; simp at hc
  have hm : p ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hp, hd, nz⟩⟩
  have hs := Finset.card_erase_add_one hm
  obtain ⟨q,hq,r,hr,hqr⟩ := Finset.one_lt_card.mp
    (show 1 < ((n.primeFactors.erase 2).erase p).card by omega)
  obtain ⟨hqp,hq2,hq⟩ := Finset.mem_erase.mp hq |>.imp_right Finset.mem_erase.mp
  obtain ⟨hrp,hr2,hr⟩ := Finset.mem_erase.mp hr |>.imp_right Finset.mem_erase.mp
  have sub : ({2,p,q,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hn.two_dvd,nz⟩,
      (Finset.mem_erase.mp hm).2,hq,hr⟩
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    ((Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd n))
  simp [hq2.symm,hr2.symm,hqp.symm,hrp.symm,hqr,show 2 ≠ p by omega] at bound
  have small (a : ℕ) (ha : a.Prime) (h2 : a ≠ 2) : a = 3 ∨ 5 ≤ a := by
    have := ha.two_le
    have : a ≠ 4 := by rintro rfl; norm_num at ha
    omega
  have low : 15 ≤ q*r := by
    rcases small q (Nat.mem_primeFactors.mp hq).1 hq2 with rfl | hq5 <;>
      rcases small r (Nat.mem_primeFactors.mp hr).1 hr2 with rfl | hr5 <;>
      first | contradiction | nlinarith
  nlinarith
