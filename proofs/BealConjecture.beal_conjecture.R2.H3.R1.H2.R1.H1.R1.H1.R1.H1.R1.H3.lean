import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.RingTheory.Int.Basic

/-! The classical coprime-factor descent in the unramified case of
   x³ + y³ = z⁵. The separate assertion excluding 3 ∣ x + y is not used
   without its explicit hypothesis. -/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro x y z hxy heq hs hz hs3
  have hodd : Odd (5 : ℕ) := by decide
  have hprod : (x + y) * (x ^ 2 - x * y + y ^ 2) = z ^ 5 := by
    nlinarith only [heq]
  have hA : 0 < x ^ 2 - x * y + y ^ 2 := by
    have hp : 0 < (x + y) * (x ^ 2 - x * y + y ^ 2) := by
      rw [hprod]
      exact pow_pos hz _
    exact (mul_pos_iff_of_pos_left hs).mp hp
  have hsx : IsCoprime (x + y) x := by
    simpa [add_comm] using hxy.symm.add_mul_right_left 1
  have hsy : IsCoprime (x + y) y := by
    simpa using hxy.add_mul_right_left 1
  have hc3 : IsCoprime (x + y) (3 : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    change (x + y).natAbs.Coprime 3
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    exact hs3 (Int.natCast_dvd.mpr hd)
  have hcm : IsCoprime (x + y) (3 * x * y) :=
    IsCoprime.mul_right_iff.mpr ⟨IsCoprime.mul_right_iff.mpr ⟨hc3, hsx⟩, hsy⟩
  have hc : IsCoprime (x + y) (x ^ 2 - x * y + y ^ 2) := by
    have hid : -(3 * x * y) + (x + y) * (x + y) = x ^ 2 - x * y + y ^ 2 := by ring
    simpa only [hid] using hcm.neg_right.add_mul_right_right (x + y)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hc hodd hprod
  have hu0 : 0 < u := hodd.pow_pos_iff.mp (hu ▸ hs)
  have hv0 : 0 < v := hodd.pow_pos_iff.mp (hv ▸ hA)
  have hzuv : z = u * v := by
    apply hodd.pow_injective
    change z ^ 5 = (u * v) ^ 5
    rw [mul_pow, ← hu, ← hv, hprod]
  refine ⟨u.toNat, v.toNat, x - y, by omega, by omega, ?_, ?_, ?_⟩
  · simpa [Int.toNat_of_nonneg hu0.le] using hu
  · simp only [Int.toNat_of_nonneg hu0.le, Int.toNat_of_nonneg hv0.le]
    calc
      4 * v ^ 5 = (x + y) ^ 2 + 3 * (x - y) ^ 2 := by rw [← hv]; ring
      _ = u ^ 10 + 3 * (x - y) ^ 2 := by rw [hu]; ring
  · simpa [Int.toNat_of_nonneg hu0.le, Int.toNat_of_nonneg hv0.le] using hzuv
