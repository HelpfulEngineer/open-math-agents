import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1

/-! A376338, odd prime powers. Credit: @HelpfulEngineer.
The square-block argument is @samuelmichelich's (desk notes 1602606,
1602608); the totient comparison comes from the accepted R4 parent.
The large-divisor argument follows @theopavlove #2257300. Squarefreeness
was previously reported by @samuelmichelich #1600040.

New restriction: each nontrivial odd step in a chain of exponents
b | bd | a with a/b odd gives a quotient with at least two distinct
prime factors. It is 1 modulo p, so cannot itself be prime since
p does not divide the totient. Squarefreeness prevents reuse of primes.
Source: https://oeis.org/A376338 -/
namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4
open OMA.S_oeis_a376338

def H1 : Prop :=
  ∀ p a m : ℕ, p % 8 = 7 → 3 ≤ a → Even a → 2*m = p^a+1 →
    p^(a-1)*(p-1) = 2*m.totient+2 →
    4 ∣ a ∧ Squarefree m ∧
    ∀ b d e : ℕ, 0 < b → 1 < d → Odd d → Odd e → a = b*d*e →
      2 ≤ ((p^(b*d)+1)/(p^b+1)).primeFactors.card

def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → p%8=7 → 3 ≤ a → 4 ∣ a →
    Squarefree ((p^a+1)/2) →
    (∀ b d e : ℕ, 0 < b → 1 < d → Odd d → Odd e → a = b*d*e →
      2 ≤ ((p^(b*d)+1)/(p^b+1)).primeFactors.card) →
    ¬ IsTerm (p^a)

theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q * r).totient ≤ (q - 1) * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hz : r = 0
    · simp [hz]
    by_cases hdiv : q ∣ r
    · obtain ⟨a, rfl⟩ := hdiv
      have ha : 0 < a := by
        by_contra! hn
        have : a = 0 := by omega
        simp [this] at hz
      have hlt : a < q * a := by nlinarith [hq.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q a)]
      exact (Nat.mul_le_mul_left q (ih a hlt)).trans_eq (by ring)
    · rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hdiv), Nat.totient_prime hq]
      exact Nat.mul_le_mul_left _ (Nat.totient_le r)



/-- The odd half of `p² + 1` cannot divide a candidate odd half when `P + 1` is divisible by `p + 1`. -/
theorem no_square_block {p P m q : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (hq : 2 * q = p ^ 2 + 1) (hqm : q ∣ m) (hP : p + 1 ∣ P + 1)
    (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ r : ℕ, r.Prime → r ∣ m → p < r) : False := by
  have hp_sq : 49 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hq_pos : 0 < q := by omega
  have hq_prime : q.Prime := by
    by_contra hn
    have hr := Nat.minFac_prime (show q ≠ 1 by omega)
    have hrp := hlarge q.minFac hr ((Nat.minFac_dvd q).trans hqm)
    have hrq := Nat.minFac_sq_le_self hq_pos hn
    have hple : p ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left hrp.le 2
    omega
  obtain ⟨u, hu⟩ := hodd
  have hsub : q - 1 + 1 = q := by omega
  have hpd : p + 1 ∣ q - 1 := by
    refine ⟨u, ?_⟩
    nlinarith only [hq, hu, hsub, congrArg ((p + 1) * ·) hu]
  have hφ : q - 1 ∣ m.totient := by
    rw [← Nat.totient_prime hq_prime]
    exact Nat.totient_dvd_of_dvd hqm
  have hdouble : 2 * (p + 1) ∣ 2 * m.totient :=
    Nat.mul_dvd_mul (dvd_refl 2) (hpd.trans hφ)
  have htwo : 2 ∣ p - 1 := ⟨u, by omega⟩
  have hproduct : 2 * (p + 1) ∣ (P + 1) * (p - 1) := by
    rw [Nat.mul_comm (P + 1)]
    exact Nat.mul_dvd_mul htwo hP
  have heq : (P + 1) * (p - 1) = 2 * m.totient + (p + 1) := by
    rw [Nat.add_mul, Nat.one_mul, ht]
    omega
  have hbad : 2 * (p + 1) ∣ p + 1 := (Nat.dvd_add_iff_right hdouble).2 (heq ▸ hproduct)
  have := Nat.le_of_dvd (Nat.succ_pos p) hbad
  omega


theorem large_factor {p P m q : ℕ} (hp : 7 ≤ p) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2)
    (hq : q.Prime) (hd : q ∣ m) : p < q := by
  obtain ⟨r,rfl⟩ := hd
  have le := totient_mul_prime_le hq r
  have hq1 : q-1+1 = q := by have := hq.two_le; omega
  have hp1 : p-1+1 = p := by omega
  have hr : 2*r ≤ P+3 := by
    nlinarith only [le,hm,ht,congrArg (fun x => x*r) hq1,congrArg (fun x => P*x) hp1]
  have hge : p ≤ q := by
    by_contra! h
    nlinarith only [hm,hb,Nat.mul_le_mul_left q hr, Nat.mul_le_mul_right (P+3) (show q+1 ≤ p from h), Nat.mul_le_mul_left p hp]
  by_contra! h
  have he : p = q := by omega
  subst q
  have div : p ∣ p*P+1 := hm ▸ (dvd_mul_of_dvd_right (dvd_mul_right p r) 2)
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right (dvd_mul_right p P)).mp div)
  omega

theorem square_free {p P m : ℕ} (hp : p%8 = 7) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q pr hd
  have hq := pr
  have div : q ∣ m := (dvd_mul_right q q).trans hd
  have big := large_factor (by omega : 7 ≤ p) hb hm ht hq div
  have hφ : q ∣ m.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_mul_of_prime_of_dvd hq dvd_rfl]
    exact dvd_mul_right _ _
  have hsub : p-1+1 = p := by omega
  have ident : 2*m*(p-1) = 2*m.totient*p + (3*p-1) := by
    nlinarith only [congrArg (fun x => x*(p-1)) hm,congrArg (fun x => x*p) ht,
      hsub,show 3*p-1+1=3*p by omega]
  have dq : q ∣ 3*p-1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hφ 2) p)).mp
    rw [← ident]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div 2) _
  have co : Nat.Coprime 4 q := (hq.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h; omega)).symm
  have := Nat.le_of_dvd (by omega : 0 < 3*p-1)
    (co.mul_dvd_of_dvd_of_dvd (by omega) dq)
  omega

theorem odd_step {p a m b d e : ℕ} (hp : p%8=7) (ha : 3 ≤ a)
    (hm : 2*m=p^a+1) (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (hs : Squarefree m) (hb : 0 < b) (hd : 1 < d) (od : Odd d)
    (oe : Odd e) (he : a=b*d*e) :
    2 ≤ ((p^(b*d)+1)/(p^b+1)).primeFactors.card := by
  let Q := (p^(b*d)+1)/(p^b+1)
  have step : p^b+1 ∣ p^(b*d)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (p^b) 1
  have mul : (p^b+1)*Q = p^(b*d)+1 := Nat.mul_div_cancel' step
  have next : p^(b*d)+1 ∣ p^a+1 := by
    rw [he, pow_mul p (b*d)]
    simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow (p^(b*d)) 1
  have two : 2 ∣ p^b+1 := by
    have h := Nat.odd_iff.mp (show Odd (p^b) from (Nat.odd_iff.mpr (by omega : p%2=1)).pow)
    omega
  have qd : Q ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hm]
    apply dvd_trans _ next
    rw [← mul]
    exact Nat.mul_dvd_mul two (dvd_refl Q)
  have qbig : 2 ≤ Q := by
    have hpow := Nat.pow_lt_pow_right (by omega : 1 < p) (show b < b*d by nlinarith)
    by_contra! h
    have := Nat.mul_le_mul_left (p^b+1) (show Q ≤ 1 by omega)
    rw [mul, mul_one] at this
    omega
  apply Finset.one_lt_card_iff_nontrivial.mpr
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le qbig).mp
  intro hpp
  have pr := (Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hs.squarefree_of_dvd qd,hpp⟩)
  have hmod : p ∣ Q-1 := by
    have h1 : p ∣ p^b*Q := dvd_mul_of_dvd_left (dvd_pow_self _ hb.ne') _
    have h2 : p ∣ p^(b*d) := dvd_pow_self _ (by positivity)
    have h3 : p^b*Q+(Q-1) = p^(b*d) := by rw [add_mul,one_mul] at mul; omega
    exact (Nat.dvd_add_right h1).mp (h3.symm ▸ h2)
  have hφ := Nat.totient_dvd_of_dvd qd
  rw [Nat.totient_prime pr] at hφ
  have h1 : p ∣ 2*m.totient := dvd_mul_of_dvd_right (hmod.trans hφ) _
  have h2 : p ∣ p^(a-1)*(p-1) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rw [ht] at h2
  have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right h1).mp h2)
  omega

theorem structural : H1 := by
  intro p a m hp ha hev hm ht
  have hp7 : 7 ≤ p := by omega
  have he := Nat.even_iff.mp hev
  have hb : p^2 ≤ p^(a-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm' : 2*m = p*p^(a-1)+1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega),hm]
  have hs := square_free hp hb hm' ht
  refine ⟨?_,hs,fun b d e => odd_step hp ha hm ht hs⟩
  by_contra h4
  have hak : a = 2 * (a/2) := by omega
  have hk : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have hmod : p^2 % 4 = 1 := by rw [Nat.pow_mod,show p%4=3 by omega]
  let q := (p^2+1)/2
  have hq : 2*q=p^2+1 := by unfold q; omega
  have hqm : q ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hq,hm]
    conv_rhs => rw [hak,pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (p^2) 1
  have hplus : p+1 ∣ p^(a-1)+1 := by
    have hoa : Odd (a-1) := Nat.odd_iff.mpr (by omega)
    simpa only [one_pow] using hoa.nat_add_dvd_pow_add_pow p 1
  exact no_square_block hp7 (Nat.odd_iff.mpr (by omega)) hq hqm hplus ht
    (fun r pr dv => large_factor hp7 hb hm' ht pr dv)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H2 := by
  intro structuralCase rest p a hp hp8 ha hev ht
  have hak : a = 2*(a/2) := by have := Nat.even_iff.mp hev; omega
  have hmod : p^a % 4 = 1 := by
    have hs : p^2%4=1 := by rw [Nat.pow_mod,show p%4=3 by omega]
    rw [hak,pow_mul,Nat.pow_mod,hs,one_pow]
    decide
  let m := (p^a+1)/2
  have hm : 2*m=p^a+1 := by unfold m; omega
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have eq : p^(a-1)*(p-1)=2*m.totient+2 := by
    have h := ht.2
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), ← hm, Nat.totient_two_mul_of_odd ho] at h
    have hx : ((p^(a-1)*(p-1) : ℕ) : ℚ) = 2*(m.totient : ℚ)+2 := by linarith only [h]
    exact_mod_cast hx
  obtain ⟨h4,hs,blocks⟩ := structuralCase p a m hp8 ha hev hm eq
  exact rest p a hp hp8 ha h4 hs blocks ht

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4
