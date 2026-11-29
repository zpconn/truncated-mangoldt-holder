import Mathlib

/-!
# Core Definitions for Truncated von Mangoldt Correlations and Hölder Continuity

This file defines the basic objects used throughout the library:

* `truncLambda R n` (`Λ_R(n) = ∑_{d ∣ n, d ≤ R} μ(d) log(R / d)`),
* `lambdaExp X u n` (`λ_u(n) = Λ_{X^u}(n)`),
* `shellB X a b t n` (the piecewise-affine three-cutoff divisor shell `B_{a,b,t}(n)`),
* `gammaZero = 3 / 2 - √2` and `kappaZero = gammaZero / 2`,
* `sWeight k = (k / φ(k))^2`,
* the unique powerful/squarefree factorization `n = powerfulPart n * squarefreePart n`,
* the roughness predicate `IsRough u n` (`∀ p prime, p ∣ n → u < p`),
* elementary algebraic identities for `truncLambda`, including the `max (log R - log d) 0`
  representation, the `powerfulPart` / `squarefreePart` divisor factorization, the trivial
  divisor bound, and the prime-pairing Lipschitz bound.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open ArithmeticFunction Finset Real

namespace TruncatedMangoldtHolder

/-- The truncated von Mangoldt function `Λ_R(n) = ∑_{d ∣ n, d ≤ R} μ(d) log (R / d)`. -/
noncomputable def truncLambda (R : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R), (μ d : ℝ) * Real.log (R / (d : ℝ))

/-- The exponentially parameterized truncated von Mangoldt function `λ_u(n) = Λ_{X^u}(n)`. -/
noncomputable def lambdaExp (X : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  truncLambda ((X : ℝ) ^ u) n

/-- The piecewise-affine three-cutoff divisor shell
`B_{a,b,t}(n) = λ_t(n) - ((t - a) / (b - a)) λ_b(n) + ((t - b) / (b - a)) λ_a(n)`. -/
noncomputable def shellB (X : ℕ) (a b t : ℝ) (n : ℕ) : ℝ :=
  lambdaExp X t n - ((t - a) / (b - a)) * lambdaExp X b n +
    ((t - b) / (b - a)) * lambdaExp X a n

/-- The critical Hölder exponent `γ₀ = 3 / 2 - √2 ≈ 0.0857864...`. -/
noncomputable def gammaZero : ℝ := (3 : ℝ) / 2 - Real.sqrt 2

/-- Half the critical exponent, `κ₀ = (3 / 2 - √2) / 2 ≈ 0.0428932...`. -/
noncomputable def kappaZero : ℝ := gammaZero / 2

/-- The arithmetic sieve weight `s(k) = (k / φ(k))²` for `k ≥ 1` (and `0` at `k = 0`). -/
noncomputable def sWeight (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((k : ℝ) / (Nat.totient k : ℝ)) ^ 2

/-- The squarefree radical `rad(n) = ∏_{p ∣ n} p` (equal to `1` at `n = 0, 1`). -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- A positive integer `P` is powerful if every prime dividing `P` divides `P` to power `≥ 2`. -/
def IsPowerful (P : ℕ) : Prop :=
  P ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ P → p ^ 2 ∣ P

/-- The largest powerful divisor of `n` (product of `p^{v_p(n)}` over primes with `v_p(n) ≥ 2`). -/
def powerfulPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ (n.factorization p)

/-- The coprime squarefree singleton part of `n` (product of primes with `v_p(n) = 1`). -/
def squarefreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

/-- An integer `n` is `u`-rough if every prime divisor of `n` exceeds `u`.
Note that `1` is vacuously `u`-rough for every `u` (corresponding to `P⁻(1) = ∞`). -/
def IsRough (u : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → u < (p : ℝ)

/-- An integer `n` has a prime divisor `≤ u` (negation of `IsRough u n`). -/
def HasSmallPrime (u : ℝ) (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℝ) ≤ u

lemma hasSmallPrime_iff_not_isRough (u : ℝ) (n : ℕ) :
    HasSmallPrime u n ↔ ¬ IsRough u n := by
  unfold HasSmallPrime IsRough
  push Not
  rfl

lemma isRough_mono {u₁ u₂ : ℝ} {n : ℕ} (h : u₁ ≤ u₂) (hr : IsRough u₂ n) : IsRough u₁ n :=
  fun p hp hpn => lt_of_le_of_lt h (hr p hp hpn)

lemma isRough_one_of_pos (u : ℝ) : IsRough u 1 := by
  intro p hp h1
  exact absurd (Nat.eq_one_of_dvd_one h1) hp.ne_one

lemma isRough_mul_iff {u : ℝ} {a b : ℕ} :
    IsRough u (a * b) ↔ IsRough u a ∧ IsRough u b := by
  constructor
  · intro h
    exact ⟨fun p hp ha => h p hp (dvd_mul_of_dvd_left ha b),
      fun p hp hb => h p hp (dvd_mul_of_dvd_right hb a)⟩
  · rintro ⟨ha, hb⟩ p hp hab
    rcases hp.dvd_mul.mp hab with h1 | h2
    · exact ha p hp h1
    · exact hb p hp h2

lemma isRough_of_dvd {u : ℝ} {a b : ℕ} (hab : a ∣ b) (hb : IsRough u b) : IsRough u a :=
  fun p hp ha => hb p hp (ha.trans hab)

/-! ### Constants `gammaZero` and `kappaZero` -/

lemma sqrt_two_lt_three_halves : Real.sqrt 2 < (3 : ℝ) / 2 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
  norm_num

lemma gammaZero_pos : 0 < gammaZero := by
  unfold gammaZero
  linarith [sqrt_two_lt_three_halves]

lemma gammaZero_lt_one_tenth : gammaZero < (1 : ℝ) / 10 := by
  unfold gammaZero
  have h : (14 : ℝ) / 10 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

lemma kappaZero_pos : 0 < kappaZero := by
  unfold kappaZero
  linarith [gammaZero_pos]

lemma kappaZero_lt_one_tenth : kappaZero < (1 : ℝ) / 10 := by
  unfold kappaZero
  linarith [gammaZero_lt_one_tenth]

/-! ### Hinge representation of `truncLambda` -/

lemma truncLambda_zero (R : ℝ) : truncLambda R 0 = 0 := by
  simp [truncLambda]

lemma truncLambda_eq_sum_posPart {R : ℝ} (hR : 0 < R) (n : ℕ) :
    truncLambda R n = ∑ d ∈ n.divisors, (μ d : ℝ) * max (Real.log R - Real.log (d : ℝ)) 0 := by
  unfold truncLambda
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  split_ifs with hle
  · rw [Real.log_div hR.ne' hd_pos.ne']
    have hnn : 0 ≤ Real.log R - Real.log (d : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hd_pos hle)
    rw [max_eq_left hnn]
  · push Not at hle
    have hlt : Real.log R - Real.log (d : ℝ) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log hR hle.le)
    rw [max_eq_right hlt, mul_zero]

lemma abs_truncLambda_le {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    |truncLambda R n| ≤ Real.log R * (n.divisors.card : ℝ) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rw [truncLambda_eq_sum_posPart hRpos]
  calc |∑ d ∈ n.divisors, (μ d : ℝ) * max (Real.log R - Real.log (d : ℝ)) 0|
      ≤ ∑ d ∈ n.divisors, |(μ d : ℝ) * max (Real.log R - Real.log (d : ℝ)) 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, Real.log R := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
        have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
        have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
        rw [abs_mul, abs_of_nonneg (le_max_right (Real.log R - Real.log (d : ℝ)) 0)]
        have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hmax : max (Real.log R - Real.log (d : ℝ)) 0 ≤ Real.log R :=
          max_le (by linarith) hlogR
        calc |(μ d : ℝ)| * max (Real.log R - Real.log (d : ℝ)) 0
            ≤ 1 * Real.log R :=
              mul_le_mul hμ hmax (le_max_right _ _) zero_le_one
          _ = Real.log R := one_mul _
    _ = Real.log R * (n.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma abs_truncLambda_sub_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (n : ℕ) :
    |truncLambda R₂ n - truncLambda R₁ n| ≤ |Real.log R₂ - Real.log R₁| * (n.divisors.card : ℝ) := by
  rw [truncLambda_eq_sum_posPart hR₂, truncLambda_eq_sum_posPart hR₁, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ n.divisors,
          ((μ d : ℝ) * max (Real.log R₂ - Real.log (d : ℝ)) 0 -
           (μ d : ℝ) * max (Real.log R₁ - Real.log (d : ℝ)) 0)|
      ≤ ∑ d ∈ n.divisors,
          |(μ d : ℝ) * (max (Real.log R₂ - Real.log (d : ℝ)) 0 -
                        max (Real.log R₁ - Real.log (d : ℝ)) 0)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun d _ => ?_
        ring_nf
    _ ≤ ∑ _d ∈ n.divisors, |Real.log R₂ - Real.log R₁| := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul]
        have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hlip : |max (Real.log R₂ - Real.log (d : ℝ)) 0 -
                     max (Real.log R₁ - Real.log (d : ℝ)) 0| ≤ |Real.log R₂ - Real.log R₁| := by
          have h1 := le_abs_self (Real.log R₂ - Real.log R₁)
          have h2 := neg_le_abs (Real.log R₂ - Real.log R₁)
          rw [abs_le]
          constructor <;> cases le_total (Real.log R₂ - Real.log (d : ℝ)) 0 <;>
            cases le_total (Real.log R₁ - Real.log (d : ℝ)) 0 <;>
            simp_all <;> linarith
        calc |(μ d : ℝ)| * |max (Real.log R₂ - Real.log (d : ℝ)) 0 -
                            max (Real.log R₁ - Real.log (d : ℝ)) 0|
            ≤ 1 * |Real.log R₂ - Real.log R₁| :=
              mul_le_mul hμ hlip (abs_nonneg _) zero_le_one
          _ = |Real.log R₂ - Real.log R₁| := one_mul _
    _ = |Real.log R₂ - Real.log R₁| * (n.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Properties of `rad`, `powerfulPart`, and `squarefreePart` -/

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_ne_zero (n : ℕ) : rad n ≠ 0 := (rad_pos n).ne'

lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h1 : p ∣ ∏ q ∈ n.primeFactors, q := dvd_trans (dvd_mul_right p p) hsq
  have hp_mem : p ∈ n.primeFactors := by
    rcases (hp.prime.dvd_finsetProd_iff _).mp h1 with ⟨q, hq, hpq⟩
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    rwa [this]
  rw [← Finset.mul_prod_erase n.primeFactors (fun q => q) hp_mem] at hsq
  have h2 : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  rcases (hp.prime.dvd_finsetProd_iff _).mp h2 with ⟨q, hq, hpq⟩
  have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hq_ne : q ≠ p := Finset.ne_of_mem_erase hq
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
  exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq).symm

lemma rad_dvd {n : ℕ} (hn : n ≠ 0) : rad n ∣ n := by
  unfold rad
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← hprod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hpos : 1 ≤ n.factorization p := by
    rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  exact dvd_pow_self p (by omega)

lemma prime_dvd_rad_iff {p n : ℕ} (hp : p.Prime) : p ∣ rad n ↔ p ∣ n ∧ n ≠ 0 := by
  unfold rad
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hq' := Nat.mem_primeFactors.mp hq
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq'.1).mp hpq
    subst hpeq
    exact ⟨hq'.2.1, hq'.2.2⟩
  · rintro ⟨hpn, hn0⟩
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, dvd_refl p⟩

lemma powerfulPart_pos (n : ℕ) : 0 < powerfulPart n := by
  unfold powerfulPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma squarefreePart_pos (n : ℕ) : 0 < squarefreePart n := by
  unfold squarefreePart
  exact Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma powerfulPart_mul_squarefreePart {n : ℕ} (hn : n ≠ 0) :
    powerfulPart n * squarefreePart n = n := by
  have hpart :
      n.primeFactors =
        n.primeFactors.filter (fun p => 2 ≤ n.factorization p) ∪
        n.primeFactors.filter (fun p => n.factorization p = 1) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hpos : 0 < n.factorization p := by
        rw [← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      by_cases h2 : 2 ≤ n.factorization p
      · exact Or.inl ⟨hp, h2⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj :
      Disjoint
        (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
        (n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have h1 : squarefreePart n =
      ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p ^ (n.factorization p) := by
    unfold squarefreePart
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  unfold powerfulPart
  rw [h1, ← Finset.prod_union hdisj, ← hpart]
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

lemma prime_dvd_powerfulPart_iff {p n : ℕ} (hp : p.Prime) :
    p ∣ powerfulPart n ↔ p ∈ n.primeFactors ∧ 2 ≤ n.factorization p := by
  unfold powerfulPart
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hqf := Finset.mem_filter.mp hq
    have hq_prime := Nat.prime_of_mem_primeFactors hqf.1
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq'
    subst hpeq
    exact hqf
  · intro h
    refine ⟨p, Finset.mem_filter.mpr h, dvd_pow_self p (by omega)⟩

lemma prime_dvd_squarefreePart_iff {p n : ℕ} (hp : p.Prime) :
    p ∣ squarefreePart n ↔ p ∈ n.primeFactors ∧ n.factorization p = 1 := by
  unfold squarefreePart
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hqf := Finset.mem_filter.mp hq
    have hq_prime := Nat.prime_of_mem_primeFactors hqf.1
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    subst hpeq
    exact hqf
  · intro h
    exact ⟨p, Finset.mem_filter.mpr h, dvd_refl p⟩

lemma isPowerful_powerfulPart (n : ℕ) : IsPowerful (powerfulPart n) := by
  refine ⟨(powerfulPart_pos n).ne', fun p hp hpd => ?_⟩
  have hmem := (prime_dvd_powerfulPart_iff hp).mp hpd
  have hmemf : p ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) :=
    Finset.mem_filter.mpr hmem
  exact dvd_trans (Nat.pow_dvd_pow p hmem.2)
    (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hmemf)

lemma squarefree_squarefreePart (n : ℕ) : Squarefree (squarefreePart n) := by
  unfold squarefreePart
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h1 : p ∣ ∏ q ∈ n.primeFactors.filter (fun q => n.factorization q = 1), q :=
    dvd_trans (dvd_mul_right p p) hsq
  rcases (hp.prime.dvd_finsetProd_iff _).mp h1 with ⟨q, hq, hpq⟩
  have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
  subst hpeq
  rw [← Finset.mul_prod_erase _ (fun r => r) hq] at hsq
  have h2 : p ∣ ∏ r ∈ (n.primeFactors.filter (fun q => n.factorization q = 1)).erase p, r :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  rcases (hp.prime.dvd_finsetProd_iff _).mp h2 with ⟨r, hr, hpr⟩
  have hr_ne := Finset.ne_of_mem_erase hr
  have hr_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
  exact hr_ne ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr).symm

lemma coprime_powerfulPart_squarefreePart (n : ℕ) :
    Nat.Coprime (powerfulPart n) (squarefreePart n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have h1 := (prime_dvd_powerfulPart_iff hp).mp (dvd_trans hpd (Nat.gcd_dvd_left _ _))
  have h2 := (prime_dvd_squarefreePart_iff hp).mp (dvd_trans hpd (Nat.gcd_dvd_right _ _))
  omega

lemma powerfulPart_eq_one_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    powerfulPart n = 1 ↔ Squarefree n := by
  constructor
  · intro h1
    have h := powerfulPart_mul_squarefreePart hn
    rw [h1, one_mul] at h
    rw [← h]
    exact squarefree_squarefreePart n
  · intro hsq
    have hle1 := (Nat.squarefree_iff_factorization_le_one hn).mp hsq
    have hfilt : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      intro _
      have hfac := hle1 p
      omega
    simp [powerfulPart, hfilt]

/-- Every squarefree divisor `d ∣ n` divides `rad n`, and conversely every divisor of `rad n`
is a squarefree divisor of `n` (for `n ≠ 0`). -/
lemma mem_divisors_rad_iff {n d : ℕ} (hn : n ≠ 0) :
    d ∈ (rad n).divisors ↔ d ∈ n.divisors ∧ Squarefree d := by
  simp only [Nat.mem_divisors, ne_eq, rad_ne_zero, not_false_eq_true, and_true, hn]
  constructor
  · intro hd
    exact ⟨hd.trans (rad_dvd hn), (rad_squarefree n).squarefree_of_dvd hd⟩
  · rintro ⟨hdn, hdsq⟩
    have hd0 : d ≠ 0 := hdsq.ne_zero
    have hle1 := (Nat.squarefree_iff_factorization_le_one hd0).mp hdsq
    have hprod : d = ∏ p ∈ d.primeFactors, p := by
      have h : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd0
      conv_lhs => rw [← h]
      refine Finset.prod_congr rfl fun p hp => ?_
      have h1 : 1 ≤ d.factorization p := by
        rw [← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have h2 : d.factorization p ≤ 1 := hle1 p
      have heq : d.factorization p = 1 := by omega
      rw [heq, pow_one]
    rw [hprod]
    unfold rad
    refine Finset.prod_dvd_prod_of_subset _ _ id ?_
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.2.1.trans hdn, hn⟩

/-- Helper: summing a function over `(a * b).divisors` when `Nat.Coprime a b`. -/
lemma sum_divisors_mul_of_coprime {α : Type*} [AddCommMonoid α] {a b : ℕ}
    (hcop : Nat.Coprime a b) (f : ℕ → α) :
    ∑ d ∈ (a * b).divisors, f d = ∑ e ∈ a.divisors, ∑ d ∈ b.divisors, f (e * d) := by
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => f (p.1 * p.2))]
  refine (Finset.sum_nbij' (fun d => (Nat.gcd d a, Nat.gcd d b)) (fun p => p.1 * p.2)
    ?_ ?_ ?_ ?_ ?_)
  · intro d hd
    have hmul := Nat.mem_divisors.mp hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hmul.2
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hmul.2
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Nat.mem_divisors.mp h1 with ⟨hd1, ha0⟩
    rcases Nat.mem_divisors.mp h2 with ⟨hd2, hb0⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hd1 hd2, mul_ne_zero ha0 hb0⟩
  · intro d hd
    have hdab : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    have h := hcop.gcd_mul d
    rw [Nat.gcd_eq_left hdab] at h
    exact h.symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hd1 : p.1 ∣ a := Nat.dvd_of_mem_divisors h1
    have hd2 : p.2 ∣ b := Nat.dvd_of_mem_divisors h2
    have hc1 : Nat.Coprime p.2 a := (hcop.coprime_dvd_right hd2).symm
    have hc2 : Nat.Coprime p.1 b := hcop.coprime_dvd_left hd1
    ext
    · simp only [Nat.Coprime.gcd_mul_right_cancel p.1 hc1, Nat.gcd_eq_left hd1]
    · simp only [Nat.Coprime.gcd_mul_left_cancel p.2 hc2, Nat.gcd_eq_left hd2]
  · intro d hd
    have hdab : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    have h := hcop.gcd_mul d
    rw [Nat.gcd_eq_left hdab] at h
    exact congrArg f h

/-- Restricting a Möbius-weighted divisor sum of `n ≠ 0` to `divisors (rad n)`. -/
lemma sum_moebius_divisors_eq_rad {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * f d = ∑ d ∈ (rad n).divisors, (μ d : ℝ) * f d := by
  have hsub : (rad n).divisors ⊆ n.divisors := by
    intro d hd
    exact ((mem_divisors_rad_iff hn).mp hd).1
  rw [← Finset.sum_subset hsub]
  intro d hd hnot
  have hnsq : ¬ Squarefree d := by
    intro hsq
    exact hnot ((mem_divisors_rad_iff hn).mpr ⟨hd, hsq⟩)
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  simp

/-- `rad (powerfulPart n) * squarefreePart n = rad n` for `n ≠ 0`. -/
lemma rad_powerfulPart_mul_squarefreePart {n : ℕ} (hn : n ≠ 0) :
    rad (powerfulPart n) * squarefreePart n = rad n := by
  have h1 : (powerfulPart n).primeFactors =
      n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, (powerfulPart_pos n).ne', not_false_eq_true,
      and_true, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpd⟩
      have h := (prime_dvd_powerfulPart_iff hp).mp hpd
      exact ⟨(Nat.mem_primeFactors.mp h.1), h.2⟩
    · rintro ⟨⟨hp, hpn, _⟩, h2⟩
      exact ⟨hp, (prime_dvd_powerfulPart_iff hp).mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, h2⟩⟩
  have hdisj :
      Disjoint
        (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
        (n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    rw [Finset.disjoint_left]
    intro p a b
    have ha := (Finset.mem_filter.mp a).2
    have hb := (Finset.mem_filter.mp b).2
    omega
  have hunion :
      n.primeFactors.filter (fun p => 2 ≤ n.factorization p) ∪
        n.primeFactors.filter (fun p => n.factorization p = 1) = n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hpos : 0 < n.factorization p := by
        rw [← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      by_cases h2 : 2 ≤ n.factorization p
      · exact Or.inl ⟨hp, h2⟩
      · exact Or.inr ⟨hp, by omega⟩
  unfold rad squarefreePart
  rw [h1, ← Finset.prod_union hdisj, hunion]

/-- Exact factorization of `truncLambda R n` into the `e ∣ rad (powerfulPart n)` slice
and the `d ∣ squarefreePart n` divisor sum. -/
lemma truncLambda_eq_sum_rad_squarefree {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) :
    truncLambda R n =
      ∑ e ∈ (rad (powerfulPart n)).divisors, (μ e : ℝ) *
        ∑ d ∈ (squarefreePart n).divisors,
          (μ d : ℝ) * max (Real.log R - Real.log (e : ℝ) - Real.log (d : ℝ)) 0 := by
  rw [truncLambda_eq_sum_posPart hR, sum_moebius_divisors_eq_rad hn]
  rw [← rad_powerfulPart_mul_squarefreePart hn]
  have hcop : Nat.Coprime (rad (powerfulPart n)) (squarefreePart n) :=
    (coprime_powerfulPart_squarefreePart n).coprime_dvd_left (rad_dvd (powerfulPart_pos n).ne')
  rw [sum_divisors_mul_of_coprime hcop]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he_dvd : e ∣ rad (powerfulPart n) := Nat.dvd_of_mem_divisors he
  have hd_dvd : d ∣ squarefreePart n := Nat.dvd_of_mem_divisors hd
  have hcop_ed : Nat.Coprime e d := hcop.coprime_dvd_left he_dvd |>.coprime_dvd_right hd_dvd
  have hμ : (μ (e * d) : ℝ) = (μ e : ℝ) * (μ d : ℝ) := by
    exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hcop_ed
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  rw [hμ, Nat.cast_mul, Real.log_mul he_pos.ne' hd_pos.ne']
  ring_nf

/-- Pairing squarefree divisors of `n` using a prime factor `r ∣ n` gives the Lipschitz bound
`|truncLambda R n| ≤ log r * |(rad n).divisors|`. -/
lemma abs_truncLambda_le_of_prime_dvd {R : ℝ} (hR : 0 < R) {n r : ℕ} (hn : n ≠ 0)
    (hr : r.Prime) (hrn : r ∣ n) :
    |truncLambda R n| ≤ Real.log (r : ℝ) * ((rad n).divisors.card : ℝ) := by
  rw [truncLambda_eq_sum_posPart hR, sum_moebius_divisors_eq_rad hn]
  have hr_rad : r ∣ rad n := (prime_dvd_rad_iff hr).mpr ⟨hrn, hn⟩
  set m := rad n / r with hm_def
  have hrm : r * m = rad n := Nat.mul_div_cancel' hr_rad
  have hcop : Nat.Coprime r m := by
    have hsq := rad_squarefree n
    rw [← hrm] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1
  have hsum_split :
      ∑ d ∈ (rad n).divisors, (μ d : ℝ) * max (Real.log R - Real.log (d : ℝ)) 0 =
      ∑ d ∈ m.divisors,
        (μ d : ℝ) * (max (Real.log R - Real.log (d : ℝ)) 0 -
                     max (Real.log R - Real.log (d : ℝ) - Real.log (r : ℝ)) 0) := by
    rw [← hrm, sum_divisors_mul_of_coprime hcop]
    rw [hr.divisors, Finset.sum_pair hr.one_lt.ne]
    have hμr : (μ r : ℝ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime hr]
      norm_num
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
    have hcop_rd : Nat.Coprime r d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
    have hμrd : (μ (r * d) : ℝ) = -(μ d : ℝ) := by
      have h := isMultiplicative_moebius.map_mul_of_coprime hcop_rd
      have h' : (μ (r * d) : ℝ) = (μ r : ℝ) * (μ d : ℝ) := by exact_mod_cast h
      rw [h', hμr]; ring
    rw [one_mul, hμrd, Nat.cast_mul, Real.log_mul hr_pos.ne' hd_pos.ne']
    ring_nf
  rw [hsum_split]
  have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr.one_lt.le)
  calc |∑ d ∈ m.divisors,
          (μ d : ℝ) * (max (Real.log R - Real.log (d : ℝ)) 0 -
                       max (Real.log R - Real.log (d : ℝ) - Real.log (r : ℝ)) 0)|
      ≤ ∑ d ∈ m.divisors, Real.log (r : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul]
        have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hdiff : |max (Real.log R - Real.log (d : ℝ)) 0 -
                      max (Real.log R - Real.log (d : ℝ) - Real.log (r : ℝ)) 0| ≤
            Real.log (r : ℝ) := by
          rw [abs_le]
          constructor <;> cases le_total (Real.log R - Real.log (d : ℝ)) 0 <;>
            cases le_total (Real.log R - Real.log (d : ℝ) - Real.log (r : ℝ)) 0 <;>
            simp_all <;> linarith
        calc |(μ d : ℝ)| * |max (Real.log R - Real.log (d : ℝ)) 0 -
                            max (Real.log R - Real.log (d : ℝ) - Real.log (r : ℝ)) 0|
            ≤ 1 * Real.log (r : ℝ) := mul_le_mul hμ hdiff (abs_nonneg _) zero_le_one
          _ = Real.log (r : ℝ) := one_mul _
    _ = Real.log (r : ℝ) * (m.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ Real.log (r : ℝ) * ((rad n).divisors.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hlogr
        have hm_dvd : m ∣ rad n := ⟨r, by rw [mul_comm, hrm]⟩
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (rad_ne_zero n) hm_dvd)

end TruncatedMangoldtHolder
