import Mathlib
import TruncatedMangoldtHolder.Defs
import TruncatedMangoldtHolder.ArithTools
import TruncatedMangoldtHolder.PrimeCosineBound
import TruncatedMangoldtHolder.HingeKernel
import TruncatedMangoldtHolder.WeightedPlancherel
import TruncatedMangoldtHolder.SelbergSieve

/-!
# Arithmetic, Analytic, and Dyadic Helpers for Endpoint Sieve Majorants

This file supplies the modular building blocks used in `EndpointMajorants.lean` to construct
the five `SieveLabel` majorants and handle the non-bulk tails:

1. **Smooth/rough factorization and marked divisors** (`factor_smooth_rough`, `exists_marked_divisor`,
   `squarefree_two_smallest_primes`).
2. **Hinge-kernel divisor expansions and pointwise bounds** (`lambdaExp_eq_sum_hingeKernel`,
   `lambdaExp_sub_eq_sum_hingeDiff`, `abs_lambdaExp_sub_le_of_prime_dvd`,
   `abs_hingeKernel_two_prime_le`, `abs_hingeDiff_two_prime_le`).
3. **Large-core Rankin tail bound and prime-pair summation** (`rankin_large_core_bound`,
   `rankin_decay_pow`, `sum_pq_prime_kernel_bound`).
4. **Unit-log bin summation helpers** (`sum_unit_log_bins_rough`, `sum_unit_log_bins_binSup`).
5. **Dyadic interval partitioning and non-bulk tail bounds** (`dyadicCover`,
   `tail_prefix_and_powerful_bound`).
-/

open scoped BigOperators
open Classical

namespace TruncatedMangoldtHolder

/-! ### Section 1: Smooth/rough factorization and marked divisors -/

/-- Every nonzero squarefree integer `v` factors as `v = a * b` where `a` is supported on primes
`≤ u`, `b` is `u`-rough, `b` is squarefree, and `Nat.Coprime a b`. -/
lemma factor_smooth_rough (u : ℝ) {v : ℕ} (hv : Squarefree v) :
    ∃ a b : ℕ,
      v = a * b ∧
      a ∈ squarefreeOn ((Finset.Icc 2 ⌊u⌋₊).filter Nat.Prime) ∧
      Squarefree b ∧ IsRough u b ∧ Nat.Coprime a b := by
  let S₁ : Finset ℕ := v.primeFactors.filter (fun p => (p : ℝ) ≤ u)
  let S₂ : Finset ℕ := v.primeFactors.filter (fun p => ¬ (p : ℝ) ≤ u)
  let a : ℕ := ∏ p ∈ S₁, p
  let b : ℕ := ∏ p ∈ S₂, p
  have hv_prod : v = ∏ p ∈ v.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hv).symm
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S₁ ∪ S₂ = v.primeFactors := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hab_eq : v = a * b := by
    rw [hv_prod, ← hunion, Finset.prod_union hdisj]
  have ha_dvd : a ∣ v := ⟨b, hab_eq⟩
  have hb_dvd : b ∣ v := ⟨a, by rw [hab_eq, mul_comm]⟩
  have ha_sq : Squarefree a := hv.squarefree_of_dvd ha_dvd
  have hb_sq : Squarefree b := hv.squarefree_of_dvd hb_dvd
  have hcop : Nat.Coprime a b := Nat.coprime_of_squarefree_mul (hab_eq ▸ hv)
  have hS1_sub : S₁ ⊆ (Finset.Icc 2 ⌊u⌋₊).filter Nat.Prime := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hle := (Finset.mem_filter.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, Nat.le_floor hle⟩, hpp⟩
  have ha_mem : a ∈ squarefreeOn ((Finset.Icc 2 ⌊u⌋₊).filter Nat.Prime) := by
    rw [mem_squarefreeOn_iff (fun _ hr => (Finset.mem_filter.mp hr).2)]
    refine ⟨ha_sq.ne_zero, ha_sq, fun p hp hpa => ?_⟩
    have hpS1 : p ∈ S₁ := by
      have h1 : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha_sq.ne_zero⟩
      -- Every prime dividing `∏ q ∈ S₁, q` belongs to `S₁`.
      have hmem : ∃ q ∈ S₁, p ∣ q := Prime.exists_mem_finset_dvd hp.prime hpa
      rcases hmem with ⟨q, hq, hpq⟩
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rcases (Nat.dvd_prime hqp).mp hpq with rfl | rfl
      · exact absurd rfl hp.ne_one
      · exact hq
    exact hS1_sub hpS1
  have hb_rough : IsRough u b := by
    intro p hp hpb
    have hmem : ∃ q ∈ S₂, p ∣ q := Prime.exists_mem_finset_dvd hp.prime hpb
    rcases hmem with ⟨q, hq, hpq⟩
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rcases (Nat.dvd_prime hqp).mp hpq with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact lt_of_not_ge (Finset.mem_filter.mp hq).2
  exact ⟨a, b, hab_eq, ha_mem, hb_sq, hb_rough, hcop⟩

/-- Same smooth/rough factorization restricted to a `q`-rough squarefree integer `w`:
`w = A * B` with `A ∈ squarefreeOn ((Ioc q ⌊Z⌋₊).filter Prime)` and `IsRough Z B`. -/
lemma factor_qrough_smooth_rough {q : ℕ} {Z : ℝ} {w : ℕ}
    (hw : Squarefree w) (hwq : IsRough (q : ℝ) w) :
    ∃ A B : ℕ,
      w = A * B ∧
      A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime) ∧
      Squarefree B ∧ IsRough Z B ∧ Nat.Coprime A B := by
  obtain ⟨A, B, hAB, hA_mem, hB_sq, hB_rough, hcop⟩ := factor_smooth_rough Z hw
  refine ⟨A, B, hAB, ?_, hB_sq, hB_rough, hcop⟩
  have hA_info := (mem_squarefreeOn_iff (fun _ hr => (Finset.mem_filter.mp hr).2)).mp hA_mem
  rw [mem_squarefreeOn_iff (fun _ hr => (Finset.mem_filter.mp hr).2)]
  refine ⟨hA_info.1, hA_info.2.1, fun p hp hpA => ?_⟩
  have h1 := hA_info.2.2 p hp hpA
  have hle : p ≤ ⌊Z⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
  have hgt : q < p := by
    have hpw : p ∣ w := hpA.trans ⟨B, hAB⟩
    have hlt : (q : ℝ) < (p : ℝ) := hwq p hp hpw
    exact_mod_cast hlt
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle⟩, hp⟩

/-- **Marked Divisor Lemma:**
If `A ∈ squarefreeOn S` with every prime `p ∈ S` satisfying `(p : ℝ) ≤ Z`, and `T < (A : ℝ)`
with `1 ≤ T`, then there exists a divisor `D ∣ A` in `squarefreeOn S` with `T < (D : ℝ) ≤ T * Z`. -/
lemma exists_marked_divisor {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {T Z : ℝ} (hT : 1 ≤ T) (hZ : ∀ p ∈ S, (p : ℝ) ≤ Z) :
    ∀ {A : ℕ}, A ∈ squarefreeOn S → T < (A : ℝ) →
      ∃ D : ℕ, D ∣ A ∧ D ∈ squarefreeOn S ∧ T < (D : ℝ) ∧ (D : ℝ) ≤ T * Z := by
  suffices h : ∀ k : ℕ, ∀ A : ℕ, A ∈ squarefreeOn S → A.primeFactors.card = k → T < (A : ℝ) →
      ∃ D : ℕ, D ∣ A ∧ D ∈ squarefreeOn S ∧ T < (D : ℝ) ∧ (D : ℝ) ≤ T * Z from
    fun {A} hA hAT => h A.primeFactors.card A hA rfl hAT
  intro k
  induction k with
  | zero =>
    intro A hA hcard hAT
    have hA0 : A ≠ 0 := ((mem_squarefreeOn_iff hS).mp hA).1
    have hA1 : A = 1 := by
      by_contra hne
      have hgt1 : 1 < A := by omega
      have := (Nat.nonempty_primeFactors.mpr hgt1).card_pos
      omega
    subst hA1; simp at hAT; linarith
  | succ k ih =>
    intro A hA hcard hAT
    have hA_info := (mem_squarefreeOn_iff hS).mp hA
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < A.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpA : p ∣ A := Nat.dvd_of_mem_primeFactors hp_mem
    have hpS : p ∈ S := hA_info.2.2 p hp hpA
    obtain ⟨A', rfl⟩ := hpA
    have hA'0 : A' ≠ 0 := right_ne_zero_of_mul hA_info.1
    have hcop : Nat.Coprime p A' := hp.coprime_iff_not_dvd.mpr fun hdvd =>
      hp.not_isUnit (hA_info.2.1 p (mul_dvd_mul_left p hdvd))
    have hA'_sq : Squarefree A' := hA_info.2.1.squarefree_of_dvd (dvd_mul_left A' p)
    have hpf : (p * A').primeFactors = insert p A'.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hA'0, hp.primeFactors]; ext q; simp
    have hp_not : p ∉ A'.primeFactors := fun h =>
      hp.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mem_primeFactors h)
    have hcard' : A'.primeFactors.card = k := by
      rw [hpf, Finset.card_insert_of_notMem hp_not] at hcard; omega
    have hA'_mem : A' ∈ squarefreeOn S := by
      rw [mem_squarefreeOn_iff hS]
      exact ⟨hA'0, hA'_sq, fun r hr hrA' => hA_info.2.2 r hr (hrA'.trans (dvd_mul_left A' p))⟩
    by_cases hgt : T < (A' : ℝ)
    · obtain ⟨D, hDA', hD_mem, hDT, hDZ⟩ := ih A' hA'_mem hcard' hgt
      exact ⟨D, hDA'.trans (dvd_mul_left A' p), hD_mem, hDT, hDZ⟩
    · push Not at hgt
      refine ⟨p * A', dvd_refl _, hA, hAT, ?_⟩
      have hpZ : (p : ℝ) ≤ Z := hZ p hpS
      calc ((p * A' : ℕ) : ℝ) = (A' : ℝ) * (p : ℝ) := by push_cast; ring
        _ ≤ T * Z := mul_le_mul hgt hpZ (Nat.cast_nonneg p) (by linarith)

/-- Classification of a squarefree integer `v` by how many prime factors it has `≤ z`:
either `0` (`IsRough z v`), `1` (`v = p * b` with `p ≤ z`, `IsRough z b`),
or `≥ 2` (`v = p * q * w` with `p < q ≤ z` primes and `IsRough q w`). -/
lemma squarefree_classify_small_primes (z : ℝ) {v : ℕ} (hv : Squarefree v) :
    IsRough z v ∨
    (∃ p b : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧ v = p * b ∧ Squarefree b ∧ IsRough z b ∧ Nat.Coprime p b) ∨
    (∃ p q w : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ (q : ℝ) ≤ z ∧
      v = p * q * w ∧ Squarefree w ∧ IsRough (q : ℝ) w ∧
      Nat.Coprime p q ∧ Nat.Coprime (p * q) w) := by
  let S := v.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
  by_cases h0 : S = ∅
  · left
    intro p hp hpv
    by_contra hle
    push Not at hle
    have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpv, hv.ne_zero⟩, hle⟩
    rw [h0] at hmem; exact Finset.notMem_empty p hmem
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    let p := S.min' hS_ne
    have hp_mem : p ∈ S := Finset.min'_mem S hS_ne
    have hp_pf : p ∈ v.primeFactors := (Finset.mem_filter.mp hp_mem).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_le : (p : ℝ) ≤ z := (Finset.mem_filter.mp hp_mem).2
    have hp_dvd : p ∣ v := Nat.dvd_of_mem_primeFactors hp_pf
    obtain ⟨v₁, hv_eq⟩ := hp_dvd
    have hv1_sq : Squarefree v₁ := hv.squarefree_of_dvd ⟨p, by rw [hv_eq, mul_comm]⟩
    have hcop_pv1 : Nat.Coprime p v₁ := Nat.coprime_of_squarefree_mul (hv_eq ▸ hv)
    let S' := S.erase p
    by_cases h1 : S' = ∅
    · right; left
      refine ⟨p, v₁, hp_prime, hp_le, hv_eq, hv1_sq, ?_, hcop_pv1⟩
      intro r hr hrv1
      by_contra hrle
      push Not at hrle
      have hr_neq : r ≠ p := by
        rintro rfl
        exact hp_prime.not_dvd_one (hcop_pv1.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hrv1)
      have hrS : r ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hr, hrv1.trans ⟨p, by rw [hv_eq, mul_comm]⟩, hv.ne_zero⟩, hrle⟩
      have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hr_neq, hrS⟩
      rw [h1] at hrS'; exact Finset.notMem_empty r hrS'
    · right; right
      have hS'_ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
      let q := S'.min' hS'_ne
      have hq_mem' : q ∈ S' := Finset.min'_mem S' hS'_ne
      have hq_ne_p : q ≠ p := (Finset.mem_erase.mp hq_mem').1
      have hq_mem : q ∈ S := (Finset.mem_erase.mp hq_mem').2
      have hq_pf : q ∈ v.primeFactors := (Finset.mem_filter.mp hq_mem).1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      have hq_le : (q : ℝ) ≤ z := (Finset.mem_filter.mp hq_mem).2
      have hp_lt_q : p < q := lt_of_le_of_ne (Finset.min'_le S q hq_mem) hq_ne_p.symm
      have hq_dvd_v : q ∣ v := Nat.dvd_of_mem_primeFactors hq_pf
      have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hp_lt_q.ne
      have hq_dvd_v1 : q ∣ v₁ := by
        rw [hv_eq] at hq_dvd_v
        exact (hq_prime.dvd_mul.mp hq_dvd_v).resolve_left fun h =>
          hp_lt_q.ne ((Nat.dvd_prime hp_prime).mp h |>.resolve_left hq_prime.ne_one).symm
      obtain ⟨w, hv1_eq⟩ := hq_dvd_v1
      have hvw : v = p * q * w := by rw [hv_eq, hv1_eq, mul_assoc]
      have hw_sq : Squarefree w := hv.squarefree_of_dvd ⟨p * q, by rw [hvw, mul_comm]⟩
      have hcop_pqw : Nat.Coprime (p * q) w := Nat.coprime_of_squarefree_mul (hvw ▸ hv)
      refine ⟨p, q, w, hp_prime, hq_prime, hp_lt_q, hq_le, hvw, hw_sq, ?_, hcop_pq, hcop_pqw⟩
      intro r hr hrw
      have hr_dvd_v : r ∣ v := hrw.trans ⟨p * q, by rw [hvw, mul_comm]⟩
      have hr_ne_p : r ≠ p := by
        rintro rfl
        have h1 : p ∣ Nat.gcd (p * q) w := Nat.dvd_gcd (dvd_mul_right p q) hrw
        rw [hcop_pqw.gcd_eq_one] at h1; exact hp_prime.not_dvd_one h1
      have hr_ne_q : r ≠ q := by
        rintro rfl
        have h1 : q ∣ Nat.gcd (p * q) w := Nat.dvd_gcd (dvd_mul_left q p) hrw
        rw [hcop_pqw.gcd_eq_one] at h1; exact hq_prime.not_dvd_one h1
      by_cases hrz : (r : ℝ) ≤ z
      · have hrS : r ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_v, hv.ne_zero⟩, hrz⟩
        have hrS' : r ∈ S' := Finset.mem_erase.mpr ⟨hr_ne_p, hrS⟩
        have hq_le_r : q ≤ r := Finset.min'_le S' r hrS'
        exact_mod_cast (lt_of_le_of_ne hq_le_r hr_ne_q.symm)
      · push Not at hrz; linarith

/-! ### Section 2: Hinge-kernel divisor expansions and pointwise bounds -/

/-- Exact expansion of `lambdaExp X t n` for `n = P * a * B` with pairwise coprime factors
and squarefree `a, B`: `lambdaExp X t n = ∑_{e ∣ rad P} μ(e) ∑_{d ∣ B} μ(d) hingeKernel a (t log X - log(e d))`. -/
lemma lambdaExp_eq_sum_hingeKernel {X : ℕ} {t : ℝ} (hX : 1 ≤ X) {P a B : ℕ}
    (hP : P ≠ 0) (ha_sq : Squarefree a) (hB_sq : Squarefree B)
    (hcop_Pa : Nat.Coprime P a) (hcop_PB : Nat.Coprime P B) (hcop_aB : Nat.Coprime a B) :
    lambdaExp X t (P * a * B) =
      ∑ e ∈ (rad P).divisors, (ArithmeticFunction.moebius e : ℝ) *
        ∑ d ∈ B.divisors, (ArithmeticFunction.moebius d : ℝ) *
          hingeKernel a (t * Real.log (X : ℝ) - Real.log ((e * d : ℕ) : ℝ)) := by
  have ha0 : a ≠ 0 := ha_sq.ne_zero
  have hB0 : B ≠ 0 := hB_sq.ne_zero
  have hn0 : P * a * B ≠ 0 := mul_ne_zero (mul_ne_zero hP ha0) hB0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hR_pos : 0 < (X : ℝ) ^ t := Real.rpow_pos_of_pos hXpos t
  unfold lambdaExp
  rw [truncLambda_eq_sum_posPart hR_pos, sum_moebius_divisors_eq_rad hn0, Real.log_rpow hXpos]
  -- `rad (P * a * B) = rad P * a * B` since `a, B` are squarefree and pairwise coprime!
  have hrad_sq : ∀ m : ℕ, Squarefree m → rad m = m := fun m hm => by
    unfold rad; exact Nat.prod_primeFactors_of_squarefree hm
  have hrad_mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → Nat.Coprime x y → rad (x * y) = rad x * rad y := by
    intro x y hx hy hcop
    unfold rad
    have hdisj : Disjoint x.primeFactors y.primeFactors := by
      rw [Finset.disjoint_left]; intro p hpx hpy
      have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpx) (Nat.dvd_of_mem_primeFactors hpy)
      rw [hcop.gcd_eq_one] at hdvd; exact (Nat.prime_of_mem_primeFactors hpx).not_dvd_one hdvd
    rw [Nat.primeFactors_mul hx hy, Finset.prod_union hdisj]
  have hrad_eq : rad (P * a * B) = rad P * (B * a) := by
    rw [hrad_mul (P * a) B (mul_ne_zero hP ha0) hB0 (hcop_PB.mul_left hcop_aB),
      hrad_mul P a hP ha0 hcop_Pa, hrad_sq a ha_sq, hrad_sq B hB_sq]
    ring
  have hcop_radP_Ba : Nat.Coprime (rad P) (B * a) :=
    (hcop_PB.mul_right hcop_Pa).coprime_dvd_left (rad_dvd hP)
  rw [hrad_eq, sum_divisors_mul_of_coprime hcop_radP_Ba]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sum_divisors_mul_of_coprime hcop_aB.symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  unfold hingeKernel
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have he_dvd : e ∣ rad P := Nat.dvd_of_mem_divisors he
  have hd_dvd : d ∣ B := Nat.dvd_of_mem_divisors hd
  have hc_dvd : c ∣ a := Nat.dvd_of_mem_divisors hc
  have hcop_dc : Nat.Coprime d c := hcop_aB.symm.coprime_dvd_left hd_dvd |>.coprime_dvd_right hc_dvd
  have hcop_e_dc : Nat.Coprime e (d * c) :=
    (hcop_radP_Ba.coprime_dvd_left he_dvd).coprime_dvd_right (mul_dvd_mul hd_dvd hc_dvd)
  have hμ : (ArithmeticFunction.moebius (e * (d * c)) : ℝ) =
      (ArithmeticFunction.moebius e : ℝ) * ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius c : ℝ)) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_e_dc,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dc]
    push_cast; ring
  have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hc0 : c ≠ 0 := (Nat.pos_of_mem_divisors hc).ne'
  have hlog : Real.log ((e * (d * c) : ℕ) : ℝ) = Real.log ((e * d : ℕ) : ℝ) + Real.log (c : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hμ, hlog]
  have hsub : t * Real.log (X : ℝ) - (Real.log ((e * d : ℕ) : ℝ) + Real.log (c : ℝ)) =
      t * Real.log (X : ℝ) - Real.log ((e * d : ℕ) : ℝ) - Real.log (c : ℝ) := by ring
  rw [hsub]; ring

/-- Same exact expansion for the cutoff difference `lambdaExp X t n - lambdaExp X s n`
with `H = (t - s) * log X`:
`lambdaExp X t n - lambdaExp X s n = ∑_{e ∣ rad P} μ(e) ∑_{d ∣ B} μ(d) hingeDiff a H (s log X - log(e d))`. -/
lemma lambdaExp_sub_eq_sum_hingeDiff {X : ℕ} {s t : ℝ} (hX : 1 ≤ X) {P a B : ℕ}
    (hP : P ≠ 0) (ha_sq : Squarefree a) (hB_sq : Squarefree B)
    (hcop_Pa : Nat.Coprime P a) (hcop_PB : Nat.Coprime P B) (hcop_aB : Nat.Coprime a B) :
    lambdaExp X t (P * a * B) - lambdaExp X s (P * a * B) =
      ∑ e ∈ (rad P).divisors, (ArithmeticFunction.moebius e : ℝ) *
        ∑ d ∈ B.divisors, (ArithmeticFunction.moebius d : ℝ) *
          hingeDiff a ((t - s) * Real.log (X : ℝ)) (s * Real.log (X : ℝ) - Real.log ((e * d : ℕ) : ℝ)) := by
  rw [lambdaExp_eq_sum_hingeKernel hX hP ha_sq hB_sq hcop_Pa hcop_PB hcop_aB,
      lambdaExp_eq_sum_hingeKernel hX hP ha_sq hB_sq hcop_Pa hcop_PB hcop_aB,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_sub]
  congr 1
  unfold hingeDiff
  congr 1
  congr 1
  ring

/-- Single-prime pairing bound for the cutoff difference: if `p.Prime` and `p ∣ n` (`n ≠ 0`),
then `|lambdaExp X t n - lambdaExp X s n| ≤ 4 * (rad (n / p)).divisors.card * min (log p) (|t - s| * log X)`
whenever `X ≥ 1`. -/
lemma abs_lambdaExp_sub_le_of_prime_dvd {X : ℕ} {s t : ℝ} (hX : 1 ≤ X)
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    |lambdaExp X t n - lambdaExp X s n| ≤
      4 * ((rad (n / p)).divisors.card : ℝ) * min (Real.log (p : ℝ)) (|t - s| * Real.log (X : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hrad_card : ((rad n).divisors.card : ℝ) ≤ 2 * ((rad (n / p)).divisors.card : ℝ) := by
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
    have hnp0 : n / p ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn hmul.symm
    by_cases hpd : p ∣ n / p
    · have hpf : n.primeFactors = (n / p).primeFactors := by
        ext q; simp only [Nat.mem_primeFactors, hn, hnp0, ne_eq, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hq, hqn⟩
          rw [← hmul] at hqn
          rcases hq.dvd_mul.mp hqn with hqp | hqnp
          · rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl
            · exact absurd rfl hq.ne_one
            · exact ⟨hq, hpd⟩
          · exact ⟨hq, hqnp⟩
        · rintro ⟨hq, hqnp⟩; exact ⟨hq, hqnp.trans (Nat.div_dvd_of_dvd hpn)⟩
      have hrad_eq : rad n = rad (n / p) := by unfold rad; rw [hpf]
      rw [hrad_eq]; linarith [Nat.cast_nonneg (α := ℝ) (rad (n / p)).divisors.card]
    · have hcop : Nat.Coprime p (rad (n / p)) := hp.coprime_iff_not_dvd.mpr fun h =>
        hpd (((prime_dvd_rad_iff hp).mp h).1)
      have hpf : n.primeFactors = insert p (n / p).primeFactors := by
        conv_lhs => rw [← hmul]
        rw [Nat.primeFactors_mul hp.ne_zero hnp0, hp.primeFactors]
        ext q; simp
      have hp_not : p ∉ (n / p).primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
      have hrad_eq : rad n = p * rad (n / p) := by
        unfold rad; rw [hpf, Finset.prod_insert hp_not]
      rw [hrad_eq, hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.ne_one.symm]
      push_cast; linarith
  have h1 : |lambdaExp X t n - lambdaExp X s n| ≤
      4 * ((rad (n / p)).divisors.card : ℝ) * Real.log (p : ℝ) := by
    have ht' := abs_truncLambda_le_of_prime_dvd (Real.rpow_pos_of_pos hXpos t) hn hp hpn
    have hs' := abs_truncLambda_le_of_prime_dvd (Real.rpow_pos_of_pos hXpos s) hn hp hpn
    have htri := abs_sub (lambdaExp X t n) (lambdaExp X s n)
    unfold lambdaExp at htri ⊢
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    nlinarith
  have h2 : |lambdaExp X t n - lambdaExp X s n| ≤
      4 * ((rad (n / p)).divisors.card : ℝ) * (|t - s| * Real.log (X : ℝ)) := by
    unfold lambdaExp
    rw [truncLambda_eq_sum_posPart (Real.rpow_pos_of_pos hXpos t),
        sum_moebius_divisors_eq_rad hn,
        truncLambda_eq_sum_posPart (Real.rpow_pos_of_pos hXpos s),
        sum_moebius_divisors_eq_rad hn,
        ← Finset.sum_sub_distrib, Real.log_rpow hXpos, Real.log_rpow hXpos]
    calc |∑ d ∈ (rad n).divisors, ((ArithmeticFunction.moebius d : ℝ) * max (t * Real.log (X : ℝ) - Real.log (d : ℝ)) 0 -
            (ArithmeticFunction.moebius d : ℝ) * max (s * Real.log (X : ℝ) - Real.log (d : ℝ)) 0)|
        ≤ ∑ d ∈ (rad n).divisors, |(ArithmeticFunction.moebius d : ℝ) *
            (max (t * Real.log (X : ℝ) - Real.log (d : ℝ)) 0 - max (s * Real.log (X : ℝ) - Real.log (d : ℝ)) 0)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun d _ => by rw [mul_sub]
      _ ≤ ∑ _d ∈ (rad n).divisors, |t - s| * Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
              push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
          have hlip : |max (t * Real.log (X : ℝ) - Real.log (d : ℝ)) 0 - max (s * Real.log (X : ℝ) - Real.log (d : ℝ)) 0| ≤
              |t - s| * Real.log (X : ℝ) := by
            have h := abs_max_sub_max_le_abs (t * Real.log (X : ℝ) - Real.log (d : ℝ)) (s * Real.log (X : ℝ) - Real.log (d : ℝ)) 0
            have hsimp : (t * Real.log (X : ℝ) - Real.log (d : ℝ)) - (s * Real.log (X : ℝ) - Real.log (d : ℝ)) =
                (t - s) * Real.log (X : ℝ) := by ring
            rw [hsimp, abs_mul, abs_of_nonneg hlogX] at h
            exact h
          calc |(ArithmeticFunction.moebius d : ℝ)| * |max _ 0 - max _ 0|
              ≤ 1 * (|t - s| * Real.log (X : ℝ)) := mul_le_mul hμ hlip (abs_nonneg _) zero_le_one
            _ = |t - s| * Real.log (X : ℝ) := one_mul _
      _ = ((rad n).divisors.card : ℝ) * (|t - s| * Real.log (X : ℝ)) := by simp
      _ ≤ 4 * ((rad (n / p)).divisors.card : ℝ) * (|t - s| * Real.log (X : ℝ)) := by
          have : ((rad n).divisors.card : ℝ) ≤ 4 * ((rad (n / p)).divisors.card : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) (rad (n / p)).divisors.card]
          exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min h1 h2

/-- Pointwise bound on the two-prime hinge kernel: for primes `p < q`,
`|hingeKernel (p * q) u| ≤ log p` for all `u : ℝ`. -/
lemma abs_hingeKernel_two_prime_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (u : ℝ) :
    |hingeKernel (p * q) u| ≤ Real.log (p : ℝ) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  unfold hingeKernel
  rw [sum_divisors_mul_of_coprime hcop, hp.divisors, hq.divisors]
  simp only [Finset.sum_pair hp.ne_one.symm, Finset.sum_pair hq.ne_one.symm]
  have hμ1 : (ArithmeticFunction.moebius (1 * 1) : ℝ) = 1 := by simp
  have hμp : (ArithmeticFunction.moebius (p * 1) : ℝ) = -1 := by
    rw [mul_one, ArithmeticFunction.moebius_apply_prime hp]; simp
  have hμq : (ArithmeticFunction.moebius (1 * q) : ℝ) = -1 := by
    rw [one_mul, ArithmeticFunction.moebius_apply_prime hq]; simp
  have hμpq : (ArithmeticFunction.moebius (p * q) : ℝ) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  rw [hμ1, hμp, hμq, hμpq]
  have hlog1 : Real.log ((1 * 1 : ℕ) : ℝ) = 0 := by simp
  have hlogp : Real.log ((p * 1 : ℕ) : ℝ) = Real.log (p : ℝ) := by simp
  have hlogq : Real.log ((1 * q : ℕ) : ℝ) = Real.log (q : ℝ) := by simp
  have hlogpq : Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
    push_cast; exact Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)
  rw [hlog1, hlogp, hlogq, hlogpq]
  have hstep : ∀ x : ℝ, 0 ≤ max x 0 - max (x - Real.log (p : ℝ)) 0 ∧
      max x 0 - max (x - Real.log (p : ℝ)) 0 ≤ Real.log (p : ℝ) := by
    intro x
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    constructor
    · exact sub_nonneg.mpr (max_le_max_right 0 (by linarith))
    · by_cases h1 : x ≤ 0
      · rw [max_eq_right h1, max_eq_right (by linarith)]; linarith
      · push Not at h1
        rw [max_eq_left h1.le]
        by_cases h2 : x - Real.log (p : ℝ) ≤ 0
        · rw [max_eq_right h2]; linarith
        · push Not at h2; rw [max_eq_left h2.le]; linarith
  have hA := hstep u
  have hB := hstep (u - Real.log (q : ℝ))
  have heq : 1 * max (u - 0) 0 + -1 * max (u - Real.log (q : ℝ)) 0 +
      (-1 * max (u - Real.log (p : ℝ)) 0 + 1 * max (u - (Real.log (p : ℝ) + Real.log (q : ℝ))) 0) =
      (max u 0 - max (u - Real.log (p : ℝ)) 0) -
      (max (u - Real.log (q : ℝ)) 0 - max (u - Real.log (q : ℝ) - Real.log (p : ℝ)) 0) := by
    have h0 : u - 0 = u := sub_zero u
    have h1 : u - (Real.log (p : ℝ) + Real.log (q : ℝ)) = u - Real.log (q : ℝ) - Real.log (p : ℝ) := by ring
    rw [h0, h1]; ring
  rw [heq, abs_le]
  constructor <;> linarith

/-- Pointwise bound on the two-prime hinge difference: for primes `p < q` and `H ≥ 0`,
`|hingeDiff (p * q) H u| ≤ 2 * H` for all `u : ℝ`. -/
lemma abs_hingeDiff_two_prime_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {H : ℝ} (hH : 0 ≤ H) (u : ℝ) :
    |hingeDiff (p * q) H u| ≤ 2 * H := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  unfold hingeDiff hingeKernel
  have hμ1 : (ArithmeticFunction.moebius (1 * 1) : ℝ) = 1 := by simp
  have hμp : (ArithmeticFunction.moebius (p * 1) : ℝ) = -1 := by
    rw [mul_one, ArithmeticFunction.moebius_apply_prime hp]; simp
  have hμq : (ArithmeticFunction.moebius (1 * q) : ℝ) = -1 := by
    rw [one_mul, ArithmeticFunction.moebius_apply_prime hq]; simp
  have hμpq : (ArithmeticFunction.moebius (p * q) : ℝ) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  simp only [sum_divisors_mul_of_coprime hcop, hp.divisors, hq.divisors,
    Finset.sum_pair hp.ne_one.symm, Finset.sum_pair hq.ne_one.symm, hμ1, hμp, hμq, hμpq]
  have hlip : ∀ a : ℝ, 0 ≤ max (a + H) 0 - max a 0 ∧ max (a + H) 0 - max a 0 ≤ H := by
    intro a
    constructor
    · exact sub_nonneg.mpr (max_le_max_right 0 (by linarith))
    · by_cases h1 : a + H ≤ 0
      · rw [max_eq_right h1, max_eq_right (by linarith)]; linarith
      · push Not at h1
        rw [max_eq_left h1.le]
        by_cases h2 : a ≤ 0
        · rw [max_eq_right h2]; linarith
        · push Not at h2; rw [max_eq_left h2.le]; linarith
  have h1 := hlip (u - Real.log ((1 * 1 : ℕ) : ℝ))
  have h2 := hlip (u - Real.log ((1 * q : ℕ) : ℝ))
  have h3 := hlip (u - Real.log ((p * 1 : ℕ) : ℝ))
  have h4 := hlip (u - Real.log ((p * q : ℕ) : ℝ))
  have hre : ∀ c : ℝ, u + H - c = (u - c) + H := fun c => by ring
  simp only [hre]
  rw [abs_le]
  constructor <;> linarith

/-! ### Section 3: Large-core Rankin tail bound and prime-pair summation -/

/-- **Large-Core Rankin Bound:**
There exists an absolute constant `C_rk0 > 0` such that for any prime `q`, real `V_q ≥ log q`,
`Z_q = exp V_q`, `S_q = (Ioc q ⌊Z_q⌋₊).filter Prime`, and `T ≥ 1`:
`∑_{D ∈ squarefreeOn S_q, T < D} s(D) / D ≤ C_rk0 * (V_q / log q)^12 * exp(-log T / V_q)`. -/
lemma rankin_large_core_bound :
    ∃ C_rk0 : ℝ, 0 < C_rk0 ∧
      ∀ (q : ℕ) (V_q T : ℝ), q.Prime → Real.log (q : ℝ) ≤ V_q → 1 ≤ T →
        ∑ D ∈ (squarefreeOn ((Finset.Ioc q ⌊Real.exp V_q⌋₊).filter Nat.Prime)).filter (fun D : ℕ => T < (D : ℝ)),
          sWeight D / (D : ℝ) ≤
        C_rk0 * (V_q / Real.log (q : ℝ)) ^ 12 * Real.exp (-Real.log T / V_q) := by
  obtain ⟨C₂, hC₂, hM2⟩ := mertens_second_interval
  refine ⟨Real.exp (12 * C₂), Real.exp_pos _, fun q V_q T hq hlogq_le hT => ?_⟩
  set Z_q := Real.exp V_q
  set S_q := (Finset.Ioc q ⌊Z_q⌋₊).filter Nat.Prime
  have hSq : ∀ r ∈ S_q, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hVq_pos : 0 < V_q := lt_of_lt_of_le hlogq_pos hlogq_le
  set θ : ℝ := 1 / V_q
  have hθ_pos : 0 < θ := div_pos zero_lt_one hVq_pos
  -- Step 1: Rankin weighting by `(D / T)^θ ≥ 1` for `D > T`!
  have hrankin :
      ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)), sWeight D / (D : ℝ) ≤
      Real.exp (-Real.log T / V_q) *
        ∑ D ∈ squarefreeOn S_q, sWeight D * (D : ℝ) ^ θ / (D : ℝ) := by
    rw [Finset.mul_sum]
    have hpt : ∀ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)),
        sWeight D / (D : ℝ) ≤ Real.exp (-Real.log T / V_q) * (sWeight D * (D : ℝ) ^ θ / (D : ℝ)) := by
      intro D hD
      have hDT : T < (D : ℝ) := (Finset.mem_filter.mp hD).2
      have hTpos : 0 < T := by linarith
      have hDpos : 0 < (D : ℝ) := by linarith
      have hexp_eq : Real.exp (-Real.log T / V_q) * (D : ℝ) ^ θ = ((D : ℝ) / T) ^ θ := by
        rw [Real.rpow_def_of_pos (div_pos hDpos hTpos), Real.rpow_def_of_pos hDpos,
          Real.log_div hDpos.ne' hTpos.ne', ← Real.exp_add]
        congr 1; dsimp only [θ]; ring
      have hge1 : 1 ≤ ((D : ℝ) / T) ^ θ := Real.one_le_rpow ((one_le_div hTpos).mpr hDT.le) hθ_pos.le
      calc sWeight D / (D : ℝ)
          ≤ (sWeight D / (D : ℝ)) * ((D : ℝ) / T) ^ θ :=
            le_mul_of_one_le_right (div_nonneg (sWeight_nonneg D) hDpos.le) hge1
        _ = (sWeight D / (D : ℝ)) * (Real.exp (-Real.log T / V_q) * (D : ℝ) ^ θ) := by rw [hexp_eq]
        _ = Real.exp (-Real.log T / V_q) * (sWeight D * (D : ℝ) ^ θ / (D : ℝ)) := by ring
    exact (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun D _ _ =>
        mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg (sWeight_nonneg D) (Real.rpow_nonneg (Nat.cast_nonneg D) _)) (Nat.cast_nonneg D)))
  -- Step 2: Evaluate `∑_{D ∈ squarefreeOn S_q} sWeight D * D^θ / D` as an Euler product!
  have heuler :
      ∑ D ∈ squarefreeOn S_q, sWeight D * (D : ℝ) ^ θ / (D : ℝ) =
      ∏ r ∈ S_q, (1 + sWeight r * (r : ℝ) ^ θ / (r : ℝ)) := by
    refine sum_squarefreeOn_eq_prod hSq (by simp [sWeight_one]) fun a b hcop => ?_
    rw [sWeight_mul_of_coprime hcop, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  -- Step 3: For every `r ∈ S_q`, `r^θ ≤ e ≤ 3` and `sWeight r ≤ 4`, so `s(r) * r^θ / r ≤ 12 / r`!
  have hprod_le :
      ∏ r ∈ S_q, (1 + sWeight r * (r : ℝ) ^ θ / (r : ℝ)) ≤
      Real.exp (12 * C₂) * (V_q / Real.log (q : ℝ)) ^ 12 := by
    have hr_le : ∀ r ∈ S_q, sWeight r * (r : ℝ) ^ θ / (r : ℝ) ≤ 12 / (r : ℝ) := by
      intro r hr
      have hrp := hSq r hr
      have hr_le_Z : (r : ℝ) ≤ Z_q :=
        (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2 : (r : ℝ) ≤ (⌊Z_q⌋₊ : ℝ)).trans
          (Nat.floor_le (Real.exp_pos _).le)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrp.pos
      have hr_rpow : (r : ℝ) ^ θ ≤ 3 := by
        rw [Real.rpow_def_of_pos hr_pos]
        have hlog_le : Real.log (r : ℝ) ≤ V_q := by
          have := Real.log_le_log hr_pos hr_le_Z
          rwa [Real.log_exp] at this
        have h1 : Real.log (r : ℝ) * θ ≤ 1 := by
          dsimp only [θ]; rw [mul_one_div, div_le_one hVq_pos]; exact hlog_le
        exact (Real.exp_le_exp.mpr h1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hs4 := sWeight_prime_le_four hrp
      have hnum : sWeight r * (r : ℝ) ^ θ ≤ 12 := by
        calc sWeight r * (r : ℝ) ^ θ ≤ 4 * 3 := mul_le_mul hs4 hr_rpow (Real.rpow_nonneg hr_pos.le _) (by norm_num)
          _ = 12 := by norm_num
      exact div_le_div_of_nonneg_right hnum hr_pos.le
    have hsum_r : ∑ r ∈ S_q, (1 : ℝ) / (r : ℝ) ≤ Real.log (V_q / Real.log (q : ℝ)) + C₂ := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have hqZ : (q : ℝ) ≤ Z_q := by
        have := Real.exp_le_exp.mpr hlogq_le
        rwa [Real.exp_log (by exact_mod_cast hq.pos)] at this
      have h := hM2 (q : ℝ) Z_q hq2 hqZ
      have hq_fl : ⌊(q : ℝ)⌋₊ = q := Nat.floor_natCast q
      rw [hq_fl, Real.log_exp] at h
      exact h
    calc ∏ r ∈ S_q, (1 + sWeight r * (r : ℝ) ^ θ / (r : ℝ))
        ≤ Real.exp (∑ r ∈ S_q, sWeight r * (r : ℝ) ^ θ / (r : ℝ)) :=
          prod_one_add_le_exp_sum S_q fun r _ =>
            div_nonneg (mul_nonneg (sWeight_nonneg r) (Real.rpow_nonneg (Nat.cast_nonneg r) _)) (Nat.cast_nonneg r)
      _ ≤ Real.exp (∑ r ∈ S_q, 12 / (r : ℝ)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum hr_le)
      _ = Real.exp (12 * ∑ r ∈ S_q, (1 : ℝ) / (r : ℝ)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ Real.exp (12 * (Real.log (V_q / Real.log (q : ℝ)) + C₂)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_r (by norm_num))
      _ = Real.exp (12 * C₂) * Real.exp (((12 : ℕ) : ℝ) * Real.log (V_q / Real.log (q : ℝ))) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ = Real.exp (12 * C₂) * (V_q / Real.log (q : ℝ)) ^ 12 := by
          rw [Real.exp_nat_mul, Real.exp_log (div_pos hVq_pos hlogq_pos)]
  calc ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)), sWeight D / (D : ℝ)
      ≤ Real.exp (-Real.log T / V_q) * (Real.exp (12 * C₂) * (V_q / Real.log (q : ℝ)) ^ 12) :=
        hrankin.trans (mul_le_mul_of_nonneg_left (heuler.symm ▸ hprod_le) (Real.exp_pos _).le)
    _ = Real.exp (12 * C₂) * (V_q / Real.log (q : ℝ)) ^ 12 * Real.exp (-Real.log T / V_q) := by ring

/-- Algebraic decay helper: for any `α ∈ (0, 1)` and `c₀ > 0`, there exists `C > 0` such that
for all `x ≥ 1`, `x ^ (12 * (1 - α)) * exp(-c₀ * x ^ α) ≤ C / x`. -/
lemma rpow_mul_exp_neg_rpow_le {α c₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      x ^ (12 * (1 - α)) * Real.exp (-c₀ * x ^ α) ≤ C / x := by
  let k : ℕ := Nat.ceil ((12 * (1 - α) + 1) / α)
  have hk_ge : 12 * (1 - α) + 1 ≤ (k : ℝ) * α := by
    have h1 := Nat.le_ceil ((12 * (1 - α) + 1) / α)
    exact (div_le_iff₀ hα0).mp h1
  let C : ℝ := (Nat.factorial k : ℝ) / c₀ ^ k
  have hC_pos : 0 < C := div_pos (by exact_mod_cast Nat.factorial_pos k) (pow_pos hc₀ k)
  refine ⟨C, hC_pos, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hu_nn : 0 ≤ c₀ * x ^ α := mul_nonneg hc₀.le (Real.rpow_nonneg hxpos.le α)
  -- `u^k / k! ≤ exp(u)` gives `exp(-u) ≤ k! / u^k`!
  have hexp_ge : (c₀ * x ^ α) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c₀ * x ^ α) :=
    Real.pow_div_factorial_le_exp (c₀ * x ^ α) hu_nn k
  have hneg_le : Real.exp (-c₀ * x ^ α) ≤ C / x ^ ((k : ℝ) * α) := by
    have h1 : Real.exp (-c₀ * x ^ α) = (Real.exp (c₀ * x ^ α))⁻¹ := by
      rw [show -c₀ * x ^ α = -(c₀ * x ^ α) by ring, Real.exp_neg]
    rw [h1]
    have hpow_pos : 0 < (c₀ * x ^ α) ^ k / (Nat.factorial k : ℝ) := by positivity
    have h2 := inv_anti₀ hpow_pos hexp_ge
    refine h2.trans_eq ?_
    rw [inv_div, mul_pow, ← Real.rpow_natCast (x ^ α), ← Real.rpow_mul hxpos.le, mul_comm α (k : ℝ)]
    dsimp only [C]; field_simp [(pow_pos hc₀ k).ne', (Real.rpow_pos_of_pos hxpos _).ne']
  have hpow_le : x ^ (12 * (1 - α)) * x ≤ x ^ ((k : ℝ) * α) := by
    calc x ^ (12 * (1 - α)) * x
        = x ^ (12 * (1 - α)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (12 * (1 - α) + 1) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ ((k : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hx hk_ge
  rw [le_div_iff₀ hxpos]
  calc x ^ (12 * (1 - α)) * Real.exp (-c₀ * x ^ α) * x
      = (x ^ (12 * (1 - α)) * x) * Real.exp (-c₀ * x ^ α) := by ring
    _ ≤ x ^ ((k : ℝ) * α) * (C / x ^ ((k : ℝ) * α)) :=
        mul_le_mul hpow_le hneg_le (Real.exp_pos _).le (Real.rpow_pos_of_pos hxpos _).le
    _ = C := mul_div_cancel₀ C (Real.rpow_pos_of_pos hxpos _).ne'

/-- **Unified Prime-Pair Summation Lemma:**
For any `0 < β < 1`, there exists `C > 0` such that for all `Z_val ≥ 2` and `0 < H ≤ Z_val`,
`∑_{2 ≤ q ≤ exp Z_val, q prime} (s(q) / (q log q)) (log q / Z_val)^β ∑_{p < q, p prime} (s(p) / p) min(log p, H) ≤ C (H / Z_val)^β`. -/
lemma sum_pq_prime_kernel_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z_val H : ℝ, 2 ≤ Z_val → 1 ≤ H → H ≤ Z_val →
      ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z_val⌋₊).filter Nat.Prime,
        (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
          ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H ≤
      C * (H / Z_val) ^ β := by
  obtain ⟨C_min, hC_min, hMin⟩ := sum_prime_min_log_div_le
  obtain ⟨C_dy, hC_dy, hDy⟩ := dyadic_prime_sum_bound hβ0 hβ1
  refine ⟨16 * C_min * C_dy, by positivity, fun Z_val H hZ hH1 hHZ => ?_⟩
  have hH : 0 < H := by linarith
  have hinner : ∀ q ∈ (Finset.Icc 2 ⌊Real.exp Z_val⌋₊).filter Nat.Prime,
      ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H ≤
      4 * C_min * min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) := by
    intro q hq
    have hqp := (Finset.mem_filter.mp hq).2
    calc ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H
        ≤ ∑ p ∈ (Finset.range q).filter Nat.Prime, 4 * (min (Real.log (p : ℝ)) H / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := (Finset.mem_filter.mp hp).2
          have hmn : 0 ≤ min (Real.log (p : ℝ)) H :=
            le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) hH.le
          have hs4 := sWeight_prime_le_four hpp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          calc (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H
              ≤ (4 / (p : ℝ)) * min (Real.log (p : ℝ)) H :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs4 hp_pos.le) hmn
            _ = 4 * (min (Real.log (p : ℝ)) H / (p : ℝ)) := by ring
      _ = 4 * ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (C_min * min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0))) :=
          mul_le_mul_of_nonneg_left (hMin q hqp.two_le H hH1) (by norm_num)
      _ = 4 * C_min * min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) := by ring
  calc ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z_val⌋₊).filter Nat.Prime,
          (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
            ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H
      ≤ ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z_val⌋₊).filter Nat.Prime,
          16 * C_min * ((1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
            min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqp := (Finset.mem_filter.mp hq).2
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
        have hsq4 := sWeight_prime_le_four hqp
        have hmin_nn : 0 ≤ min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) :=
          le_min hlogq.le (mul_nonneg hH.le (by linarith [le_max_right (Real.log (Real.log (q : ℝ) / H)) 0]))
        have hsum_nn : 0 ≤ ∑ p ∈ (Finset.range q).filter Nat.Prime,
            (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H :=
          Finset.sum_nonneg fun p hp =>
            mul_nonneg (div_nonneg (sWeight_nonneg p) (Nat.cast_nonneg p))
              (le_min (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) hH.le)
        have hcoeff : (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β ≤
            (4 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq4 (by positivity))
            (Real.rpow_nonneg (by positivity) β)
        calc (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
                ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H
            ≤ ((4 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β) *
                (4 * C_min * min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0))) :=
              mul_le_mul hcoeff (hinner q hq) hsum_nn (by positivity)
          _ = 16 * C_min * ((1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
                min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0))) := by ring
    _ = 16 * C_min * ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z_val⌋₊).filter Nat.Prime,
          (1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
            min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * C_min * (C_dy * (H / Z_val) ^ β) :=
        mul_le_mul_of_nonneg_left (hDy Z_val H hZ hH hHZ) (by positivity)
    _ = 16 * C_min * C_dy * (H / Z_val) ^ β := by ring

/-! ### Section 4: Unit-log bin summation helpers -/

/-- The unit-log integer bin `unitLogBin l = Icc ⌈exp l⌉₊ ⌊exp (l + 1)⌋₊` for `l : ℕ`. -/
noncomputable def unitLogBin (l : ℕ) : Finset ℕ :=
  Finset.Icc (Nat.ceil (Real.exp (l : ℝ))) (⌊Real.exp ((l : ℝ) + 1)⌋₊)

/-- Every `m ≥ 1` belongs to `unitLogBin ⌊log m⌋₊`, and every `m ∈ unitLogBin l` satisfies
`l ≤ log m ≤ l + 1`. -/
lemma mem_unitLogBin_floor_log {m : ℕ} (hm : 1 ≤ m) :
    m ∈ unitLogBin ⌊Real.log (m : ℝ)⌋₊ := by
  unfold unitLogBin
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hfl_le : (⌊Real.log (m : ℝ)⌋₊ : ℝ) ≤ Real.log (m : ℝ) := Nat.floor_le hlog_nn
  have hfl_gt : Real.log (m : ℝ) < (⌊Real.log (m : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : Real.exp (⌊Real.log (m : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) := by
    have := Real.exp_le_exp.mpr hfl_le; rwa [Real.exp_log hmpos] at this
  have h2 : (m : ℝ) ≤ Real.exp ((⌊Real.log (m : ℝ)⌋₊ : ℝ) + 1) := by
    have := Real.exp_le_exp.mpr hfl_gt.le; rwa [Real.exp_log hmpos] at this
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩

lemma log_mem_Icc_of_mem_unitLogBin {l m : ℕ} (hm : m ∈ unitLogBin l) :
    (l : ℝ) ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ (l : ℝ) + 1 := by
  rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
  have h1R : Real.exp (l : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2R : (m : ℝ) ≤ Real.exp ((l : ℝ) + 1) :=
    (by exact_mod_cast h2 : (m : ℝ) ≤ (⌊Real.exp ((l : ℝ) + 1)⌋₊ : ℝ)).trans (Nat.floor_le (Real.exp_pos _).le)
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h1R
  constructor
  · have := Real.log_le_log (Real.exp_pos _) h1R; rwa [Real.log_exp] at this
  · have := Real.log_le_log hmpos h2R; rwa [Real.log_exp] at this

lemma unitLogBin_ratio_le_four (l : ℕ) :
    ⌊Real.exp ((l : ℝ) + 1)⌋₊ ≤ 4 * Nat.ceil (Real.exp (l : ℝ)) := by
  have h1 : (⌊Real.exp ((l : ℝ) + 1)⌋₊ : ℝ) ≤ 4 * (Nat.ceil (Real.exp (l : ℝ)) : ℝ) := by
    calc (⌊Real.exp ((l : ℝ) + 1)⌋₊ : ℝ)
        ≤ Real.exp ((l : ℝ) + 1) := Nat.floor_le (Real.exp_pos _).le
      _ = Real.exp 1 * Real.exp (l : ℝ) := by rw [Real.exp_add, mul_comm]
      _ ≤ 4 * Real.exp (l : ℝ) := mul_le_mul_of_nonneg_right
          (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_pos _).le
      _ ≤ 4 * (Nat.ceil (Real.exp (l : ℝ)) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  exact_mod_cast h1

/-- Summing `w(l) * s(m) / m` over `l ∈ Icc l_lo l_hi` and `u`-rough `m ∈ unitLogBin l`,
when `C_bin_thr * (max u 2)^200 ≤ exp l_lo`. -/
lemma sum_unitLogBin_rough_le {C_bin_thr C_bin : ℝ}
    (hBin : ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → 1 ≤ A → A ≤ B → B ≤ 4 * A →
      C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) →
      ∑ m ∈ (Finset.Icc A B).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
        C_bin / Real.log (2 * u))
    {u : ℝ} (hu : 1 ≤ u) {l_lo l_hi : ℕ}
    (hlo : C_bin_thr * (max u 2) ^ 200 ≤ Real.exp (l_lo : ℝ))
    (w : ℕ → ℝ) (hw : ∀ l, 0 ≤ w l) :
    ∑ l ∈ Finset.Icc l_lo l_hi, w l *
      ∑ m ∈ (unitLogBin l).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
      (C_bin / Real.log (2 * u)) * ∑ l ∈ Finset.Icc l_lo l_hi, w l := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl_ge : l_lo ≤ l := (Finset.mem_Icc.mp hl).1
  let A := Nat.ceil (Real.exp (l : ℝ))
  let B := ⌊Real.exp ((l : ℝ) + 1)⌋₊
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_ceil (Real.exp (l : ℝ)); rw [show (A : ℝ) = 0 by exact_mod_cast h0] at this
    linarith [Real.exp_pos (l : ℝ)])
  have hAB : A ≤ B := by
    -- `exp(l + 1) - exp(l) = (e - 1) exp(l) ≥ 1.7 * 1 > 1`, so `⌈exp l⌉ ≤ ⌊exp(l + 1)⌋`!
    have hdiff : Real.exp (l : ℝ) + 1 ≤ Real.exp ((l : ℝ) + 1) := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hexp1 : (1 : ℝ) ≤ Real.exp (l : ℝ) := Real.one_le_exp (Nat.cast_nonneg l)
      rw [Real.exp_add]
      nlinarith
    have hA_lt : (A : ℝ) < Real.exp (l : ℝ) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    exact Nat.le_floor (hA_lt.le.trans hdiff)
  have hB4 : B ≤ 4 * A := unitLogBin_ratio_le_four l
  have hA_ge : C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) :=
    hlo.trans ((Real.exp_le_exp.mpr (by exact_mod_cast hl_ge)).trans (Nat.le_ceil _))
  have h1 := hBin A B u hu hA1 hAB hB4 hA_ge
  calc w l * ∑ m ∈ (unitLogBin l).filter (fun m => IsRough u m), sWeight m / (m : ℝ)
      ≤ w l * (C_bin / Real.log (2 * u)) := mul_le_mul_of_nonneg_left h1 (hw l)
    _ = C_bin / Real.log (2 * u) * w l := mul_comm _ _

/-! ### Section 5: Dyadic interval partition and non-bulk tail bounds -/

/-- Recursive partition of `[a, b]` (assuming `1 ≤ a` and `2 * a ≤ b`) into pairwise disjoint
subintervals `[u, v]` each satisfying `a ≤ u`, `v ≤ b`, `u ≤ v ≤ 5 * u`, `u ≤ v - u + 1`,
whose union is `Icc a b`. -/
def dyadicCoverAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, a, b => [(a, b)]
  | fuel + 1, a, b =>
      if b ≤ 4 * a + 2 then [(a, b)]
      else (a, 2 * a) :: dyadicCoverAux fuel (2 * a + 1) b

def dyadicCover (a b : ℕ) : List (ℕ × ℕ) := dyadicCoverAux b a b

lemma dyadicCoverAux_props : ∀ (fuel a b : ℕ), 2 ≤ a → 2 * a ≤ b → b - a ≤ fuel →
    (∀ iv ∈ dyadicCoverAux fuel a b,
      a ≤ iv.1 ∧ iv.2 ≤ b ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ 5 * iv.1 ∧ iv.1 ≤ iv.2 - iv.1 + 1) ∧
    (∀ f : ℕ → ℝ, ∑ n ∈ Finset.Icc a b, f n =
      ((dyadicCoverAux fuel a b).map fun iv => ∑ n ∈ Finset.Icc iv.1 iv.2, f n).sum) ∧
    (((dyadicCoverAux fuel a b).map fun iv => (iv.2 - iv.1 + 1 : ℕ)).sum = b - a + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b ha h2ab hle
    omega
  | succ fuel ih =>
    intro a b ha h2ab hle
    unfold dyadicCoverAux
    split_ifs with hstop
    · refine ⟨?_, ?_, ?_⟩
      · intro iv hiv
        simp only [List.mem_singleton] at hiv; subst hiv
        refine ⟨le_rfl, le_rfl, by omega, by omega, by omega⟩
      · intro f; simp
      · simp
    · have hgt : 4 * a + 2 < b := by omega
      have ha' : 2 ≤ 2 * a + 1 := by omega
      have h2ab' : 2 * (2 * a + 1) ≤ b := by omega
      have hfuel' : b - (2 * a + 1) ≤ fuel := by omega
      obtain ⟨h1, h2, h3⟩ := ih (2 * a + 1) b ha' h2ab' hfuel'
      refine ⟨?_, ?_, ?_⟩
      · intro iv hiv
        rcases List.mem_cons.mp hiv with rfl | htail
        · exact ⟨le_rfl, by omega, by omega, by omega, by omega⟩
        · obtain ⟨u1, u2, u3, u4, u5⟩ := h1 iv htail
          exact ⟨by omega, u2, u3, u4, u5⟩
      · intro f
        simp only [List.map_cons, List.sum_cons]
        rw [← h2 f]
        have hsplit : Finset.Icc a b = Finset.Icc a (2 * a) ∪ Finset.Icc (2 * a + 1) b := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc a (2 * a)) (Finset.Icc (2 * a + 1) b) := by
          rw [Finset.disjoint_left]; intro n h1' h2'
          rw [Finset.mem_Icc] at h1' h2'; omega
        rw [hsplit, Finset.sum_union hdisj]
      · simp only [List.map_cons, List.sum_cons, h3]; omega

private lemma tail_holder_bound_aux (h : ℤ) (X : ℕ) (t u : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hX_exp200 : Real.exp 200 ≤ (X : ℝ)) (hh_le_X4 : (h.natAbs : ℝ) ≤ (X : ℝ) / 4)
    (E : Finset ℕ) (hEI : E ⊆ Finset.Icc 1 X) :
    let L := Real.log (X : ℝ)
    ∑ n ∈ E, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      L ^ 2 * Real.sqrt (E.card : ℝ) * Real.sqrt (3 * (X : ℝ) * (3 * L) ^ 15) := by
  intro L
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hX_exp200
  have hX_ge1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (200 : ℝ)]
    exact_mod_cast this
  have hL_ge200 : 200 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 200) hX_exp200
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hpt_lam : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ m : ℕ, |lambdaExp X r m| ≤ (m.divisors.card : ℝ) * L := by
    intro r hr0 hr1 m
    unfold lambdaExp
    have hR1 : 1 ≤ (X : ℝ) ^ r := Real.one_le_rpow (by exact_mod_cast hX_ge1) hr0
    have h1 := abs_truncLambda_le hR1 m
    rw [Real.log_rpow hX_pos] at h1
    have h2 : r * L ≤ L := mul_le_of_le_one_left hL_pos.le hr1
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  let M2 : ℕ := 2 * X + h.natAbs
  have hM2_le : (M2 : ℝ) ≤ 3 * (X : ℝ) := by dsimp only [M2]; push_cast; linarith
  have hM2_pos : 1 ≤ M2 := by dsimp only [M2]; omega
  have htau4_M2 : ∑ m ∈ Finset.Icc 1 M2, ((m.divisors.card : ℝ) ^ 4) ≤ 3 * (X : ℝ) * (3 * L) ^ 15 := by
    have h1 := sum_divisors_card_pow_four_le M2 hM2_pos
    have hlogM2 : 1 + Real.log (M2 : ℝ) ≤ 3 * L := by
      have hle : Real.log (M2 : ℝ) ≤ Real.log (3 * (X : ℝ)) := Real.log_le_log (by exact_mod_cast hM2_pos) hM2_le
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at hle
      have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
      dsimp only [L]; linarith
    calc ∑ m ∈ Finset.Icc 1 M2, ((m.divisors.card : ℝ) ^ 4)
        ≤ (M2 : ℝ) * (1 + Real.log (M2 : ℝ)) ^ 15 := h1
      _ ≤ (3 * (X : ℝ)) * (3 * L) ^ 15 :=
          mul_le_mul hM2_le (pow_le_pow_left₀ (by positivity) hlogM2 15) (by positivity) (by positivity)
  have hpt : ∀ n ∈ E, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      L ^ 2 * ((n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ)) := by
    intro n _
    rw [abs_mul]
    calc |lambdaExp X t n| * |lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ ((n.divisors.card : ℝ) * L) * ((((n : ℤ) + h).toNat.divisors.card : ℝ) * L) :=
          mul_le_mul (hpt_lam t ht0 ht1 n) (hpt_lam u hu0 hu1 _) (abs_nonneg _) (by positivity)
      _ = L ^ 2 * ((n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ)) := by ring
  have hCS1 : ∑ n ∈ E, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ) ≤
      Real.sqrt (E.card : ℝ) *
        Real.sqrt (∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2 * (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2)) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ))
      (fun n => (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hsq
    have hsum_nn : 0 ≤ ∑ n ∈ E, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (Nat.cast_nonneg E.card)]
    exact Real.sqrt_le_sqrt hsq
  have hCS2 : ∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2 * (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2) ≤
      3 * (X : ℝ) * (3 * L) ^ 15 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq E
      (fun n => (n.divisors.card : ℝ) ^ 2) (fun n => (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2)
    have h1_le : ∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2) ^ 2 ≤ 3 * (X : ℝ) * (3 * L) ^ 15 := by
      have hsub : E ⊆ Finset.Icc 1 M2 := fun n hn => by
        rcases Finset.mem_Icc.mp (hEI hn) with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, by dsimp only [M2]; omega⟩
      calc ∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2) ^ 2
          = ∑ n ∈ E, (n.divisors.card : ℝ) ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ m ∈ Finset.Icc 1 M2, (m.divisors.card : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 3 * (X : ℝ) * (3 * L) ^ 15 := htau4_M2
    have h2_le : ∑ n ∈ E, ((((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2) ^ 2 ≤ 3 * (X : ℝ) * (3 * L) ^ 15 := by
      let E_pos : Finset ℕ := E.filter (fun n : ℕ => 0 < (n : ℤ) + h)
      have hzero : ∑ n ∈ E, ((((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2) ^ 2 =
          ∑ n ∈ E_pos, ((((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 4) := by
        rw [← Finset.sum_filter_add_sum_filter_not E (fun n : ℕ => 0 < (n : ℤ) + h)]
        have hrem : ∑ n ∈ E.filter (fun n : ℕ => ¬ 0 < (n : ℤ) + h),
            ((((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have h0 : ((n : ℤ) + h).toNat = 0 := Int.toNat_eq_zero.mpr (not_lt.mp (Finset.mem_filter.mp hn).2)
          rw [h0]; simp
        rw [hrem, add_zero]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hzero]
      have hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) + h).toNat) (E_pos : Set ℕ) := by
        intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at heq; omega
      have hsub : E_pos.image (fun n : ℕ => ((n : ℤ) + h).toNat) ⊆ Finset.Icc 1 M2 := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hnI := Finset.mem_Icc.mp (hEI (Finset.mem_filter.mp hn).1)
        have hpos := (Finset.mem_filter.mp hn).2
        have hh_le : h ≤ (h.natAbs : ℤ) := Int.le_natAbs
        have hto : (((n : ℤ) + h).toNat : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hpos.le
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [M2]; omega⟩
      rw [← Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) ^ 4) hinj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans htau4_M2
    have hsum_nn : 0 ≤ ∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2 * (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq_le : (∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2 * (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2)) ^ 2 ≤
        (3 * (X : ℝ) * (3 * L) ^ 15) ^ 2 := by
      calc (∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2 * (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2)) ^ 2
          ≤ (∑ n ∈ E, ((n.divisors.card : ℝ) ^ 2) ^ 2) *
            (∑ n ∈ E, ((((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2) ^ 2) := hsq
        _ ≤ (3 * (X : ℝ) * (3 * L) ^ 15) * (3 * (X : ℝ) * (3 * L) ^ 15) :=
            mul_le_mul h1_le h2_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (3 * (X : ℝ) * (3 * L) ^ 15) ^ 2 := (sq _).symm
    rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * (X : ℝ) * (3 * L) ^ 15)]
    exact Real.sqrt_le_sqrt hsq_le
  calc ∑ n ∈ E, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|
      ≤ ∑ n ∈ E, L ^ 2 * ((n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = L ^ 2 * ∑ n ∈ E, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ L ^ 2 * (Real.sqrt (E.card : ℝ) * Real.sqrt (3 * (X : ℝ) * (3 * L) ^ 15)) :=
        mul_le_mul_of_nonneg_left (hCS1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hCS2) (Real.sqrt_nonneg _))) (by positivity)
    _ = L ^ 2 * Real.sqrt (E.card : ℝ) * Real.sqrt (3 * (X : ℝ) * (3 * L) ^ 15) := by ring

private lemma tail_prefix_bound_aux (h : ℤ) (X : ℕ) (t u : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hX_exp200 : Real.exp 200 ≤ (X : ℝ))
    (hh_sq : 16 * ((h.natAbs : ℝ) + 1) ^ 2 + 100 ≤ (X : ℝ)) :
    let L := Real.log (X : ℝ)
    let N_lo := Nat.ceil ((X : ℝ) / L ^ 10)
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n < N_lo),
      |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      1024 * (X : ℝ) / L := by
  intro L N_lo
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hX_exp200
  have hX_ge1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (200 : ℝ)]
    exact_mod_cast this
  have hL_ge200 : 200 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 200) hX_exp200
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have h2X_log : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul two_ne_zero hX_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    dsimp only [L]; linarith
  have hpt_lam : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ m : ℕ, |lambdaExp X r m| ≤ (m.divisors.card : ℝ) * L := by
    intro r hr0 hr1 m
    unfold lambdaExp
    have hR1 : 1 ≤ (X : ℝ) ^ r := Real.one_le_rpow (by exact_mod_cast hX_ge1) hr0
    have h1 := abs_truncLambda_le hR1 m
    rw [Real.log_rpow hX_pos] at h1
    have h2 : r * L ≤ L := mul_le_of_le_one_left hL_pos.le hr1
    exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  set S1 : Finset ℕ := (Finset.Icc 1 X).filter (fun n : ℕ => n < N_lo)
  let M1 := N_lo + h.natAbs + 1
  have hNlo_le : (N_lo : ℝ) ≤ (X : ℝ) / L ^ 10 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL10_le_sqrtX : L ^ 10 ≤ Real.sqrt (X : ℝ) := by
    have hlogL : 10 * Real.log L ≤ L / 2 := by
      have h1 : Real.log (L / 40) ≤ L / 40 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
      have hlog40 : Real.log 40 ≤ 4 := by
        have : (40 : ℝ) ≤ Real.exp 4 := by
          have h2 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
          have he2 : (7 : ℝ) ≤ Real.exp 2 := by
            have h1' := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
            norm_num [Finset.sum_range_succ, Nat.factorial] at h1'
            linarith
          nlinarith
        have := Real.log_le_log (by norm_num) this
        rwa [Real.log_exp] at this
      linarith
    have h2 := Real.exp_le_exp.mpr hlogL
    rw [show (10 : ℝ) * Real.log L = ((10 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos] at h2
    have h3 : Real.exp (L / 2) = Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]; congr 1; dsimp only [L]; ring
    rwa [h3] at h2
  have hM1_le : (M1 : ℝ) ≤ 4 * (X : ℝ) / L ^ 10 := by
    have hh_le_sqrt : (h.natAbs : ℝ) ≤ Real.sqrt (X : ℝ) / 4 := by
      have h2 : (4 * (h.natAbs : ℝ)) ^ 2 ≤ (X : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) h.natAbs]
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity)] at h3; linarith
    have hh_le_XL10 : (h.natAbs : ℝ) ≤ (X : ℝ) / L ^ 10 := by
      rw [le_div_iff₀ (by positivity)]
      calc (h.natAbs : ℝ) * L ^ 10 ≤ (Real.sqrt (X : ℝ) / 4) * Real.sqrt (X : ℝ) :=
            mul_le_mul hh_le_sqrt hL10_le_sqrtX (by positivity) (by positivity)
        _ = (X : ℝ) / 4 := by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hX_pos.le]
        _ ≤ (X : ℝ) := by linarith
    have h1_le_XL10 : 1 ≤ (X : ℝ) / L ^ 10 := by
      rw [one_le_div (by positivity)]
      have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        have : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hX_ge1)
        nlinarith [Real.sq_sqrt hX_pos.le]
      exact hL10_le_sqrtX.trans hsq
    dsimp only [M1]; push_cast
    rw [mul_div_assoc]; linarith
  have hM1_pos : 1 ≤ M1 := by dsimp only [M1]; omega
  have htau2_M1 : ∑ m ∈ Finset.Icc 1 M1, ((m.divisors.card : ℝ) ^ 2) ≤ (4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3 := by
    have h1 := sum_divisors_card_sq_le M1 hM1_pos
    have hM1_le_2X : (M1 : ℝ) ≤ 2 * (X : ℝ) := hM1_le.trans (by
      have h10 : (10 : ℝ) ≤ L ^ 10 := by
        have : (2 : ℝ) ≤ L := by linarith
        calc (10 : ℝ) ≤ 2 ^ 10 := by norm_num
          _ ≤ L ^ 10 := pow_le_pow_left₀ (by norm_num) this 10
      rw [div_le_iff₀ (by positivity)]; nlinarith)
    have hlogM1 : 1 + Real.log (M1 : ℝ) ≤ 2 * L := by
      have := Real.log_le_log (by exact_mod_cast hM1_pos) hM1_le_2X; linarith
    calc ∑ m ∈ Finset.Icc 1 M1, ((m.divisors.card : ℝ) ^ 2)
        ≤ (M1 : ℝ) * (1 + Real.log (M1 : ℝ)) ^ 3 := h1
      _ ≤ (4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3 :=
          mul_le_mul hM1_le (pow_le_pow_left₀ (by positivity) hlogM1 3) (by positivity) (by positivity)
  have hCS_S1 : ∑ n ∈ S1, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ) ≤
      (4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S1
      (fun n => (n.divisors.card : ℝ)) (fun n => (((n : ℤ) + h).toNat.divisors.card : ℝ))
    have h1_le : ∑ n ∈ S1, (n.divisors.card : ℝ) ^ 2 ≤ (4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3 := by
      have hsub : S1 ⊆ Finset.Icc 1 M1 := fun n hn => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hlt := (Finset.mem_filter.mp hn).2
        exact Finset.mem_Icc.mpr ⟨hI.1, by dsimp only [M1]; omega⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans htau2_M1
    have h2_le : ∑ n ∈ S1, (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2 ≤ (4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3 := by
      let S1_pos : Finset ℕ := S1.filter (fun n : ℕ => 0 < (n : ℤ) + h)
      have hzero : ∑ n ∈ S1, (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2 =
          ∑ n ∈ S1_pos, (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not S1 (fun n : ℕ => 0 < (n : ℤ) + h)]
        have hrem : ∑ n ∈ S1.filter (fun n : ℕ => ¬ 0 < (n : ℤ) + h),
            (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have h0 : ((n : ℤ) + h).toNat = 0 := Int.toNat_eq_zero.mpr (not_lt.mp (Finset.mem_filter.mp hn).2)
          rw [h0]; simp
        rw [hrem, add_zero]
      rw [hzero]
      have hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) + h).toNat) (S1_pos : Set ℕ) := by
        intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at heq; omega
      have hsub : S1_pos.image (fun n : ℕ => ((n : ℤ) + h).toNat) ⊆ Finset.Icc 1 M1 := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        have hpos := (Finset.mem_filter.mp hn).2
        have hh_le : h ≤ (h.natAbs : ℤ) := Int.le_natAbs
        have hto : (((n : ℤ) + h).toNat : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hpos.le
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [M1]; omega⟩
      rw [← Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) ^ 2) hinj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans htau2_M1
    have hsum_nn : 0 ≤ ∑ n ∈ S1, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq_le : (∑ n ∈ S1, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ)) ^ 2 ≤
        ((4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3) ^ 2 := by
      calc (∑ n ∈ S1, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ)) ^ 2
          ≤ (∑ n ∈ S1, (n.divisors.card : ℝ) ^ 2) *
            (∑ n ∈ S1, (((n : ℤ) + h).toNat.divisors.card : ℝ) ^ 2) := hsq
        _ ≤ ((4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3) * ((4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3) :=
            mul_le_mul h1_le h2_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = ((4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3) ^ 2 := (sq _).symm
    rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3)]
    exact Real.sqrt_le_sqrt hsq_le
  calc ∑ n ∈ S1, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|
      ≤ ∑ n ∈ S1, L ^ 2 * ((n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul]
        calc |lambdaExp X t n| * |lambdaExp X u ((n : ℤ) + h).toNat|
            ≤ ((n.divisors.card : ℝ) * L) * ((((n : ℤ) + h).toNat.divisors.card : ℝ) * L) :=
              mul_le_mul (hpt_lam t ht0 ht1 n) (hpt_lam u hu0 hu1 _) (abs_nonneg _) (by positivity)
          _ = L ^ 2 * ((n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ)) := by ring
    _ = L ^ 2 * ∑ n ∈ S1, (n.divisors.card : ℝ) * (((n : ℤ) + h).toNat.divisors.card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ L ^ 2 * ((4 * (X : ℝ) / L ^ 10) * (2 * L) ^ 3) := mul_le_mul_of_nonneg_left hCS_S1 (by positivity)
    _ = 32 * (X : ℝ) / L ^ 5 := by field_simp [hL_pos.ne']; ring
    _ ≤ 1024 * (X : ℝ) / L := by
        have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith)
        rw [div_le_div_iff₀ (by positivity) hL_pos]
        have : L ^ 5 = L * L ^ 4 := by ring
        rw [this]
        have hXL : 0 ≤ (X : ℝ) * L := by positivity
        nlinarith

/-- **Non-Bulk Tail Bound (Prefix + Large Powerful Part + Shift Boundary):**
For any integer shift `h : ℤ`, there exist `X_tail ≥ 16` and `C_tail > 0` such that for all
`X : ℕ` with `X_tail ≤ (X : ℝ)` and all `t, u ∈ [0, 1]`, setting `L = log X` and
`N_lo = ⌈X / L^10⌉₊`, the sum of `|lambdaExp X t n * lambdaExp X u (n + h).toNat|`
over all `n ∈ Icc 1 X` failing the bulk condition
`N_lo ≤ n ∧ 0 < (n : ℤ) + h ∧ (powerfulPart n : ℝ) ≤ L^100 ∧ (powerfulPart ((n : ℤ) + h).toNat : ℝ) ≤ L^100`
is at most `C_tail * X / L`. -/
theorem tail_prefix_and_powerful_bound (h : ℤ) :
    ∃ X_tail : ℝ, 16 ≤ X_tail ∧ ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ (X : ℕ) (t u : ℝ), X_tail ≤ (X : ℝ) → 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
        let L := Real.log (X : ℝ)
        let N_lo := Nat.ceil ((X : ℝ) / L ^ 10)
        let bulk (n : ℕ) : Prop :=
          N_lo ≤ n ∧ 0 < (n : ℤ) + h ∧
          (powerfulPart n : ℝ) ≤ L ^ 100 ∧
          (powerfulPart ((n : ℤ) + h).toNat : ℝ) ≤ L ^ 100
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
          |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
          C_tail * (X : ℝ) / L := by
  let X_tail : ℝ := max (Real.exp 200) (16 * ((h.natAbs : ℝ) + 1) ^ 2 + 100)
  have hXt_ge16 : 16 ≤ X_tail := by
    refine le_trans ?_ (le_max_left _ _)
    have := Real.add_one_le_exp (200 : ℝ); linarith
  refine ⟨X_tail, hXt_ge16, 4096, by norm_num, fun X t u hX ht0 ht1 hu0 hu1 => ?_⟩
  intro L N_lo bulk
  have hX_exp200 : Real.exp 200 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hh_sq : 16 * ((h.natAbs : ℝ) + 1) ^ 2 + 100 ≤ (X : ℝ) := (le_max_right _ _).trans hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hX_exp200
  have hL_ge200 : 200 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 200) hX_exp200
    rwa [Real.log_exp] at this
  have hL_ge20 : 20 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hh_le_X4 : (h.natAbs : ℝ) ≤ (X : ℝ) / 4 := by
    have h2 : (h.natAbs : ℝ) ≤ ((h.natAbs : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) h.natAbs]
    linarith
  let I : Finset ℕ := Finset.Icc 1 X
  let S1 : Finset ℕ := I.filter (fun n : ℕ => n < N_lo)
  let S2 : Finset ℕ := I.filter (fun n : ℕ => ¬ 0 < (n : ℤ) + h)
  let S3 : Finset ℕ := I.filter (fun n : ℕ => L ^ 100 < (powerfulPart n : ℝ))
  let S4 : Finset ℕ := I.filter (fun n : ℕ => 0 < (n : ℤ) + h ∧ L ^ 100 < (powerfulPart ((n : ℤ) + h).toNat : ℝ))
  have hsub_union : I.filter (fun n : ℕ => ¬ bulk n) ⊆ S1 ∪ (S2 ∪ (S3 ∪ S4)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnb⟩
    dsimp only [bulk] at hnb
    push Not at hnb
    by_cases h1 : n < N_lo
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h1⟩)
    · by_cases h2 : ¬ 0 < (n : ℤ) + h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h2⟩))
      · push Not at h1 h2
        by_cases h3 : L ^ 100 < (powerfulPart n : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hnI, h3⟩)))
        · push Not at h3
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hnI, h2, hnb h1 h2 h3⟩)))
  have hS1_le : ∑ n ∈ S1, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤ 1024 * (X : ℝ) / L :=
    tail_prefix_bound_aux h X t u ht0 ht1 hu0 hu1 hX_exp200 hh_sq
  have hS2_zero : ∑ n ∈ S2, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hle0 : (n : ℤ) + h ≤ 0 := not_lt.mp (Finset.mem_filter.mp hn).2
    have h0 : ((n : ℤ) + h).toNat = 0 := Int.toNat_eq_zero.mpr hle0
    rw [h0]; simp only [lambdaExp, truncLambda_zero, mul_zero, abs_zero]
  have hT1 : (1 : ℝ) ≤ L ^ 100 := one_le_pow₀ (by linarith)
  have hpow_card : ∀ E : Finset ℕ, E ⊆ I → (E.card : ℝ) ≤ 6 * (X : ℝ) / L ^ ((100 : ℝ) / 3) →
      ∑ n ∈ E, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤ 1024 * (X : ℝ) / L := by
    intro E hEI hEcard
    have h1 := tail_holder_bound_aux h X t u ht0 ht1 hu0 hu1 hX_exp200 hh_le_X4 E hEI
    have hprod_le : (L ^ 2 * Real.sqrt (E.card : ℝ) * Real.sqrt (3 * (X : ℝ) * (3 * L) ^ 15)) ^ 2 ≤ (1024 * (X : ℝ) / L) ^ 2 := by
      have hsq : (L ^ 2 * Real.sqrt (E.card : ℝ) * Real.sqrt (3 * (X : ℝ) * (3 * L) ^ 15)) ^ 2 =
          L ^ 4 * (E.card : ℝ) * (3 * (X : ℝ) * (3 * L) ^ 15) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]; ring
      rw [hsq]
      calc L ^ 4 * (E.card : ℝ) * (3 * (X : ℝ) * (3 * L) ^ 15)
          ≤ L ^ 4 * (6 * (X : ℝ) / L ^ ((100 : ℝ) / 3)) * (3 * (X : ℝ) * (3 * L) ^ 15) := by
            have hnn : 0 ≤ L ^ 4 := by positivity
            have hnn2 : 0 ≤ 3 * (X : ℝ) * (3 * L) ^ 15 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEcard hnn) hnn2
        _ = (18 * 3 ^ 15 * (X : ℝ) ^ 2) * (L ^ (19 : ℝ) / L ^ ((100 : ℝ) / 3)) := by
            have h19 : L ^ (19 : ℝ) = L ^ (19 : ℕ) := Real.rpow_natCast L 19
            rw [h19, mul_pow]; ring
        _ = (18 * 3 ^ 15 * (X : ℝ) ^ 2) / L ^ ((43 : ℝ) / 3) := by
            rw [← Real.rpow_sub hL_pos, show (19 : ℝ) - 100 / 3 = -((43 : ℝ) / 3) by norm_num,
              Real.rpow_neg hL_pos.le, ← div_eq_mul_inv]
        _ ≤ (18 * 3 ^ 15 * (X : ℝ) ^ 2) / L ^ 14 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have h14 : L ^ (14 : ℕ) = L ^ ((14 : ℕ) : ℝ) := (Real.rpow_natCast L 14).symm
            rw [h14]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (18 * 3 ^ 15 / L ^ 12) * ((X : ℝ) ^ 2 / L ^ 2) := by field_simp [hL_pos.ne']
        _ ≤ 1024 ^ 2 * ((X : ℝ) ^ 2 / L ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hL12 : (20 : ℝ) ^ 12 ≤ L ^ 12 := pow_le_pow_left₀ (by norm_num) hL_ge20 12
            rw [div_le_iff₀ (by positivity)]
            have : (18 : ℝ) * 3 ^ 15 ≤ 1024 ^ 2 * 20 ^ 12 := by norm_num
            nlinarith
        _ = (1024 * (X : ℝ) / L) ^ 2 := by ring
    have hnn1 : 0 ≤ L ^ 2 * Real.sqrt (E.card : ℝ) * Real.sqrt (3 * (X : ℝ) * (3 * L) ^ 15) :=
      mul_nonneg (mul_nonneg (sq_nonneg L) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ 1024 * (X : ℝ) / L := div_nonneg (mul_nonneg (by norm_num) hX_pos.le) hL_pos.le
    have hle : L ^ 2 * Real.sqrt (E.card : ℝ) * Real.sqrt (3 * (X : ℝ) * (3 * L) ^ 15) ≤ 1024 * (X : ℝ) / L := by
      rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]
      exact Real.sqrt_le_sqrt hprod_le
    exact h1.trans hle
  let M2 : ℕ := 2 * X + h.natAbs
  have hM2_le : (M2 : ℝ) ≤ 3 * (X : ℝ) := by dsimp only [M2]; push_cast; linarith
  have hS3_le : ∑ n ∈ S3, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤ 1024 * (X : ℝ) / L := by
    refine hpow_card S3 (Finset.filter_subset _ _) ?_
    have h := card_powerfulPart_gt_le X hT1
    have hpow_eq : (L ^ 100) ^ ((1 : ℝ) / 3) = L ^ ((100 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [hpow_eq] at h
    calc (S3.card : ℝ) ≤ 2 * (X : ℝ) / L ^ ((100 : ℝ) / 3) := h
      _ ≤ 6 * (X : ℝ) / L ^ ((100 : ℝ) / 3) := div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le _)
  have hS4_le : ∑ n ∈ S4, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤ 1024 * (X : ℝ) / L := by
    refine hpow_card S4 (Finset.filter_subset _ _) ?_
    have hcard_inj : S4.card ≤ ((Finset.Icc 1 M2).filter (fun m : ℕ => L ^ 100 < (powerfulPart m : ℝ))).card := by
      refine Finset.card_le_card_of_injOn (fun n => ((n : ℤ) + h).toNat) ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hpos, hgt⟩
        have hI := Finset.mem_Icc.mp hnI
        have hh_le : h ≤ (h.natAbs : ℤ) := Int.le_natAbs
        have hto : (((n : ℤ) + h).toNat : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hpos.le
        have hlo : 1 ≤ ((n : ℤ) + h).toNat := by omega
        have hhi : ((n : ℤ) + h).toNat ≤ M2 := by
          have hleX : (n : ℤ) ≤ (X : ℤ) := by exact_mod_cast hI.2
          have : (((n : ℤ) + h).toNat : ℤ) ≤ (M2 : ℤ) := by
            dsimp only [M2]; push_cast; linarith [hto, hleX, le_abs_self h]
          exact_mod_cast this
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hgt⟩)
      · intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2.1
        have hb' := (Finset.mem_filter.mp hb).2.1
        dsimp only at heq; omega
    have h := card_powerfulPart_gt_le M2 hT1
    have hpow_eq : (L ^ 100) ^ ((1 : ℝ) / 3) = L ^ ((100 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [hpow_eq] at h
    calc (S4.card : ℝ)
        ≤ (((Finset.Icc 1 M2).filter (fun m : ℕ => L ^ 100 < (powerfulPart m : ℝ))).card : ℝ) := by exact_mod_cast hcard_inj
      _ ≤ 2 * (M2 : ℝ) / L ^ ((100 : ℝ) / 3) := h
      _ ≤ 6 * (X : ℝ) / L ^ ((100 : ℝ) / 3) := div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le _)
  have hsum_union : ∀ A B : Finset ℕ,
      ∑ n ∈ A ∪ B, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      (∑ n ∈ A, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
      (∑ n ∈ B, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) := by
    intro A B
    have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun n => |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|)
    have hnn : 0 ≤ ∑ n ∈ A ∩ B, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  calc ∑ n ∈ I.filter (fun n : ℕ => ¬ bulk n), |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|
      ≤ ∑ n ∈ S1 ∪ (S2 ∪ (S3 ∪ S4)), |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => abs_nonneg _)
    _ ≤ (∑ n ∈ S1, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
        ((∑ n ∈ S2, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
         ((∑ n ∈ S3, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
          (∑ n ∈ S4, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|))) := by
        linarith [hsum_union S1 (S2 ∪ (S3 ∪ S4)), hsum_union S2 (S3 ∪ S4), hsum_union S3 S4]
    _ ≤ 1024 * (X : ℝ) / L + (0 + (1024 * (X : ℝ) / L + 1024 * (X : ℝ) / L)) := by
        linarith [hS1_le, hS2_zero, hS3_le, hS4_le]
    _ = 3072 * ((X : ℝ) / L) := by ring
    _ ≤ 4096 * ((X : ℝ) / L) := by
        have : 0 ≤ (X : ℝ) / L := div_nonneg hX_pos.le hL_pos.le
        linarith
    _ = 4096 * (X : ℝ) / L := by ring

end TruncatedMangoldtHolder
