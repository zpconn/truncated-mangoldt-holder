import Mathlib
import Mathlib.Analysis.Fourier.LpSpace
import TruncatedMangoldtHolder.Defs
import TruncatedMangoldtHolder.ArithTools

/-!
# Hinge Kernels, Local Bin Suprema, Exact Fourier Transforms, and Plancherel

This file establishes the analytic properties of the compactly supported Möbius hinge kernel
`hingeKernel m u = ∑_{c ∣ m} μ(c) (u - log c)_+`, its piecewise-constant weak derivative
`hingeDeriv m u = ∑_{c ∣ m} μ(c) 1_{log c < u}`, and their translated differences
`hingeDiff m H u = hingeKernel m (u + H) - hingeKernel m u`.

Main results:
* Compact support of `hingeKernel m`, `hingeDeriv m`, `hingeDiff m H`, and `hingeDiffDeriv m H`
  for squarefree `m` with at least two prime factors.
* Exact Fundamental Theorem of Calculus (`hingeKernel_sub_eq_integral`, `hingeDiff_sub_eq_integral`).
* Unit-interval local supremum bound `sum_binSup_unit_le` and width-`2R` bound
  `sum_binSup_width_le`, bounding sums of local suprema over arbitrary integer bin sets by
  `‖F‖₁ + ‖F'‖₁`.
* Elementary support Cauchy–Schwarz `integral_abs_le_sqrt_mul_l2`.
* Exact Fourier transform identities (`fourier_hingeDeriv`, `fourier_hingeKernel`,
  `fourier_hingeDiff`, `fourier_hingeDiffDeriv`).
* General `L¹ ∩ L²` Plancherel theorem (`plancherel_l1_l2`) deduced cleanly from Mathlib's
  `MeasureTheory.Lp.norm_fourier_eq` and `MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot`.
-/

open scoped BigOperators Real FourierTransform
open MeasureTheory

namespace TruncatedMangoldtHolder

/-! ### Section 1: Definitions -/

/-- The Möbius hinge kernel `F_m(u) = ∑_{c ∣ m} μ(c) (u - log c)_+`. -/
noncomputable def hingeKernel (m : ℕ) (u : ℝ) : ℝ :=
  ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) * max (u - Real.log (c : ℝ)) 0

/-- The piecewise-constant weak derivative `F_m'(u) = ∑_{c ∣ m} μ(c) 1_{log c < u}`. -/
noncomputable def hingeDeriv (m : ℕ) (u : ℝ) : ℝ :=
  ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) * (if Real.log (c : ℝ) < u then 1 else 0)

/-- The translated hinge difference `F_{m, H}(u) = F_m(u + H) - F_m(u)`. -/
noncomputable def hingeDiff (m : ℕ) (H u : ℝ) : ℝ :=
  hingeKernel m (u + H) - hingeKernel m u

/-- Weak derivative of the translated hinge difference `F'_{m, H}(u) = F_m'(u + H) - F_m'(u)`. -/
noncomputable def hingeDiffDeriv (m : ℕ) (H u : ℝ) : ℝ :=
  hingeDeriv m (u + H) - hingeDeriv m u

/-- Local supremum of `|F|` on the closed interval `[a, b]`. -/
noncomputable def binSup (F : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun u => |F u|) '' Set.Icc a b)

/-! ### Section 2: Möbius cancellation & compact support -/

/-- For any `m > 1`, `∑_{c ∣ m} μ(c) = 0` in `ℝ`. -/
lemma sum_moebius_real_eq_zero {m : ℕ} (hm : 1 < m) :
    ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) = 0 := by
  have h1 : (∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℤ)) = 0 := by
    have hmul := ArithmeticFunction.moebius_mul_coe_zeta
    have happ := congr_arg (fun f : ArithmeticFunction ℤ => f m) hmul
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne (by omega : m ≠ 1)] at happ
    rw [Nat.sum_divisorsAntidiagonal (f := fun c d => ArithmeticFunction.moebius c * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) d)] at happ
    convert happ using 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hpos : 0 < m / c := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hc))
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hc) (by omega))
    simp [ArithmeticFunction.zeta_apply, hpos.ne']
  exact_mod_cast h1

/-- Euler product factorization of a multiplicative sum over divisors of a squarefree `m`:
`∑_{c ∣ m} μ(c) f(c) = ∏_{p ∈ m.primeFactors} (1 - f(p))` for any multiplicative `f : ℕ → ℂ`
on nonzero coprime pairs with `f 1 = 1`. -/
lemma sum_moebius_mul_eq_prod_sub {m : ℕ} (hm : Squarefree m) {f : ℕ → ℂ}
    (hf1 : f 1 = 1) (hfmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → f (a * b) = f a * f b) :
    ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) * f c =
      ∏ p ∈ m.primeFactors, (1 - f p) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  induction hcard : m.primeFactors.card generalizing m with
  | zero =>
    have hm1 : m = 1 := by
      by_contra hne
      have hne_empty : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      have := hne_empty.card_pos
      omega
    subst hm1
    simp [hf1]
  | succ k ih =>
    have hne_empty : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne_empty
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨m', rfl⟩ := hp_dvd
    have hm'0 : m' ≠ 0 := right_ne_zero_of_mul hm0
    have hcop : Nat.Coprime p m' := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hsq : p * p ∣ p * m' := mul_dvd_mul_left p hdvd
      exact hp.not_isUnit (hm p hsq)
    have hm'_sq : Squarefree m' := hm.squarefree_of_dvd (dvd_mul_left m' p)
    have hpf : (p * m').primeFactors = insert p m'.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hm'0, hp.primeFactors]
      ext q; simp
    have hp_not_mem : p ∉ m'.primeFactors := by
      intro hmem
      exact hp.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mem_primeFactors hmem)
    have hcard' : m'.primeFactors.card = k := by
      rw [hpf, Finset.card_insert_of_notMem hp_not_mem] at hcard
      omega
    rw [hpf, Finset.prod_insert hp_not_mem]
    rw [← ih hm'_sq hm'0 hcard']
    rw [sum_divisors_mul_of_coprime hcop]
    rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
    have h1 : ∀ d ∈ m'.divisors,
        (ArithmeticFunction.moebius (1 * d) : ℂ) * f (1 * d) +
        (ArithmeticFunction.moebius (p * d) : ℂ) * f (p * d) =
        (1 - f p) * ((ArithmeticFunction.moebius d : ℂ) * f d) := by
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hcop_pd : Nat.Coprime p d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      have hμp : ArithmeticFunction.moebius p = -1 := ArithmeticFunction.moebius_apply_prime hp
      have hμpd : ArithmeticFunction.moebius (p * d) = ArithmeticFunction.moebius p * ArithmeticFunction.moebius d :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pd
      rw [one_mul, hμpd, hμp, hfmul p d hp.ne_zero hd0 hcop_pd]
      push_cast; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h1, ← Finset.mul_sum]

/-- For any squarefree `m` with at least two prime factors, `∑_{c ∣ m} μ(c) log c = 0`. -/
lemma sum_moebius_mul_log_eq_zero {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card) :
    ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) * Real.log (c : ℝ) = 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  obtain ⟨m', rfl⟩ := Nat.dvd_of_mem_primeFactors hp_mem
  have hm'0 : m' ≠ 0 := right_ne_zero_of_mul hm0
  have hcop : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr fun hdvd =>
    hp.not_isUnit (hm p (mul_dvd_mul_left p hdvd))
  have hpf : (p * m').primeFactors = insert p m'.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hm'0, hp.primeFactors]; ext q; simp
  have hp_not_mem : p ∉ m'.primeFactors := fun h =>
    hp.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mem_primeFactors h)
  have hm'1 : 1 < m' := by
    have hc : 1 ≤ m'.primeFactors.card := by
      rw [hpf, Finset.card_insert_of_notMem hp_not_mem] at hcard; omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hc
    exact (Nat.prime_of_mem_primeFactors hq).one_lt.trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) (Nat.dvd_of_mem_primeFactors hq))
  rw [sum_divisors_mul_of_coprime hcop, Finset.sum_comm]
  have hpair : ∀ d ∈ m'.divisors,
      ∑ a ∈ p.divisors, (ArithmeticFunction.moebius (a * d) : ℝ) * Real.log ((a * d : ℕ) : ℝ) =
        -(ArithmeticFunction.moebius d : ℝ) * Real.log (p : ℝ) := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)).ne'
    have hcop_pd : Nat.Coprime p d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
    rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, one_mul]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pd,
      ArithmeticFunction.moebius_apply_prime hp]
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hd0)]
    push_cast; ring
  calc ∑ d ∈ m'.divisors, ∑ a ∈ p.divisors,
          (ArithmeticFunction.moebius (a * d) : ℝ) * Real.log ((a * d : ℕ) : ℝ)
      = ∑ d ∈ m'.divisors, (-(ArithmeticFunction.moebius d : ℝ) * Real.log (p : ℝ)) :=
        Finset.sum_congr rfl hpair
    _ = -Real.log (p : ℝ) * ∑ d ∈ m'.divisors, (ArithmeticFunction.moebius d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ = 0 := by rw [sum_moebius_real_eq_zero hm'1, mul_zero]

lemma hingeKernel_eq_zero_of_nonpos (m : ℕ) {u : ℝ} (hu : u ≤ 0) :
    hingeKernel m u = 0 := by
  unfold hingeKernel
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Nat.pos_of_mem_divisors hc)
  have hlog : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  rw [max_eq_right (by linarith), mul_zero]

lemma hingeDeriv_eq_zero_of_nonpos (m : ℕ) {u : ℝ} (hu : u ≤ 0) :
    hingeDeriv m u = 0 := by
  unfold hingeDeriv
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Nat.pos_of_mem_divisors hc)
  have hlog : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  rw [ite_eq_right (by linarith), mul_zero]

lemma hingeKernel_eq_zero_of_log_le {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card)
    {u : ℝ} (hu : Real.log (m : ℝ) ≤ u) : hingeKernel m u = 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hm1 : 1 < m := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactors hp))
  unfold hingeKernel
  have hterm : ∀ c ∈ m.divisors,
      (ArithmeticFunction.moebius c : ℝ) * max (u - Real.log (c : ℝ)) 0 =
        u * (ArithmeticFunction.moebius c : ℝ) - (ArithmeticFunction.moebius c : ℝ) * Real.log (c : ℝ) := by
    intro c hc
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Nat.pos_of_mem_divisors hc)
    have hcm : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hc)
    have hlog : Real.log (c : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hc_pos hcm
    rw [max_eq_left (by linarith)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_moebius_real_eq_zero hm1, sum_moebius_mul_log_eq_zero hm hcard]
  ring

lemma hingeDeriv_eq_zero_of_log_lt {m : ℕ} (hm : 1 < m) {u : ℝ} (hu : Real.log (m : ℝ) < u) :
    hingeDeriv m u = 0 := by
  unfold hingeDeriv
  have hterm : ∀ c ∈ m.divisors,
      (ArithmeticFunction.moebius c : ℝ) * (if Real.log (c : ℝ) < u then 1 else 0) =
        (ArithmeticFunction.moebius c : ℝ) := by
    intro c hc
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Nat.pos_of_mem_divisors hc)
    have hcm : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hc)
    have hlog : Real.log (c : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hc_pos hcm
    rw [ite_eq_left (by linarith), mul_one]
  rw [Finset.sum_congr rfl hterm]
  exact sum_moebius_real_eq_zero hm

lemma hingeDiff_eq_zero_of_le_neg {m : ℕ} {H u : ℝ} (hH : 0 ≤ H) (hu : u ≤ -H) :
    hingeDiff m H u = 0 := by
  unfold hingeDiff
  rw [hingeKernel_eq_zero_of_nonpos m (by linarith), hingeKernel_eq_zero_of_nonpos m (by linarith), sub_self]

lemma hingeDiffDeriv_eq_zero_of_le_neg {m : ℕ} {H u : ℝ} (hH : 0 ≤ H) (hu : u ≤ -H) :
    hingeDiffDeriv m H u = 0 := by
  unfold hingeDiffDeriv
  rw [hingeDeriv_eq_zero_of_nonpos m (by linarith), hingeDeriv_eq_zero_of_nonpos m (by linarith), sub_self]

lemma hingeDiff_eq_zero_of_log_le {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card)
    {H u : ℝ} (hH : 0 ≤ H) (hu : Real.log (m : ℝ) ≤ u) :
    hingeDiff m H u = 0 := by
  unfold hingeDiff
  rw [hingeKernel_eq_zero_of_log_le hm hcard (by linarith),
      hingeKernel_eq_zero_of_log_le hm hcard hu, sub_self]

lemma hingeDiffDeriv_eq_zero_of_log_lt {m : ℕ} (hm : 1 < m) {H u : ℝ} (hH : 0 ≤ H)
    (hu : Real.log (m : ℝ) < u) : hingeDiffDeriv m H u = 0 := by
  unfold hingeDiffDeriv
  rw [hingeDeriv_eq_zero_of_log_lt hm (by linarith),
      hingeDeriv_eq_zero_of_log_lt hm hu, sub_self]

/-! ### Section 3: Continuity, integrability, and exact FTC -/

lemma hingeKernel_continuous (m : ℕ) : Continuous (hingeKernel m) := by
  unfold hingeKernel
  exact continuous_finsetSum _ fun c _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

lemma hingeDiff_continuous (m : ℕ) (H : ℝ) : Continuous (hingeDiff m H) :=
  ((hingeKernel_continuous m).comp (continuous_id.add continuous_const)).sub (hingeKernel_continuous m)

lemma hingeDeriv_measurable (m : ℕ) : Measurable (hingeDeriv m) := by
  unfold hingeDeriv
  refine Finset.measurable_sum _ fun c _ => ?_
  refine measurable_const.mul ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

lemma hingeDiffDeriv_measurable (m : ℕ) (H : ℝ) : Measurable (hingeDiffDeriv m H) :=
  ((hingeDeriv_measurable m).comp (measurable_id.add measurable_const)).sub (hingeDeriv_measurable m)

/-- Exact FTC for a single hinge `u ↦ max (u - c) 0`. -/
lemma max_sub_eq_integral_step (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    max (b - c) 0 - max (a - c) 0 = ∫ t in a..b, (if c < t then (1 : ℝ) else 0) := by
  have hint_const : ∀ x y : ℝ, ∫ _t in x..y, (1 : ℝ) = y - x := by
    intro x y; simp
  have hint_zero : ∀ x y : ℝ, ∫ _t in x..y, (0 : ℝ) = 0 := by
    intro x y; simp
  by_cases hca : c ≤ a
  · have hcongr : ∫ t in a..b, (if c < t then (1 : ℝ) else 0) = ∫ _t in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [ite_eq_left (lt_of_le_of_lt hca ht.1)]
    rw [hcongr, hint_const, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · push Not at hca
    by_cases hbc : b ≤ c
    · have hcongr : ∫ t in a..b, (if c < t then (1 : ℝ) else 0) = ∫ _t in a..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hab] at ht
        rw [ite_eq_right (by linarith [ht.2])]
      rw [hcongr, hint_zero, max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
    · push Not at hbc
      -- Split at `c ∈ (a, b)`!
      have hint1 : IntervalIntegrable (fun t : ℝ => if c < t then (1 : ℝ) else 0) volume a c := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with t ht
        rw [Set.uIoc_of_le hca.le] at ht
        rw [ite_eq_right (by linarith [ht.2])]
      have hint2 : IntervalIntegrable (fun t : ℝ => if c < t then (1 : ℝ) else 0) volume c b := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with t ht
        rw [Set.uIoc_of_le hbc.le] at ht
        rw [ite_eq_left ht.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 : ∫ t in a..c, (if c < t then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_congr_ae (f := fun t => if c < t then (1 : ℝ) else 0) (g := fun _ => 0)]
        · exact hint_zero a c
        · filter_upwards with t ht
          rw [Set.uIoc_of_le hca.le] at ht
          rw [ite_eq_right (by linarith [ht.2])]
      have h2 : ∫ t in c..b, (if c < t then (1 : ℝ) else 0) = b - c := by
        rw [intervalIntegral.integral_congr_ae (f := fun t => if c < t then (1 : ℝ) else 0) (g := fun _ => 1)]
        · exact hint_const c b
        · filter_upwards with t ht
          rw [Set.uIoc_of_le hbc.le] at ht
          rw [ite_eq_left ht.1]
      rw [h1, h2, zero_add, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]

lemma step_intervalIntegrable (c a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => if c < t then (1 : ℝ) else 0) volume a b := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => if c < t then (1 : ℝ) else 0) (volume.restrict (Set.uIoc a b)) :=
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const).aestronglyMeasurable
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas ?_
  filter_upwards with t
  split_ifs <;> simp

lemma hingeDeriv_intervalIntegrable (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (hingeDeriv m) volume a b := by
  have heq : hingeDeriv m = ∑ c ∈ m.divisors, fun t : ℝ =>
      (ArithmeticFunction.moebius c : ℝ) * (if Real.log (c : ℝ) < t then (1 : ℝ) else 0) := by
    ext t; simp [hingeDeriv]
  rw [heq]
  exact IntervalIntegrable.sum m.divisors fun c _ => (step_intervalIntegrable _ a b).const_mul _

lemma hingeKernel_sub_eq_integral (m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    hingeKernel m b - hingeKernel m a = ∫ t in a..b, hingeDeriv m t := by
  unfold hingeKernel hingeDeriv
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, intervalIntegral.integral_const_mul, max_sub_eq_integral_step _ hab]
  · intro c _
    exact (step_intervalIntegrable _ a b).const_mul _

lemma hingeDiff_sub_eq_integral (m : ℕ) (H : ℝ) {a b : ℝ} (hab : a ≤ b) :
    hingeDiff m H b - hingeDiff m H a = ∫ t in a..b, hingeDiffDeriv m H t := by
  have h1 : hingeKernel m (b + H) - hingeKernel m (a + H) = ∫ t in (a + H)..(b + H), hingeDeriv m t :=
    hingeKernel_sub_eq_integral m (by linarith)
  have h2 : hingeKernel m b - hingeKernel m a = ∫ t in a..b, hingeDeriv m t :=
    hingeKernel_sub_eq_integral m hab
  have hshift : ∫ t in a..b, hingeDeriv m (t + H) = ∫ t in (a + H)..(b + H), hingeDeriv m t :=
    intervalIntegral.integral_comp_add_right (hingeDeriv m) H
  have hint1 : IntervalIntegrable (fun t => hingeDeriv m (t + H)) volume a b := by
    simpa [add_sub_cancel_right] using (hingeDeriv_intervalIntegrable m (a + H) (b + H)).comp_add_right H
  have hint2 : IntervalIntegrable (hingeDeriv m) volume a b := hingeDeriv_intervalIntegrable m a b
  unfold hingeDiff hingeDiffDeriv
  rw [intervalIntegral.integral_sub hint1 hint2, hshift, ← h1, ← h2]
  ring

/-- Any measurable function bounded by `M` and supported on `[a, b]` is in `L¹` and `L²`. -/
lemma integrable_of_bounded_support {f : ℝ → ℝ} {a b M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hsupp : ∀ u, u ∉ Set.Icc a b → f u = 0)
    (hbdd : ∀ u, |f u| ≤ M) : Integrable f volume := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hbdd 0)
  have hind : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ => M)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine hind.mono' hf_meas ?_
  filter_upwards with u
  rw [Real.norm_eq_abs]
  by_cases hu : u ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hu]; exact hbdd u
  · rw [Set.indicator_of_notMem hu, hsupp u hu, abs_zero]

lemma memLp_two_of_bounded_support {f : ℝ → ℝ} {a b M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hsupp : ∀ u, u ∉ Set.Icc a b → f u = 0)
    (hbdd : ∀ u, |f u| ≤ M) : MemLp (fun u => (f u : ℂ)) 2 volume := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hbdd 0)
  have h2_int : Integrable (fun u => ‖(f u : ℂ)‖ ^ 2) volume := by
    have heq : (fun u => ‖(f u : ℂ)‖ ^ 2) = fun u => f u ^ 2 := by
      ext u; simp [Complex.norm_real]
    rw [heq]
    refine integrable_of_bounded_support (a := a) (b := b) (M := M ^ 2) ?_ ?_ ?_
    · exact hf_meas.pow 2
    · intro u hu; rw [hsupp u hu]; ring
    · intro u; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd u) 2
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr h2_int
  exact Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas

lemma hingeKernel_bdd {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card) :
    ∃ M : ℝ, ∀ u, |hingeKernel m u| ≤ M := by
  have h1 : IsCompact (Set.Icc (0 : ℝ) (Real.log (m : ℝ))) := isCompact_Icc
  obtain ⟨M, hM⟩ := h1.exists_bound_of_continuousOn (hingeKernel_continuous m).continuousOn
  refine ⟨max M 0, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc (0 : ℝ) (Real.log (m : ℝ))
  · exact (Real.norm_eq_abs _ ▸ hM u hu).trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or] at hu
    rcases hu with hlt | hgt
    · rw [hingeKernel_eq_zero_of_nonpos m (le_of_lt (not_le.mp hlt)), abs_zero]; exact le_max_right _ _
    · rw [hingeKernel_eq_zero_of_log_le hm hcard (le_of_lt (not_le.mp hgt)), abs_zero]; exact le_max_right _ _

lemma hingeDeriv_bdd (m : ℕ) (u : ℝ) : |hingeDeriv m u| ≤ (m.divisors.card : ℝ) := by
  unfold hingeDeriv
  calc |∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) * (if Real.log (c : ℝ) < u then 1 else 0)|
      ≤ ∑ c ∈ m.divisors, |(ArithmeticFunction.moebius c : ℝ) * (if Real.log (c : ℝ) < u then 1 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ m.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul]
        have hμ : |(ArithmeticFunction.moebius c : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree c
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
            push_cast; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            simp
        have hif : |(if Real.log (c : ℝ) < u then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        calc |(ArithmeticFunction.moebius c : ℝ)| * |(if Real.log (c : ℝ) < u then (1 : ℝ) else 0)|
            ≤ 1 * 1 := mul_le_mul hμ hif (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (m.divisors.card : ℝ) := by simp

lemma hingeKernel_integrable {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card) :
    Integrable (hingeKernel m) volume := by
  obtain ⟨M, hM⟩ := hingeKernel_bdd hm hcard
  refine integrable_of_bounded_support (a := 0) (b := Real.log (m : ℝ)) (M := M)
    (hingeKernel_continuous m).aestronglyMeasurable ?_ hM
  intro u hu
  rw [Set.mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · exact hingeKernel_eq_zero_of_nonpos m (le_of_lt (not_le.mp h))
  · exact hingeKernel_eq_zero_of_log_le hm hcard (le_of_lt (not_le.mp h))

lemma hingeKernel_memLp_two {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card) :
    MemLp (fun u => (hingeKernel m u : ℂ)) 2 volume := by
  obtain ⟨M, hM⟩ := hingeKernel_bdd hm hcard
  refine memLp_two_of_bounded_support (a := 0) (b := Real.log (m : ℝ)) (M := M)
    (hingeKernel_continuous m).aestronglyMeasurable ?_ hM
  intro u hu
  rw [Set.mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · exact hingeKernel_eq_zero_of_nonpos m (le_of_lt (not_le.mp h))
  · exact hingeKernel_eq_zero_of_log_le hm hcard (le_of_lt (not_le.mp h))

lemma hingeDeriv_integrable {m : ℕ} (hm : 1 < m) : Integrable (hingeDeriv m) volume := by
  refine integrable_of_bounded_support (a := 0) (b := Real.log (m : ℝ)) (M := (m.divisors.card : ℝ))
    (hingeDeriv_measurable m).aestronglyMeasurable ?_ (hingeDeriv_bdd m)
  intro u hu
  rw [Set.mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · exact hingeDeriv_eq_zero_of_nonpos m (le_of_lt (not_le.mp h))
  · exact hingeDeriv_eq_zero_of_log_lt hm (not_le.mp h)

lemma hingeDeriv_memLp_two {m : ℕ} (hm : 1 < m) :
    MemLp (fun u => (hingeDeriv m u : ℂ)) 2 volume := by
  refine memLp_two_of_bounded_support (a := 0) (b := Real.log (m : ℝ)) (M := (m.divisors.card : ℝ))
    (hingeDeriv_measurable m).aestronglyMeasurable ?_ (hingeDeriv_bdd m)
  intro u hu
  rw [Set.mem_Icc, not_and_or] at hu
  rcases hu with h | h
  · exact hingeDeriv_eq_zero_of_nonpos m (le_of_lt (not_le.mp h))
  · exact hingeDeriv_eq_zero_of_log_lt hm (not_le.mp h)

lemma hingeDiff_integrable {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card) (H : ℝ) :
    Integrable (hingeDiff m H) volume :=
  ((hingeKernel_integrable hm hcard).comp_add_right H).sub (hingeKernel_integrable hm hcard)

lemma hingeDiff_memLp_two {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card) (H : ℝ) :
    MemLp (fun u => (hingeDiff m H u : ℂ)) 2 volume := by
  have h1 := hingeKernel_memLp_two hm hcard
  have h2 : MemLp (fun u => (hingeKernel m (u + H) : ℂ)) 2 volume :=
    h1.comp_measurePreserving (measurePreserving_add_right volume H)
  have heq : (fun u => (hingeDiff m H u : ℂ)) =
      (fun u => (hingeKernel m (u + H) : ℂ)) - (fun u => (hingeKernel m u : ℂ)) := by
    ext u; simp [hingeDiff]
  rw [heq]
  exact h2.sub h1

lemma hingeDiffDeriv_integrable {m : ℕ} (hm : 1 < m) (H : ℝ) :
    Integrable (hingeDiffDeriv m H) volume :=
  ((hingeDeriv_integrable hm).comp_add_right H).sub (hingeDeriv_integrable hm)

lemma hingeDiffDeriv_memLp_two {m : ℕ} (hm : 1 < m) (H : ℝ) :
    MemLp (fun u => (hingeDiffDeriv m H u : ℂ)) 2 volume := by
  have h1 := hingeDeriv_memLp_two hm
  have h2 : MemLp (fun u => (hingeDeriv m (u + H) : ℂ)) 2 volume :=
    h1.comp_measurePreserving (measurePreserving_add_right volume H)
  have heq : (fun u => (hingeDiffDeriv m H u : ℂ)) =
      (fun u => (hingeDeriv m (u + H) : ℂ)) - (fun u => (hingeDeriv m u : ℂ)) := by
    ext u; simp [hingeDiffDeriv]
  rw [heq]
  exact h2.sub h1

/-! ### Section 4: Local bin supremum bounds & support Cauchy–Schwarz -/

lemma abs_le_binSup {F : ℝ → ℝ} (hF : Continuous F) {a b u : ℝ} (hu : u ∈ Set.Icc a b) :
    |F u| ≤ binSup F a b := by
  unfold binSup
  refine le_csSup ?_ ⟨u, hu, rfl⟩
  exact (isCompact_Icc.image_of_continuousOn hF.abs.continuousOn).bddAbove

lemma binSup_nonneg {F : ℝ → ℝ} (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ binSup F a b :=
  (abs_nonneg (F a)).trans (abs_le_binSup hF ⟨le_rfl, hab⟩)

lemma binSup_le_integral {F F' : ℝ → ℝ} (hF : Continuous F)
    (hFTC : ∀ x y : ℝ, x ≤ y → F y - F x = ∫ t in x..y, F' t)
    {a b : ℝ} (hab : a < b) (hF'_int : IntervalIntegrable F' volume a b) :
    binSup F a b ≤ (1 / (b - a)) * (∫ v in a..b, |F v|) + ∫ t in a..b, |F' t| := by
  unfold binSup
  refine csSup_le ⟨|F a|, a, ⟨le_rfl, hab.le⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  -- For every `v ∈ [a, b]`, `|F u| ≤ |F v| + ∫ t in a..b, |F' t|`.
  have hpt : ∀ v ∈ Set.Icc a b, |F u| ≤ |F v| + ∫ t in a..b, |F' t| := by
    intro v hv
    have hdiff : |F u - F v| ≤ ∫ t in a..b, |F' t| := by
      rcases le_total v u with hvu | huv
      · rw [hFTC v u hvu]
        have h1 : |∫ t in v..u, F' t| ≤ ∫ t in v..u, |F' t| :=
          intervalIntegral.abs_integral_le_integral_abs hvu
        have h2 : ∫ t in v..u, |F' t| ≤ ∫ t in a..b, |F' t| := by
          have habs : IntervalIntegrable (fun t => |F' t|) volume a b := hF'_int.abs
          have hsub1 := intervalIntegral.integral_add_adjacent_intervals
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.Icc_subset_uIcc hv)))
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hv) (Set.right_mem_uIcc)))
          have hsub2 := intervalIntegral.integral_add_adjacent_intervals
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hv) (Set.Icc_subset_uIcc hu)))
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hu) (Set.right_mem_uIcc)))
          have hnn1 : 0 ≤ ∫ t in a..v, |F' t| := intervalIntegral.integral_nonneg hv.1 (fun _ _ => abs_nonneg _)
          have hnn2 : 0 ≤ ∫ t in u..b, |F' t| := intervalIntegral.integral_nonneg hu.2 (fun _ _ => abs_nonneg _)
          linarith
        exact h1.trans h2
      · rw [abs_sub_comm, hFTC u v huv]
        have h1 : |∫ t in u..v, F' t| ≤ ∫ t in u..v, |F' t| :=
          intervalIntegral.abs_integral_le_integral_abs huv
        have h2 : ∫ t in u..v, |F' t| ≤ ∫ t in a..b, |F' t| := by
          have habs : IntervalIntegrable (fun t => |F' t|) volume a b := hF'_int.abs
          have hsub1 := intervalIntegral.integral_add_adjacent_intervals
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.Icc_subset_uIcc hu)))
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hu) (Set.right_mem_uIcc)))
          have hsub2 := intervalIntegral.integral_add_adjacent_intervals
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hu) (Set.Icc_subset_uIcc hv)))
            (habs.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hv) (Set.right_mem_uIcc)))
          have hnn1 : 0 ≤ ∫ t in a..u, |F' t| := intervalIntegral.integral_nonneg hu.1 (fun _ _ => abs_nonneg _)
          have hnn2 : 0 ≤ ∫ t in v..b, |F' t| := intervalIntegral.integral_nonneg hv.2 (fun _ _ => abs_nonneg _)
          linarith
        exact h1.trans h2
    have htri : |F u| ≤ |F v| + |F u - F v| := by
      have := abs_add_le (F v) (F u - F v)
      simpa [add_sub_cancel] using this
    linarith
  have hint_le : ∫ _v in a..b, |F u| ≤ ∫ v in a..b, (|F v| + ∫ t in a..b, |F' t|) := by
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hF.abs.intervalIntegrable a b).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hF.abs.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint_le
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv := div_le_div_of_nonneg_right hint_le hba.le
  have h1 : (b - a) * |F u| / (b - a) = |F u| := mul_div_cancel_left₀ _ hba.ne'
  have h2 : ((∫ v in a..b, |F v|) + (b - a) * ∫ t in a..b, |F' t|) / (b - a) =
      (1 / (b - a)) * (∫ v in a..b, |F v|) + ∫ t in a..b, |F' t| := by
    field_simp [hba.ne']
  linarith

/-- Sum of unit-bin suprema over any finite set of integer bins `S ⊆ ℤ` is bounded by
`‖F‖₁ + ‖F'‖₁`. -/
lemma sum_binSup_unit_le {F F' : ℝ → ℝ} (hF : Continuous F)
    (hFTC : ∀ x y : ℝ, x ≤ y → F y - F x = ∫ t in x..y, F' t)
    (hF_int : Integrable F volume) (hF'_int : Integrable F' volume) (S : Finset ℤ) :
    ∑ l ∈ S, binSup F (l : ℝ) ((l : ℝ) + 1) ≤ (∫ u, |F u|) + (∫ t, |F' t|) := by
  have hsum_disj : ∀ (g : ℝ → ℝ), Integrable g volume → (∀ x, 0 ≤ g x) →
      ∑ l ∈ S, ∫ x in (l : ℝ)..((l : ℝ) + 1), g x ≤ ∫ x, g x := by
    intro g hg hgnn
    have hrew : ∀ l ∈ S, ∫ x in (l : ℝ)..((l : ℝ) + 1), g x = ∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x :=
      fun l _ => intervalIntegral.integral_of_le (by linarith)
    rw [Finset.sum_congr rfl hrew]
    rw [← integral_biUnion_finset S (fun l _ => measurableSet_Ioc)
      (fun l₁ _ l₂ _ hne => by
        change Disjoint (Set.Ioc (l₁ : ℝ) ((l₁ : ℝ) + 1)) (Set.Ioc (l₂ : ℝ) ((l₂ : ℝ) + 1))
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases hx1 with ⟨h1a, h1b⟩
        rcases hx2 with ⟨h2a, h2b⟩
        have : l₁ = l₂ := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
            linarith
          · have : (l₂ : ℝ) + 1 ≤ (l₁ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hgt)
            linarith
        exact hne this)
      (fun l _ => hg.integrableOn)]
    exact setIntegral_le_integral hg (ae_of_all _ hgnn)
  calc ∑ l ∈ S, binSup F (l : ℝ) ((l : ℝ) + 1)
      ≤ ∑ l ∈ S, ((∫ v in (l : ℝ)..((l : ℝ) + 1), |F v|) + ∫ t in (l : ℝ)..((l : ℝ) + 1), |F' t|) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hb := binSup_le_integral hF hFTC (a := (l : ℝ)) (b := (l : ℝ) + 1) (by linarith)
          (hF'_int.intervalIntegrable)
        simpa [add_sub_cancel_left] using hb
    _ = (∑ l ∈ S, ∫ v in (l : ℝ)..((l : ℝ) + 1), |F v|) +
        (∑ l ∈ S, ∫ t in (l : ℝ)..((l : ℝ) + 1), |F' t|) := Finset.sum_add_distrib
    _ ≤ (∫ u, |F u|) + (∫ t, |F' t|) :=
        add_le_add (hsum_disj (fun u => |F u|) hF_int.abs (fun _ => abs_nonneg _))
          (hsum_disj (fun t => |F' t|) hF'_int.abs (fun _ => abs_nonneg _))

/-- Sum of width-`2R` bin suprema `binSup F (l - R) (l + R)` over any finite `S ⊆ ℤ` (for `R ≥ 1`)
is bounded by `2 R * (‖F‖₁ + ‖F'‖₁)`. -/
lemma sum_binSup_width_le {F F' : ℝ → ℝ} (hF : Continuous F)
    (hFTC : ∀ x y : ℝ, x ≤ y → F y - F x = ∫ t in x..y, F' t)
    (hF_int : Integrable F volume) (hF'_int : Integrable F' volume)
    {R : ℕ} (hR : 1 ≤ R) (S : Finset ℤ) :
    ∑ l ∈ S, binSup F ((l - R : ℤ) : ℝ) ((l + R : ℤ) : ℝ) ≤
      (2 * R : ℝ) * ((∫ u, |F u|) + (∫ t, |F' t|)) := by
  let J : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)
  have hJ_card : J.card = 2 * R := by
    dsimp only [J]
    rw [Int.card_Ico]
    omega
  have hpt : ∀ l : ℤ, binSup F ((l - R : ℤ) : ℝ) ((l + R : ℤ) : ℝ) ≤
      ∑ j ∈ J, binSup F ((l + j : ℤ) : ℝ) (((l + j : ℤ) : ℝ) + 1) := by
    intro l
    unfold binSup
    have hle : ((l - R : ℤ) : ℝ) ≤ ((l + R : ℤ) : ℝ) := by exact_mod_cast (by omega : l - R ≤ l + R)
    refine csSup_le ⟨|F ((l - R : ℤ) : ℝ)|, ((l - R : ℤ) : ℝ), ⟨le_rfl, hle⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    -- Pick `j ∈ J` such that `u ∈ [l + j, l + j + 1]`!
    have hex : ∃ j ∈ J, u ∈ Set.Icc ((l + j : ℤ) : ℝ) (((l + j : ℤ) : ℝ) + 1) := by
      by_cases htop : u = ((l + R : ℤ) : ℝ)
      · refine ⟨(R : ℤ) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [htop]
        constructor <;> (push_cast; linarith)
      · have hult : u < ((l + R : ℤ) : ℝ) := lt_of_le_of_ne hu.2 htop
        refine ⟨⌊u⌋ - l, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
        · have h1 : l - (R : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr hu.1
          omega
        · have h2 : ⌊u⌋ < l + (R : ℤ) := Int.floor_lt.mpr hult
          omega
        · have hadd : l + (⌊u⌋ - l) = ⌊u⌋ := by omega
          rw [hadd]
          exact ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
    obtain ⟨j, hj, huj⟩ := hex
    calc |F u|
        ≤ binSup F ((l + j : ℤ) : ℝ) (((l + j : ℤ) : ℝ) + 1) := abs_le_binSup hF huj
      _ ≤ ∑ j' ∈ J, binSup F ((l + j' : ℤ) : ℝ) (((l + j' : ℤ) : ℝ) + 1) :=
          Finset.single_le_sum (f := fun j' : ℤ => binSup F ((l + j' : ℤ) : ℝ) (((l + j' : ℤ) : ℝ) + 1))
            (fun j' _ => binSup_nonneg hF (by linarith)) hj
  calc ∑ l ∈ S, binSup F ((l - R : ℤ) : ℝ) ((l + R : ℤ) : ℝ)
      ≤ ∑ l ∈ S, ∑ j ∈ J, binSup F ((l + j : ℤ) : ℝ) (((l + j : ℤ) : ℝ) + 1) :=
        Finset.sum_le_sum fun l _ => hpt l
    _ = ∑ j ∈ J, ∑ l ∈ S, binSup F ((l + j : ℤ) : ℝ) (((l + j : ℤ) : ℝ) + 1) := Finset.sum_comm
    _ ≤ ∑ _j ∈ J, ((∫ u, |F u|) + (∫ t, |F' t|)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hinj : Set.InjOn (fun l : ℤ => l + j) (S : Set ℤ) := fun a _ b _ h => by dsimp only at h; omega
        rw [← Finset.sum_image (f := fun k : ℤ => binSup F (k : ℝ) ((k : ℝ) + 1)) hinj]
        exact sum_binSup_unit_le hF hFTC hF_int hF'_int (S.image (fun l => l + j))
    _ = (J.card : ℝ) * ((∫ u, |F u|) + (∫ t, |F' t|)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * R : ℝ) * ((∫ u, |F u|) + (∫ t, |F' t|)) := by rw [hJ_card]; push_cast; rfl

/-! ### Section 5: Elementary support Cauchy–Schwarz -/

/-- Support Cauchy–Schwarz: if `f` vanishes outside `[a, b]` (`a ≤ b`), then
`∫ u, |f u| ≤ √(b - a) * √(∫ u, f u ^ 2)`. -/
lemma integral_abs_le_sqrt_mul_l2 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ u, u ∉ Set.Icc a b → f u = 0)
    (hf1 : Integrable f volume) (hf2 : Integrable (fun u => f u ^ 2) volume) :
    ∫ u, |f u| ≤ Real.sqrt (b - a) * Real.sqrt (∫ u, f u ^ 2) := by
  have hI1 : ∫ u, |f u| = ∫ u in Set.Icc a b, |f u| := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; dsimp only; rw [hsupp u hu, abs_zero]
  have hI2 : ∫ u, f u ^ 2 = ∫ u in Set.Icc a b, f u ^ 2 := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; dsimp only; rw [hsupp u hu, sq, mul_zero]
  rw [hI1, hI2]
  by_cases heq : a = b
  · subst heq
    simp
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    set I₁ := ∫ u in Set.Icc a b, |f u|
    set I₂ := ∫ u in Set.Icc a b, f u ^ 2
    set c : ℝ := I₁ / (b - a)
    have hvol : ∫ _u in Set.Icc a b, (1 : ℝ) = b - a := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]
    have hquad : 0 ≤ ∫ u in Set.Icc a b, (|f u| - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hexpand : (fun u => (|f u| - c) ^ 2) = fun u => (f u ^ 2 - 2 * c * |f u|) + c ^ 2 * 1 := by
      ext u; rw [sub_sq, sq_abs]; ring
    rw [hexpand] at hquad
    have hint_c : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a b) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hint_sub : IntegrableOn (fun u => f u ^ 2 - 2 * c * |f u|) (Set.Icc a b) volume :=
      hf2.integrableOn.sub (hf1.abs.integrableOn.const_mul (2 * c))
    rw [integral_add hint_sub (hint_c.const_mul (c ^ 2)),
      integral_sub hf2.integrableOn (hf1.abs.integrableOn.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hvol] at hquad
    -- `0 ≤ I₂ - 2 * c * I₁ + c^2 * (b - a) = I₂ - I₁^2 / (b - a)`!
    have hsq_le : I₁ ^ 2 ≤ (b - a) * I₂ := by
      have hc_eq : 2 * c * I₁ - c ^ 2 * (b - a) = I₁ ^ 2 / (b - a) := by
        dsimp only [c]; field_simp [hpos.ne']; ring
      have : I₁ ^ 2 / (b - a) ≤ I₂ := by linarith
      linarith [(div_le_iff₀ hpos).mp this]
    have hI1_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    have hI2_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    rw [← Real.sqrt_sq hI1_nn, ← Real.sqrt_mul hpos.le]
    exact Real.sqrt_le_sqrt hsq_le

/-! ### Section 6: Exact Fourier Transforms of `hingeDeriv`, `hingeKernel`, and Differences -/

/-- Exact complex integral of `exp(-α u)` on `[a, b]` for `α ≠ 0`. -/
lemma integral_exp_neg_mul {α : ℂ} (hα : α ≠ 0) (a b : ℝ) :
    ∫ u in a..b, Complex.exp (-(α * (u : ℂ))) =
      (Complex.exp (-(α * (a : ℂ))) - Complex.exp (-(α * (b : ℂ)))) / α := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => -Complex.exp (-(α * (u : ℂ))) / α) (Complex.exp (-(α * (u : ℂ)))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -(α * (u : ℂ))) (-α) u := by
      have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-α)
      convert this using 1
      · ext x; simp [neg_mul]
      · simp
    have h2 := (Complex.hasDerivAt_exp (-(α * (u : ℂ)))).comp u h1
    have h3 := h2.neg.div_const α
    convert h3 using 1
    · ext x; rfl
    · field_simp [hα]
  have hcont : Continuous (fun u : ℝ => Complex.exp (-(α * (u : ℂ)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  field_simp [hα]
  ring

/-- Exact complex integral of `(u - c) * exp(-α u)` on `[c, b]` for `α ≠ 0`. -/
lemma integral_sub_mul_exp_neg_mul {α : ℂ} (hα : α ≠ 0) (c b : ℝ) :
    ∫ u in c..b, (((u - c : ℝ) : ℂ) * Complex.exp (-(α * (u : ℂ)))) =
      Complex.exp (-(α * (c : ℂ))) / α ^ 2 -
        ((((b - c : ℝ) : ℂ) / α + 1 / α ^ 2) * Complex.exp (-(α * (b : ℂ)))) := by
  let G : ℝ → ℂ := fun u => -((((u - c : ℝ) : ℂ) / α + 1 / α ^ 2) * Complex.exp (-(α * (u : ℂ))))
  have hderiv : ∀ u ∈ Set.uIcc c b,
      HasDerivAt G (((u - c : ℝ) : ℂ) * Complex.exp (-(α * (u : ℂ)))) u := by
    intro u _
    have hd_lin : HasDerivAt (fun u : ℝ => ((u - c : ℝ) : ℂ) / α + 1 / α ^ 2) (1 / α) u := by
      have hsub : HasDerivAt (fun u : ℝ => ((u - c : ℝ) : ℂ)) (1 : ℂ) u := by
        have := (Complex.ofRealCLM.hasDerivAt (x := u)).sub_const (c : ℂ)
        convert this using 1
        · ext x; simp
        · simp
      have hdiv := hsub.div_const α
      have hadd := hdiv.add_const (1 / α ^ 2)
      convert hadd using 1
    have hd_exp : HasDerivAt (fun u : ℝ => Complex.exp (-(α * (u : ℂ))))
        (Complex.exp (-(α * (u : ℂ))) * (-α)) u := by
      have h1 : HasDerivAt (fun u : ℝ => -(α * (u : ℂ))) (-α) u := by
        have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-α)
        convert this using 1
        · ext x; simp [neg_mul]
        · simp
      exact (Complex.hasDerivAt_exp _).comp u h1
    have hprod := (hd_lin.mul hd_exp).neg
    convert hprod using 1
    field_simp [hα]; ring
  have hcont : Continuous (fun u : ℝ => ((u - c : ℝ) : ℂ) * Complex.exp (-(α * (u : ℂ)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable c b)]
  dsimp only [G]
  simp only [sub_self, Complex.ofReal_zero, zero_div, zero_add]
  ring

/-- Helper: `Complex.exp (-((2 * π * ξ * I) * log c)) = (c : ℂ) ^ (I * ((-2 * π * ξ : ℝ) : ℂ))` for `c ≥ 1`. -/
lemma exp_neg_two_pi_I_mul_log {c : ℕ} (hc : 1 ≤ c) (ξ : ℝ) :
    Complex.exp (-((2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) * ((Real.log (c : ℝ) : ℝ) : ℂ))) =
      (c : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hcpos.ne')]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hcpos.le]
  push_cast; ring

/-- Exact Fourier transform of `hingeDeriv m` for squarefree `m` with `1 < m` and `ξ ≠ 0`:
`𝓕 (hingeDeriv m) ξ = (1 / (2π i ξ)) * ∏_{p ∣ m} (1 - p^(-2π i ξ))`. -/
theorem fourier_hingeDeriv {m : ℕ} (hm : Squarefree m) (hm1 : 1 < m) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun u : ℝ => (hingeDeriv m u : ℂ)) ξ =
      (1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I)) *
        ∏ p ∈ m.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))) := by
  set α : ℂ := 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I
  have hα : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hξ)) Complex.I_ne_zero
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1.le)
  -- Restrict Fourier integral to `[0, log m]` since `hingeDeriv m` vanishes outside `(0, log m]`.
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp_eq : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (hingeDeriv m v : ℂ)) =
      ∫ v in (0 : ℝ)..(Real.log (m : ℝ)), Complex.exp (-(α * (v : ℂ))) * (hingeDeriv m v : ℂ) := by
    rw [intervalIntegral.integral_of_le hlogm_nn]
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ (v : ℝ) ∂volume, v ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with v _hv0
    by_cases hv : v ∈ Set.Ioc (0 : ℝ) (Real.log (m : ℝ))
    · rw [Set.indicator_of_mem hv, smul_eq_mul]
      congr 2; dsimp only [α]; push_cast; ring
    · rw [Set.indicator_of_notMem hv]
      rw [Set.mem_Ioc, not_and_or] at hv
      rcases hv with hle | hgt
      · rw [hingeDeriv_eq_zero_of_nonpos m (not_lt.mp hle)]; simp
      · rw [hingeDeriv_eq_zero_of_log_lt hm1 (not_le.mp hgt)]; simp
  rw [hsupp_eq]
  -- Expand `hingeDeriv m v` as a finite sum over `c ∈ m.divisors`.
  have hexp_sum : (fun v : ℝ => Complex.exp (-(α * (v : ℂ))) * (hingeDeriv m v : ℂ)) =
      fun v => ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
        (if Real.log (c : ℝ) < v then Complex.exp (-(α * (v : ℂ))) else 0) := by
    ext v; unfold hingeDeriv; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [hexp_sum, intervalIntegral.integral_finsetSum]
  · -- Compute each term `∫_0^{log m} 1_{log c < v} exp(-α v) dv = ∫_{log c}^{log m} exp(-α v) dv`.
    have hterm : ∀ c ∈ m.divisors,
        ∫ v in (0 : ℝ)..(Real.log (m : ℝ)), (ArithmeticFunction.moebius c : ℂ) *
          (if Real.log (c : ℝ) < v then Complex.exp (-(α * (v : ℂ))) else 0) =
        (ArithmeticFunction.moebius c : ℂ) *
          ((Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ))) -
            Complex.exp (-(α * ((Real.log (m : ℝ) : ℝ) : ℂ)))) / α) := by
      intro c hc
      have hc1 : 1 ≤ c := Nat.pos_of_mem_divisors hc
      have hlogc_nn : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc1)
      have hlogc_le : Real.log (c : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by exact_mod_cast hc1) (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hc))
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcont : Continuous (fun v : ℝ => Complex.exp (-(α * (v : ℂ)))) := by fun_prop
      have hint1 : IntervalIntegrable (fun v : ℝ => if Real.log (c : ℝ) < v then Complex.exp (-(α * (v : ℂ))) else 0)
          volume 0 (Real.log (c : ℝ)) := by
        refine (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with v hv
        rw [Set.uIoc_of_le hlogc_nn] at hv
        rw [ite_eq_right (by linarith [hv.2])]
      have hint2 : IntervalIntegrable (fun v : ℝ => if Real.log (c : ℝ) < v then Complex.exp (-(α * (v : ℂ))) else 0)
          volume (Real.log (c : ℝ)) (Real.log (m : ℝ)) := by
        refine (hcont.intervalIntegrable _ _).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with v hv
        rw [Set.uIoc_of_le hlogc_le] at hv
        rw [ite_eq_left hv.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 : ∫ v in (0 : ℝ)..(Real.log (c : ℝ)),
          (if Real.log (c : ℝ) < v then Complex.exp (-(α * (v : ℂ))) else 0) = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
        · simp
        · filter_upwards with v hv
          rw [Set.uIoc_of_le hlogc_nn] at hv
          rw [ite_eq_right (by linarith [hv.2])]
      have h2 : ∫ v in (Real.log (c : ℝ))..(Real.log (m : ℝ)),
          (if Real.log (c : ℝ) < v then Complex.exp (-(α * (v : ℂ))) else 0) =
          ∫ v in (Real.log (c : ℝ))..(Real.log (m : ℝ)), Complex.exp (-(α * (v : ℂ))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with v hv
        rw [Set.uIoc_of_le hlogc_le] at hv
        rw [ite_eq_left hv.1]
      rw [h1, h2, zero_add, integral_exp_neg_mul hα]
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
          ((Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ))) -
            Complex.exp (-(α * ((Real.log (m : ℝ) : ℝ) : ℂ)))) / α) =
        (1 / α) * (∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
            Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ)))) -
          (Complex.exp (-(α * ((Real.log (m : ℝ) : ℝ) : ℂ))) / α) *
            ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    have hμ0 : ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) = 0 := by
      have h := sum_moebius_real_eq_zero hm1
      have hC := congr_arg Complex.ofReal h
      simpa using hC
    rw [hμ0, mul_zero, sub_zero]
    congr 1
    have hcongr : ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
          Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ))) =
        ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
          ((c : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))) :=
      Finset.sum_congr rfl fun c hc => by rw [exp_neg_two_pi_I_mul_log (Nat.pos_of_mem_divisors hc) ξ]
    rw [hcongr]
    refine sum_moebius_mul_eq_prod_sub hm (by simp) (fun a b ha hb _ => ?_)
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    rw [Nat.cast_mul, ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
      Complex.mul_cpow_ofReal_nonneg hapos.le hbpos.le]
  · intro c _
    have hcont : Continuous (fun v : ℝ => Complex.exp (-(α * (v : ℂ)))) := by fun_prop
    refine IntervalIntegrable.const_mul ?_ _
    have hmeas : AEStronglyMeasurable (fun v : ℝ => if Real.log (c : ℝ) < v then Complex.exp (-(α * (v : ℂ))) else 0)
        (volume.restrict (Set.uIoc 0 (Real.log (m : ℝ)))) :=
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) hcont.measurable measurable_const).aestronglyMeasurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas ?_
    filter_upwards with v
    split_ifs
    · have : -(α * (v : ℂ)) = (((-2 * Real.pi * ξ * v : ℝ) : ℂ) * Complex.I) := by
        dsimp only [α]; push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · simp

/-- Exact Fourier transform of `hingeKernel m` for squarefree `m` with `2 ≤ m.primeFactors.card`
and `ξ ≠ 0`:
`𝓕 (hingeKernel m) ξ = (1 / (2π i ξ)²) * ∏_{p ∣ m} (1 - p^(-2π i ξ))`. -/
theorem fourier_hingeKernel {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun u : ℝ => (hingeKernel m u : ℂ)) ξ =
      (1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) ^ 2) *
        ∏ p ∈ m.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hm1 : 1 < m := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactors hp))
  set α : ℂ := 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I
  have hα : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hξ)) Complex.I_ne_zero
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1.le)
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp_eq : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (hingeKernel m v : ℂ)) =
      ∫ v in (0 : ℝ)..(Real.log (m : ℝ)), Complex.exp (-(α * (v : ℂ))) * (hingeKernel m v : ℂ) := by
    rw [intervalIntegral.integral_of_le hlogm_nn, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ Set.Ioc (0 : ℝ) (Real.log (m : ℝ))
    · rw [Set.indicator_of_mem hv]; dsimp only; rw [smul_eq_mul]
      congr 2; dsimp only [α]; push_cast; ring
    · rw [Set.indicator_of_notMem hv]; dsimp only
      rw [Set.mem_Ioc, not_and_or] at hv
      rcases hv with hle | hgt
      · rw [hingeKernel_eq_zero_of_nonpos m (not_lt.mp hle)]; simp
      · rw [hingeKernel_eq_zero_of_log_le hm hcard (le_of_lt (not_le.mp hgt))]; simp
  rw [hsupp_eq]
  have hexp_sum : (fun v : ℝ => Complex.exp (-(α * (v : ℂ))) * (hingeKernel m v : ℂ)) =
      fun v => ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
        (((max (v - Real.log (c : ℝ)) 0 : ℝ) : ℂ) * Complex.exp (-(α * (v : ℂ)))) := by
    ext v; unfold hingeKernel; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hexp_sum, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ c ∈ m.divisors,
        ∫ v in (0 : ℝ)..(Real.log (m : ℝ)), (ArithmeticFunction.moebius c : ℂ) *
          (((max (v - Real.log (c : ℝ)) 0 : ℝ) : ℂ) * Complex.exp (-(α * (v : ℂ)))) =
        (ArithmeticFunction.moebius c : ℂ) *
          (Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ))) / α ^ 2 -
            ((((Real.log (m : ℝ) - Real.log (c : ℝ) : ℝ) : ℂ) / α + 1 / α ^ 2) *
              Complex.exp (-(α * ((Real.log (m : ℝ) : ℝ) : ℂ))))) := by
      intro c hc
      have hc1 : 1 ≤ c := Nat.pos_of_mem_divisors hc
      have hlogc_nn : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc1)
      have hlogc_le : Real.log (c : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by exact_mod_cast hc1) (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hc))
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcont : Continuous (fun v : ℝ => ((max (v - Real.log (c : ℝ)) 0 : ℝ) : ℂ) * Complex.exp (-(α * (v : ℂ)))) := by
        fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (Real.log (c : ℝ)))
        (hcont.intervalIntegrable (Real.log (c : ℝ)) (Real.log (m : ℝ)))]
      have h1 : ∫ v in (0 : ℝ)..(Real.log (c : ℝ)),
          ((max (v - Real.log (c : ℝ)) 0 : ℝ) : ℂ) * Complex.exp (-(α * (v : ℂ))) = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
        · simp
        · filter_upwards with v hv
          rw [Set.uIoc_of_le hlogc_nn] at hv
          rw [max_eq_right (by linarith [hv.2])]; simp
      have h2 : ∫ v in (Real.log (c : ℝ))..(Real.log (m : ℝ)),
          ((max (v - Real.log (c : ℝ)) 0 : ℝ) : ℂ) * Complex.exp (-(α * (v : ℂ))) =
          ∫ v in (Real.log (c : ℝ))..(Real.log (m : ℝ)),
            (((v - Real.log (c : ℝ) : ℝ) : ℂ) * Complex.exp (-(α * (v : ℂ)))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with v hv
        rw [Set.uIoc_of_le hlogc_le] at hv
        rw [max_eq_left (by linarith [hv.1])]
      rw [h1, h2, zero_add, integral_sub_mul_exp_neg_mul hα]
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
          (Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ))) / α ^ 2 -
            ((((Real.log (m : ℝ) - Real.log (c : ℝ) : ℝ) : ℂ) / α + 1 / α ^ 2) *
              Complex.exp (-(α * ((Real.log (m : ℝ) : ℝ) : ℂ))))) =
        (1 / α ^ 2) * (∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
            Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ)))) -
          ((((Real.log (m : ℝ) : ℂ) / α + 1 / α ^ 2) * Complex.exp (-(α * ((Real.log (m : ℝ) : ℝ) : ℂ)))) *
            ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ)) +
          ((Complex.exp (-(α * ((Real.log (m : ℝ) : ℝ) : ℂ))) / α) *
            ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) * (Real.log (c : ℝ) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    rw [hsplit]
    have hμ0 : ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) = 0 := by
      simpa using congr_arg Complex.ofReal (sum_moebius_real_eq_zero hm1)
    have hμlog0 : ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) * (Real.log (c : ℝ) : ℂ) = 0 := by
      simpa using congr_arg Complex.ofReal (sum_moebius_mul_log_eq_zero hm hcard)
    rw [hμ0, hμlog0, mul_zero, mul_zero, sub_zero, add_zero]
    congr 1
    have hcongr : ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
          Complex.exp (-(α * ((Real.log (c : ℝ) : ℝ) : ℂ))) =
        ∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℂ) *
          ((c : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))) :=
      Finset.sum_congr rfl fun c hc => by rw [exp_neg_two_pi_I_mul_log (Nat.pos_of_mem_divisors hc) ξ]
    rw [hcongr]
    refine sum_moebius_mul_eq_prod_sub hm (by simp) (fun a b ha hb _ => ?_)
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    rw [Nat.cast_mul, ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
      Complex.mul_cpow_ofReal_nonneg hapos.le hbpos.le]
  · intro c _
    have hcont : Continuous (fun v : ℝ => (ArithmeticFunction.moebius c : ℂ) *
        (((max (v - Real.log (c : ℝ)) 0 : ℝ) : ℂ) * Complex.exp (-(α * (v : ℂ))))) := by fun_prop
    exact hcont.intervalIntegrable _ _

/-- Fourier transform of a translated difference `u ↦ f(u + H) - f(u)`. -/
lemma fourier_translate_sub {f : ℝ → ℂ} (hf : Integrable f volume) (H ξ : ℝ) :
    𝓕 (fun u : ℝ => f (u + H) - f u) ξ =
      (Complex.exp (((2 * Real.pi * H * ξ : ℝ) : ℂ) * Complex.I) - 1) * 𝓕 f ξ := by
  have h1 : Integrable (fun u => f (u + H)) volume := hf.comp_add_right H
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hsub : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (f (v + H) - f v)) =
      (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f (v + H)) -
      (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v) := by
    have heq : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (f (v + H) - f v)) =
        fun v => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f (v + H) -
                 Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v := by
      ext v; simp only [smul_eq_mul]; ring
    rw [heq, integral_sub]
    · exact (Real.fourierIntegral_convergent_iff ξ).mpr h1 |>.congr (ae_of_all _ fun v => by
        simp [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul, mul_assoc, mul_comm])
    · exact (Real.fourierIntegral_convergent_iff ξ).mpr hf |>.congr (ae_of_all _ fun v => by
        simp [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul, mul_assoc, mul_comm])
  rw [hsub]
  have hshift : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f (v + H) =
      Complex.exp (((2 * Real.pi * H * ξ : ℝ) : ℂ) * Complex.I) *
        ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v := by
    rw [← integral_add_right_eq_self (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f (v + H)) (-H)]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have hadd : v + -H + H = v := by ring
    rw [hadd]
    simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hshift]
  ring

theorem fourier_hingeDiff {m : ℕ} (hm : Squarefree m) (hcard : 2 ≤ m.primeFactors.card)
    (H : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun u : ℝ => (hingeDiff m H u : ℂ)) ξ =
      (Complex.exp (((2 * Real.pi * H * ξ : ℝ) : ℂ) * Complex.I) - 1) *
        (1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) ^ 2) *
        ∏ p ∈ m.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))) := by
  have hint : Integrable (fun u : ℝ => (hingeKernel m u : ℂ)) volume :=
    (hingeKernel_integrable hm hcard).ofReal
  have heq : (fun u : ℝ => (hingeDiff m H u : ℂ)) =
      fun u => (hingeKernel m (u + H) : ℂ) - (hingeKernel m u : ℂ) := by
    ext u; simp [hingeDiff]
  rw [heq, fourier_translate_sub hint H ξ, fourier_hingeKernel hm hcard hξ]
  ring

theorem fourier_hingeDiffDeriv {m : ℕ} (hm : Squarefree m) (hm1 : 1 < m)
    (H : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun u : ℝ => (hingeDiffDeriv m H u : ℂ)) ξ =
      (Complex.exp (((2 * Real.pi * H * ξ : ℝ) : ℂ) * Complex.I) - 1) *
        (1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I)) *
        ∏ p ∈ m.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))) := by
  have hint : Integrable (fun u : ℝ => (hingeDeriv m u : ℂ)) volume :=
    (hingeDeriv_integrable hm1).ofReal
  have heq : (fun u : ℝ => (hingeDiffDeriv m H u : ℂ)) =
      fun u => (hingeDeriv m (u + H) : ℂ) - (hingeDeriv m u : ℂ) := by
    ext u; simp [hingeDiffDeriv]
  rw [heq, fourier_translate_sub hint H ξ, fourier_hingeDeriv hm hm1 hξ]
  ring

/-! ### Section 7: `L¹ ∩ L²` Plancherel Theorem -/

/-- **Plancherel's Theorem for `L¹ ∩ L²` real functions:**
If `f : ℝ → ℝ` is integrable, its complexification lies in `L²`, and its classical Fourier
transform `𝓕 (fun u => (f u : ℂ))` lies in `L²`, then
`∫ u, f u ^ 2 = ∫ ξ, ‖𝓕 (fun u => (f u : ℂ)) ξ‖ ^ 2`. -/
theorem plancherel_l1_l2 {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hf2 : MemLp (fun u => (f u : ℂ)) 2 volume)
    (hF2 : MemLp (𝓕 (fun u => (f u : ℂ))) 2 volume) :
    ∫ u, f u ^ 2 = ∫ ξ, ‖𝓕 (fun u => (f u : ℂ)) ξ‖ ^ 2 := by
  set fC : ℝ → ℂ := fun u => (f u : ℂ)
  have hfC1 : Integrable fC volume := hf1.ofReal
  -- Identify the `L²` Fourier transform `𝓕 (hf2.toLp)` with `hF2.toLp` via tempered distributions.
  have hLp_eq : 𝓕 (hf2.toLp fC) = hF2.toLp (𝓕 fC) := by
    have hker := MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    have hsub_zero : 𝓕 (hf2.toLp fC) - hF2.toLp (𝓕 fC) = 0 := by
      have hmem : 𝓕 (hf2.toLp fC) - hF2.toLp (𝓕 fC) ∈
          (MeasureTheory.Lp.toTemperedDistributionCLM (E := ℝ) ℂ volume 2).ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
          MeasureTheory.Lp.toTemperedDistributionCLM_apply,
          MeasureTheory.Lp.toTemperedDistributionCLM_apply]
        rw [sub_eq_zero]
        rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq]
        ext g
        rw [TemperedDistribution.fourier_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
          MeasureTheory.Lp.toTemperedDistribution_apply]
        have hLHS : ∫ x : ℝ, (𝓕 g) x • (hf2.toLp fC) x = ∫ x : ℝ, (𝓕 g) x • fC x := by
          refine integral_congr_ae ?_
          filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]
        have hRHS : ∫ ξ : ℝ, g ξ • (hF2.toLp (𝓕 fC)) ξ = ∫ ξ : ℝ, g ξ • (𝓕 fC) ξ := by
          refine integral_congr_ae ?_
          filter_upwards [hF2.coeFn_toLp] with ξ hξ; rw [hξ]
        rw [hLHS, hRHS]
        -- Fubini flip!
        have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip (e := Real.fourierChar)
          (μ := volume) (ν := volume) (L := innerₗ ℝ)
          (f := fC) (g := (g : ℝ → ℂ)) (ContinuousLinearMap.mul ℂ ℂ)
          Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfC1 g.integrable
        have hfg : ∀ x : ℝ, (𝓕 g) x = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip (g : ℝ → ℂ) x := by
          intro x
          change 𝓕 (g : ℝ → ℂ) x = _
          simp only [Real.fourier_eq, VectorFourier.fourierIntegral]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          congr 2
          simp only [LinearMap.flip_apply]
          rw [real_inner_comm]
          rfl
        have hfc : ∀ ξ : ℝ, 𝓕 fC ξ = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) fC ξ := fun _ => rfl
        simp only [smul_eq_mul, hfg, hfc]
        have hflip' : ∫ ξ : ℝ, g ξ * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) fC ξ =
            ∫ x : ℝ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip (g : ℝ → ℂ) x * fC x := by
          simpa only [ContinuousLinearMap.mul_apply', mul_comm] using hflip
        exact hflip'.symm
      rw [hker, Submodule.mem_bot] at hmem
      exact hmem
    exact sub_eq_zero.mp hsub_zero
  -- Now equate squared `L²` norms via `Lp.norm_fourier_eq`!
  have hnorm : ‖hF2.toLp (𝓕 fC)‖ = ‖hf2.toLp fC‖ := by
    rw [← hLp_eq, MeasureTheory.Lp.norm_fourier_eq]
  have hsq : ‖hF2.toLp (𝓕 fC)‖ ^ 2 = ‖hf2.toLp fC‖ ^ 2 := by rw [hnorm]
  -- Convert `‖g.toLp‖ ^ 2` to `∫ ‖g‖ ^ 2` via `Lp.norm_toLp` and `eLpNorm_eq_lintegral_rpow_enorm_toReal`!
  have hnorm_sq_eq : ∀ {g : ℝ → ℂ} (hg : MemLp g 2 volume),
      ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    intro g hg
    have hint : Integrable (fun x => ‖g x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    rw [MeasureTheory.Lp.norm_toLp g hg]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ofReal_norm]
    norm_cast
  rw [hnorm_sq_eq hF2, hnorm_sq_eq hf2] at hsq
  have hreal : (∫ x, ‖fC x‖ ^ 2) = ∫ x, f x ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [fC, Complex.norm_real]
  rw [hreal] at hsq
  exact hsq.symm

end TruncatedMangoldtHolder
