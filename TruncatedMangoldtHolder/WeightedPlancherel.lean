import Mathlib
import TruncatedMangoldtHolder.Defs
import TruncatedMangoldtHolder.ArithTools
import TruncatedMangoldtHolder.PrimeCosineBound
import TruncatedMangoldtHolder.HingeKernel

/-!
# Tilted Plancherel Mean Bounds for Möbius Hinge Kernels

This file combines the exact Fourier transform and `L¹ ∩ L²` Plancherel theorem from
`HingeKernel`, the multiplicative Euler-product identities from `ArithTools`, and the uniform
prime cosine / Fourier Euler product bound from `PrimeCosineBound` to prove the key tilted
Plancherel mean estimates at the optimal tilt `κ = √2`:

* `weighted_plancherel_fixed`: for all primes `p < q` and real `Z ≥ q`,
  `∑_{A ∈ squarefreeOn S} (s(A) / A) (‖F_{pqA}‖₁ + ‖F'_{pqA}‖₁) ≤ C * log p * log q * (log Z / log q)^(1/2 + √2)`.
* `weighted_plancherel_diff`: for all primes `p < q`, real `Z ≥ q`, and `0 ≤ H ≤ log p`,
  `∑_{A ∈ squarefreeOn S} (s(A) / A) (‖F_{pqA,H}‖₁ + ‖F'_{pqA,H}‖₁) ≤ C * (1 + H) * log q * (log Z / log q)^(1/2 + √2)`.

Here `S = {r prime : q < r ≤ Z}`. Notice that the saving relative to the trivial exponent `2` is
`γ₀ = 3/2 - √2 > 0`.
-/

open scoped BigOperators Real FourierTransform
open MeasureTheory

namespace TruncatedMangoldtHolder

/-! ### Section 1: Elementary complex phase bounds -/

lemma norm_one_sub_exp_I_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ min |θ| 2 := by
  refine le_min ?_ ?_
  · have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤ θ ^ 2 := by
      rw [Complex.exp_mul_I]
      have hre : ((1 : ℂ) - (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).re =
          1 - Real.cos θ := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : ((1 : ℂ) - (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).im =
          -Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have hcos := Real.cos_two_mul (θ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at hcos
        linarith
      have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h1
  · calc ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_one, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num

lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ min |θ| 2 := by
  rw [norm_sub_rev]
  exact norm_one_sub_exp_I_le θ

lemma norm_one_sub_cpow_I_le {p : ℕ} (hp : 1 ≤ p) (τ : ℝ) :
    ‖(1 : ℂ) - (p : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ min (|τ| * Real.log (p : ℝ)) 2 := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlognn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hcpow : (p : ℂ) ^ (Complex.I * (τ : ℂ)) = Complex.exp (((τ * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hppos.ne')]
    congr 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hppos.le]
    push_cast; ring
  rw [hcpow]
  have h := norm_one_sub_exp_I_le (τ * Real.log (p : ℝ))
  rwa [abs_mul, abs_of_nonneg hlognn] at h

/-! ### Section 2: Low- and high-frequency integral bounds -/

/-- On `[-1, 1]`, the low-frequency kernel `min(2π|ξ| Q, 2)² / (2π|ξ|)²` integrates to at most
`(4 / π) * Q` for any `Q > 0`. -/
lemma integral_low_freq_bound {Q : ℝ} (hQ : 0 < Q) :
    IntegrableOn (fun ξ : ℝ => min (2 * Real.pi * |ξ| * Q) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)
      (Set.Icc (-1 : ℝ) 1) volume ∧
    ∫ ξ in Set.Icc (-1 : ℝ) 1, min (2 * Real.pi * |ξ| * Q) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2 ≤
      (4 / Real.pi) * Q := by
  let g : ℝ → ℝ := fun ξ => min (2 * Real.pi * |ξ| * Q) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    dsimp only [g]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hg_bdd : ∀ ξ : ℝ, |g ξ| ≤ Q ^ 2 := by
    intro ξ
    dsimp only [g]
    have hnn : 0 ≤ min (2 * Real.pi * |ξ| * Q) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    by_cases hξ : ξ = 0
    · subst hξ; simp; positivity
    · have hpos : 0 < 2 * Real.pi * |ξ| := by positivity
      have h1 : min (2 * Real.pi * |ξ| * Q) 2 ≤ 2 * Real.pi * |ξ| * Q := min_le_left _ _
      have h2 : min (2 * Real.pi * |ξ| * Q) 2 ^ 2 ≤ (2 * Real.pi * |ξ| * Q) ^ 2 :=
        pow_le_pow_left₀ (le_min (by positivity) (by norm_num)) h1 2
      rw [div_le_iff₀ (pow_pos hpos 2)]
      calc min (2 * Real.pi * |ξ| * Q) 2 ^ 2
          ≤ (2 * Real.pi * |ξ| * Q) ^ 2 := h2
        _ = Q ^ 2 * (2 * Real.pi * |ξ|) ^ 2 := by ring
  have hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume := by
    refine (integrableOn_const (C := Q ^ 2) (hs := measure_Icc_lt_top.ne)).mono' hg_meas ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs]; exact hg_bdd ξ
  refine ⟨hg_int, ?_⟩
  -- Compare `g ξ` to an explicit majorant `h ξ` that equals `Q²` on `|ξ| ≤ a` and `1 / (π² ξ²)` on `|ξ| > a`,
  -- where `a = min 1 (1 / (π Q))`.
  let a : ℝ := min 1 (1 / (Real.pi * Q))
  have ha_pos : 0 < a := lt_min zero_lt_one (div_pos one_pos (mul_pos Real.pi_pos hQ))
  have ha_le1 : a ≤ 1 := min_le_left _ _
  have ha_leQ : a ≤ 1 / (Real.pi * Q) := min_le_right _ _
  -- Rewrite `∫_{-1}^1 g = ∫_{-1}^0 g + ∫_0^1 g = 2 * ∫_0^1 g` via `g(-ξ) = g(ξ)`.
  have hinterval : ∫ ξ in Set.Icc (-1 : ℝ) 1, g ξ = ∫ ξ in (-1 : ℝ)..1, g ξ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
  rw [hinterval]
  have hint_full : IntervalIntegrable g volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hg_int.mono_set Set.Ioc_subset_Icc_self
  have hint_neg : IntervalIntegrable g volume (-1) 0 :=
    hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by norm_num))
  have hint_pos : IntervalIntegrable g volume 0 1 :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (by norm_num) Set.right_mem_uIcc)
  have hsplit0 : ∫ ξ in (-1 : ℝ)..1, g ξ = (∫ ξ in (-1 : ℝ)..0, g ξ) + ∫ ξ in (0 : ℝ)..1, g ξ :=
    (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
  have heven : ∫ ξ in (-1 : ℝ)..0, g ξ = ∫ ξ in (0 : ℝ)..1, g ξ := by
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h1
    have hcongr : ∫ x in (0 : ℝ)..1, g (-x) = ∫ x in (0 : ℝ)..1, g x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [g]; rw [abs_neg]
    linarith
  -- Split `∫_0^1 g = ∫_0^a g + ∫_a^1 g`!
  have hint_0a : IntervalIntegrable g volume 0 a :=
    hint_pos.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha_pos.le, ha_le1⟩))
  have hint_a1 : IntervalIntegrable g volume a 1 :=
    hint_pos.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha_pos.le, ha_le1⟩) Set.right_mem_uIcc)
  have hsplit_a : ∫ ξ in (0 : ℝ)..1, g ξ = (∫ ξ in (0 : ℝ)..a, g ξ) + ∫ ξ in a..1, g ξ :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0a hint_a1).symm
  have hpart1 : ∫ ξ in (0 : ℝ)..a, g ξ ≤ Q / Real.pi := by
    calc ∫ ξ in (0 : ℝ)..a, g ξ
        ≤ ∫ _ξ in (0 : ℝ)..a, Q ^ 2 :=
          intervalIntegral.integral_mono_on ha_pos.le hint_0a intervalIntegrable_const
            (fun ξ _ => (le_abs_self _).trans (hg_bdd ξ))
      _ = a * Q ^ 2 := by simp
      _ ≤ (1 / (Real.pi * Q)) * Q ^ 2 := mul_le_mul_of_nonneg_right ha_leQ (sq_nonneg Q)
      _ = Q / Real.pi := by field_simp [Real.pi_ne_zero, hQ.ne']
  have hpart2 : ∫ ξ in a..1, g ξ ≤ Q / Real.pi := by
    by_cases ha1 : a = 1
    · rw [ha1, intervalIntegral.integral_same]; positivity
    · have ha_lt1 : a < 1 := lt_of_le_of_ne ha_le1 ha1
      have ha_eq : a = 1 / (Real.pi * Q) := by
        dsimp only [a] at ha_lt1 ⊢
        rcases min_cases (1 : ℝ) (1 / (Real.pi * Q)) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · exact h
      have hdom : ∀ ξ ∈ Set.Icc a 1, g ξ ≤ (1 / Real.pi ^ 2) * (1 / ξ ^ 2) := by
        intro ξ hξ
        have hξpos : 0 < ξ := lt_of_lt_of_le ha_pos hξ.1
        dsimp only [g]
        rw [abs_of_pos hξpos]
        have h1 : min (2 * Real.pi * ξ * Q) 2 ≤ 2 := min_le_right _ _
        have h2 : min (2 * Real.pi * ξ * Q) 2 ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (le_min (by positivity) (by norm_num)) h1 2
        calc min (2 * Real.pi * ξ * Q) 2 ^ 2 / (2 * Real.pi * ξ) ^ 2
            ≤ 2 ^ 2 / (2 * Real.pi * ξ) ^ 2 := div_le_div_of_nonneg_right h2 (by positivity)
          _ = (1 / Real.pi ^ 2) * (1 / ξ ^ 2) := by field_simp [Real.pi_ne_zero, hξpos.ne']
      have hcont_rhs : ContinuousOn (fun ξ : ℝ => (1 / Real.pi ^ 2) * (1 / ξ ^ 2)) (Set.Icc a 1) :=
        continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2)
          (fun ξ hξ => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha_pos hξ.1))))
      have hval : ∫ ξ in a..1, (1 : ℝ) / ξ ^ 2 = 1 / a - 1 := by
        have hd : ∀ ξ ∈ Set.uIcc a 1, HasDerivAt (fun ξ : ℝ => -(1 : ℝ) / ξ) (1 / ξ ^ 2) ξ := by
          intro ξ hξ
          rw [Set.uIcc_of_le ha_le1] at hξ
          have hξ0 : ξ ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos hξ.1)
          convert (hasDerivAt_inv hξ0).neg using 1
          · ext y; simp [neg_div, one_div]
          · simp [one_div]
        have hc : ContinuousOn (fun ξ : ℝ => (1 : ℝ) / ξ ^ 2) (Set.Icc a 1) :=
          continuousOn_const.div (continuousOn_pow 2) (fun ξ hξ => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha_pos hξ.1)))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc ha_le1)]
        ring
      calc ∫ ξ in a..1, g ξ
          ≤ ∫ ξ in a..1, (1 / Real.pi ^ 2) * (1 / ξ ^ 2) :=
            intervalIntegral.integral_mono_on ha_le1 hint_a1 (hcont_rhs.intervalIntegrable_of_Icc ha_le1) hdom
        _ = (1 / Real.pi ^ 2) * (1 / a - 1) := by rw [intervalIntegral.integral_const_mul, hval]
        _ ≤ (1 / Real.pi ^ 2) * (1 / a) := by gcongr; linarith
        _ = Q / Real.pi := by rw [ha_eq]; field_simp [Real.pi_ne_zero, hQ.ne']
  have h4 : (4 / Real.pi) * Q = 2 * (Q / Real.pi + Q / Real.pi) := by ring
  linarith

/-- High-frequency tail integrability: for every `C₂ ≥ 0`, `(1 / ξ²) * (1 + log(2 + 2π|ξ|))^C₂`
is integrable on `{ξ : ℝ | 1 < |ξ|}` with a finite constant bound `C_tail > 0`. -/
lemma integrable_high_freq_tail (C₂ : ℝ) (_hC₂ : 0 ≤ C₂) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      IntegrableOn (fun ξ : ℝ => (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂)
        {ξ : ℝ | 1 < |ξ|} volume ∧
      ∫ ξ in {ξ : ℝ | 1 < |ξ|}, (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ ≤ C_tail := by
  let k : ℕ := Nat.ceil C₂ + 1
  have hk_ge : C₂ ≤ (k : ℝ) := (Nat.le_ceil C₂).trans (by exact_mod_cast Nat.le_succ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp only [k]; positivity
  let ε : ℝ := 1 / (2 * (k : ℝ))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let A : ℝ := 1 + Real.log (2 + 2 * Real.pi) + 1 / ε
  have hA_pos : 0 < A := by
    have hlognn : 0 ≤ Real.log (2 + 2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_pos])
    dsimp only [A]; positivity
  -- Pointwise domination for `t ≥ 1`: `(1 + log(2 + 2π t))^C₂ ≤ A^k * t^(1/2)`.
  have hdom_pos : ∀ t : ℝ, 1 ≤ t →
      (1 + Real.log (2 + 2 * Real.pi * t)) ^ C₂ ≤ A ^ k * t ^ ((1 : ℝ) / 2) := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hlog1 : Real.log (2 + 2 * Real.pi * t) ≤ Real.log (2 + 2 * Real.pi) + Real.log t := by
      have h1 : 2 + 2 * Real.pi * t ≤ (2 + 2 * Real.pi) * t := by nlinarith [Real.pi_pos]
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_mul (by positivity) ht_pos.ne'] at h2
    have hlog2 : Real.log t ≤ (1 / ε) * t ^ ε := by
      have h1 : Real.log (t ^ ε) ≤ t ^ ε := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ε)).trans (by linarith)
      rw [Real.log_rpow ht_pos] at h1
      calc Real.log t = (1 / ε) * (ε * Real.log t) := by field_simp [hε_pos.ne']
        _ ≤ (1 / ε) * t ^ ε := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hte_ge1 : 1 ≤ t ^ ε := Real.one_le_rpow ht hε_pos.le
    have hbase_ge1 : 1 ≤ 1 + Real.log (2 + 2 * Real.pi * t) := by
      linarith [Real.log_nonneg (by nlinarith [Real.pi_pos] : (1 : ℝ) ≤ 2 + 2 * Real.pi * t)]
    have hbase_le : 1 + Real.log (2 + 2 * Real.pi * t) ≤ A * t ^ ε := by
      have hlognn : 0 ≤ Real.log (2 + 2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_pos])
      dsimp only [A]
      nlinarith
    calc (1 + Real.log (2 + 2 * Real.pi * t)) ^ C₂
        ≤ (1 + Real.log (2 + 2 * Real.pi * t)) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hk_ge
      _ ≤ (A * t ^ ε) ^ (k : ℝ) := Real.rpow_le_rpow (by linarith) hbase_le hk_pos.le
      _ = A ^ (k : ℝ) * (t ^ ε) ^ (k : ℝ) := Real.mul_rpow hA_pos.le (Real.rpow_nonneg ht_pos.le ε)
      _ = A ^ k * t ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
          congr 2; dsimp only [ε]; field_simp [hk_pos.ne']
  have hdom : ∀ ξ : ℝ, 1 < |ξ| →
      (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ ≤ A ^ k * |ξ| ^ (-(3 : ℝ) / 2) := by
    intro ξ hξ
    have hpos : 0 < |ξ| := by linarith
    calc (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂
        ≤ (1 / |ξ| ^ 2) * (A ^ k * |ξ| ^ ((1 : ℝ) / 2)) := by
          rw [sq_abs]
          exact mul_le_mul_of_nonneg_left (hdom_pos |ξ| hξ.le) (by positivity)
      _ = A ^ k * (|ξ| ^ ((1 : ℝ) / 2) * |ξ| ^ (-2 : ℝ)) := by
          rw [Real.rpow_neg hpos.le, Real.rpow_two]; ring
      _ = A ^ k * |ξ| ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_add hpos]; congr 2; norm_num
  -- Integrability of `|ξ|^(-3/2)` on `{|ξ| > 1} = Ioi 1 ∪ Iio (-1)`.
  have hset_eq : {ξ : ℝ | 1 < |ξ|} = Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith); exact Or.inl h; exact Or.inr (by linarith)]
  have hint_Ioi : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(3 : ℝ) / 2)) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3 : ℝ) / 2) (c := 1) (by norm_num) zero_lt_one).congr_fun ?_ measurableSet_Ioi
    intro ξ hξ; dsimp only; rw [abs_of_pos (lt_trans zero_lt_one (Set.mem_Ioi.mp hξ))]
  have hint_Iio : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(3 : ℝ) / 2)) (Set.Iio (-1 : ℝ)) volume := by
    have hcomp : IntegrableOn (fun ξ : ℝ => |-ξ| ^ (-(3 : ℝ) / 2)) (Set.Ioi (1 : ℝ)) volume := by
      simpa [abs_neg] using hint_Ioi
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun ξ : ℝ => -ξ) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    have heq := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun ξ : ℝ => |ξ| ^ (-(3 : ℝ) / 2)) (s := Set.Iio (-1 : ℝ)))
    rw [hpre] at heq
    exact heq.mp hcomp
  have hint_maj : IntegrableOn (fun ξ : ℝ => A ^ k * |ξ| ^ (-(3 : ℝ) / 2)) {ξ : ℝ | 1 < |ξ|} volume := by
    rw [hset_eq]
    exact (hint_Ioi.union hint_Iio).const_mul (A ^ k)
  have hf_meas : AEStronglyMeasurable (fun ξ : ℝ => (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂)
      (volume.restrict {ξ : ℝ | 1 < |ξ|}) := by
    fun_prop
  have hf_int : IntegrableOn (fun ξ : ℝ => (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂)
      {ξ : ℝ | 1 < |ξ|} volume := by
    refine hint_maj.mono' hf_meas ?_
    rw [ae_restrict_iff' (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio)]
    filter_upwards with ξ hξ
    have hnn : 0 ≤ (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ := by
      have : 0 ≤ 1 + Real.log (2 + 2 * Real.pi * |ξ|) :=
        by linarith [Real.log_nonneg (by nlinarith [Real.pi_pos, abs_nonneg ξ] : (1 : ℝ) ≤ 2 + 2 * Real.pi * |ξ|)]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg this C₂)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hdom ξ hξ
  let C_tail : ℝ := max (∫ ξ in {ξ : ℝ | 1 < |ξ|}, A ^ k * |ξ| ^ (-(3 : ℝ) / 2)) 1
  refine ⟨C_tail, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hf_int, ?_⟩
  have hle : ∫ ξ in {ξ : ℝ | 1 < |ξ|}, (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ ≤
      ∫ ξ in {ξ : ℝ | 1 < |ξ|}, A ^ k * |ξ| ^ (-(3 : ℝ) / 2) := by
    refine setIntegral_mono_on hf_int hint_maj (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio) hdom
  exact hle.trans (le_max_left _ _)

/-! ### Section 3: Tilted logarithmic first Cauchy–Schwarz factor -/

/-- For any fixed `κ > 0`, there exists `C > 0` such that for all primes `p < q` and real `Z ≥ q`,
letting `S = {r prime : q < r ≤ Z}`,
`∑_{A ∈ squarefreeOn S} (s(A) κ^(ω(A)) / A) log(p q A) ≤ C * log Z * (log Z / log q)^κ`. -/
lemma tilted_log_sum_bound {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℕ, p.Prime → q.Prime → p < q → ∀ Z : ℝ, (q : ℝ) ≤ Z →
      ∑ A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime),
        (sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ) ≤
      C * Real.log Z * (Real.log Z / Real.log (q : ℝ)) ^ κ := by
  obtain ⟨C₁, hC₁, hM1⟩ := mertens_first_upper
  obtain ⟨Cm, hCm, hMp⟩ := mertens_prod_sWeight_upper κ hκ.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := Cm * (2 + 4 * κ * (1 + C₁ / Real.log 2))
  refine ⟨C, by dsimp only [C]; positivity, fun p q hp hq hpq Z hqZ => ?_⟩
  set S := (Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime
  have hS : ∀ r ∈ S, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hZ2 : 2 ≤ Z := hq2.trans hqZ
  have hlogZ_ge : Real.log 2 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ2
  have hlogZ_pos : 0 < Real.log Z := lt_of_lt_of_le hlog2 hlogZ_ge
  let f : ℕ → ℝ := fun A => sWeight A * κ ^ A.primeFactors.card / (A : ℝ)
  have hf1 : f 1 = 1 := by simp [f, sWeight_one]
  have hfmul : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp [f, sWeight_zero]
    · by_cases hb : b = 0
      · subst hb; simp [f, sWeight_zero]
      · dsimp only [f]
        have hdisj : Disjoint a.primeFactors b.primeFactors := by
          rw [Finset.disjoint_left]
          intro r hra hrb
          have hrp := Nat.prime_of_mem_primeFactors hra
          have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hra) (Nat.dvd_of_mem_primeFactors hrb)
          rw [hcop.gcd_eq_one] at hdvd
          exact hrp.not_dvd_one hdvd
        rw [sWeight_mul_of_coprime hcop, Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hdisj,
          pow_add, Nat.cast_mul]
        ring
  have hfnn : ∀ r ∈ S, 0 ≤ f r := fun r _ => by
    dsimp only [f]
    exact div_nonneg (mul_nonneg (sWeight_nonneg r) (pow_nonneg hκ.le _)) (Nat.cast_nonneg r)
  -- Rewrite `log(p q A) = log(p q) + log A`.
  have hsplit : ∑ A ∈ squarefreeOn S, f A * Real.log ((p * q * A : ℕ) : ℝ) =
      Real.log ((p * q : ℕ) : ℝ) * (∑ A ∈ squarefreeOn S, f A) +
      ∑ A ∈ squarefreeOn S, f A * Real.log (A : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA_pos : 0 < A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (mul_pos hp.pos hq.pos).ne') (by exact_mod_cast hA_pos.ne')]
    ring
  rw [show (∑ A ∈ squarefreeOn S, (sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ)) =
      ∑ A ∈ squarefreeOn S, f A * Real.log ((p * q * A : ℕ) : ℝ) from rfl, hsplit]
  have hprod_eq : ∑ A ∈ squarefreeOn S, f A = ∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ)) := by
    rw [sum_squarefreeOn_eq_prod hS hf1 hfmul]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrp := hS r hr
    dsimp only [f]
    rw [hrp.primeFactors, Finset.card_singleton, pow_one]
    ring
  have hprod_le : ∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ)) ≤ Cm * (Real.log Z / Real.log (q : ℝ)) ^ κ := by
    have hSeq : S = (Finset.Ioc ⌊(q : ℝ)⌋₊ ⌊Z⌋₊).filter Nat.Prime := by
      dsimp only [S]; rw [Nat.floor_natCast]
    rw [hSeq]
    exact hMp (q : ℝ) Z hq2 hqZ
  have hprod_nn : 0 ≤ ∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ)) :=
    Finset.prod_nonneg fun r _ => add_nonneg zero_le_one (div_nonneg (mul_nonneg hκ.le (sWeight_nonneg r)) (Nat.cast_nonneg r))
  have hlog_pq : Real.log ((p * q : ℕ) : ℝ) ≤ 2 * Real.log Z := by
    have hp_le_Z : (p : ℝ) ≤ Z := (by exact_mod_cast hpq.le : (p : ℝ) ≤ (q : ℝ)).trans hqZ
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
    linarith [Real.log_le_log (by exact_mod_cast hp.pos) hp_le_Z,
      Real.log_le_log (by exact_mod_cast hq.pos) hqZ]
  have hdiff_le : ∑ A ∈ squarefreeOn S, f A * Real.log (A : ℝ) ≤
      (∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ))) * (4 * κ * (1 + C₁ / Real.log 2) * Real.log Z) := by
    have h1 := sum_squarefreeOn_mul_log_eq hS hf1 hfnn hfmul
    have hrew1 : ∏ r ∈ S, (1 + f r) = ∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ)) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      dsimp only [f]; rw [(hS r hr).primeFactors, Finset.card_singleton, pow_one]; ring
    rw [hrew1] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hprod_nn)
    have hsub : S ⊆ (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrIoc, hrp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.one_le, (Finset.mem_Ioc.mp hrIoc).2⟩, hrp⟩
    calc ∑ r ∈ S, f r * Real.log (r : ℝ)
        ≤ ∑ r ∈ S, (4 * κ) * (Real.log (r : ℝ) / (r : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrp := hS r hr
          dsimp only [f]
          rw [hrp.primeFactors, Finset.card_singleton, pow_one]
          have hs4 := sWeight_prime_le_four hrp
          have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrp.one_le)
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrp.pos
          calc sWeight r * κ / (r : ℝ) * Real.log (r : ℝ)
              ≤ 4 * κ / (r : ℝ) * Real.log (r : ℝ) := by gcongr
            _ = (4 * κ) * (Real.log (r : ℝ) / (r : ℝ)) := by ring
      _ = (4 * κ) * ∑ r ∈ S, Real.log (r : ℝ) / (r : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * κ) * ∑ r ∈ (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime, Real.log (r : ℝ) / (r : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hr).2.one_le)) (Nat.cast_nonneg r)))
            (by positivity)
      _ ≤ (4 * κ) * (Real.log Z + C₁) := mul_le_mul_of_nonneg_left (hM1 Z hZ2) (by positivity)
      _ ≤ (4 * κ) * ((1 + C₁ / Real.log 2) * Real.log Z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : C₁ ≤ (C₁ / Real.log 2) * Real.log Z := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
          linarith
      _ = 4 * κ * (1 + C₁ / Real.log 2) * Real.log Z := by ring
  rw [hprod_eq]
  have hcomb :
      Real.log ((p * q : ℕ) : ℝ) * (∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ))) +
        ∑ A ∈ squarefreeOn S, f A * Real.log (A : ℝ) ≤
      (2 + 4 * κ * (1 + C₁ / Real.log 2)) * Real.log Z * (∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right hlog_pq hprod_nn
    linarith
  calc Real.log ((p * q : ℕ) : ℝ) * (∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ))) +
        ∑ A ∈ squarefreeOn S, f A * Real.log (A : ℝ)
      ≤ (2 + 4 * κ * (1 + C₁ / Real.log 2)) * Real.log Z * (∏ r ∈ S, (1 + κ * sWeight r / (r : ℝ))) := hcomb
    _ ≤ (2 + 4 * κ * (1 + C₁ / Real.log 2)) * Real.log Z * (Cm * (Real.log Z / Real.log (q : ℝ)) ^ κ) := by
        gcongr
    _ = C * Real.log Z * (Real.log Z / Real.log (q : ℝ)) ^ κ := by dsimp only [C]; ring

/-! ### Section 4: Tilted `L²` Plancherel second Cauchy–Schwarz factor -/

/-- Helper: for primes `p < q` and `A ∈ squarefreeOn ((Ioc q ⌊Z⌋₊).filter Nat.Prime)`,
`m = p * q * A` is squarefree with `2 ≤ m.primeFactors.card` and
`m.primeFactors = insert p (insert q A.primeFactors)` (with `p ∉ insert q A.primeFactors` and `q ∉ A.primeFactors`). -/
lemma pqA_props {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {Z : ℝ}
    {A : ℕ} (hA : A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime)) :
    Squarefree (p * q * A) ∧
    2 ≤ (p * q * A).primeFactors.card ∧
    p ∉ insert q A.primeFactors ∧
    q ∉ A.primeFactors ∧
    (p * q * A).primeFactors = insert p (insert q A.primeFactors) := by
  have hS : ∀ r ∈ (Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime, r.Prime :=
    fun r hr => (Finset.mem_filter.mp hr).2
  rcases (mem_squarefreeOn_iff hS).mp hA with ⟨hA0, hAsq, hApf⟩
  have hq_not_A : q ∉ A.primeFactors := by
    intro hmem
    have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hApf q hq (Nat.dvd_of_mem_primeFactors hmem))).1).1
    omega
  have hp_not_A : p ∉ A.primeFactors := by
    intro hmem
    have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hApf p hp (Nat.dvd_of_mem_primeFactors hmem))).1).1
    omega
  have hp_not_qA : p ∉ insert q A.primeFactors := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hpq.ne, hp_not_A⟩
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hcop_pA : Nat.Coprime p A := hp.coprime_iff_not_dvd.mpr fun hdvd =>
    hp_not_A (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hA0⟩)
  have hcop_qA : Nat.Coprime q A := hq.coprime_iff_not_dvd.mpr fun hdvd =>
    hq_not_A (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hA0⟩)
  have hcop_pq_A : Nat.Coprime (p * q) A := hcop_pA.mul_left hcop_qA
  have hsq_pq : Squarefree (p * q) := (Nat.squarefree_mul hcop_pq).mpr ⟨hp.squarefree, hq.squarefree⟩
  have hsq_pqA : Squarefree (p * q * A) := (Nat.squarefree_mul hcop_pq_A).mpr ⟨hsq_pq, hAsq⟩
  have hpf : (p * q * A).primeFactors = insert p (insert q A.primeFactors) := by
    rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hA0,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext r; simp
  have hcard : 2 ≤ (p * q * A).primeFactors.card := by
    rw [hpf, Finset.card_insert_of_notMem hp_not_qA, Finset.card_insert_of_notMem hq_not_A]
    omega
  exact ⟨hsq_pqA, hcard, hp_not_qA, hq_not_A, hpf⟩

/-- Pointwise Fourier-norm-squared bound for `hingeKernel (p * q * A)` and `hingeDeriv (p * q * A)`
combined: for `ξ ≠ 0`,
`‖𝓕 F_m ξ‖² + ‖𝓕 F'_m ξ‖² ≤ M_pq(ξ) * ∏_{r ∈ A.primeFactors} ‖1 - r^(I * (-2π ξ))‖²`,
where `M_pq(ξ)` equals `(1 + 4π²)(log p)² * min(2π|ξ| log q, 2)² / (2π|ξ|)²` on `|ξ| ≤ 1`
and `32 / (2π ξ)²` on `|ξ| > 1`. -/
lemma fourier_norm_sq_fixed_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {Z : ℝ} {A : ℕ} (hA : A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime))
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
    ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2 ≤
      (if |ξ| ≤ 1 then
        (1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 *
          (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)
       else
        32 / (2 * Real.pi * |ξ|) ^ 2) *
      ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 := by
  obtain ⟨hsq, hcard, hp_not, hq_not, hpf⟩ := pqA_props hp hq hpq hA
  have hm1 : 1 < p * q * A := by
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff (fun _ hr => (Finset.mem_filter.mp hr).2)).mp hA).1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    nlinarith
  rw [fourier_hingeKernel hsq hcard hξ, fourier_hingeDeriv hsq hm1 hξ]
  rw [hpf, Finset.prod_insert hp_not, Finset.prod_insert hq_not]
  set P_A : ℝ := ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
  have hP_A_eq : ‖∏ r ∈ A.primeFactors, ((1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)))‖ ^ 2 = P_A := by
    rw [norm_prod, ← Finset.prod_pow]
  have hα_norm : ‖2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I‖ = 2 * Real.pi * |ξ| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  set τ : ℝ := 2 * Real.pi * |ξ|
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  set fp : ℝ := ‖(1 : ℂ) - (p : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖
  set fq : ℝ := ‖(1 : ℂ) - (q : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖
  have hfp_le : fp ≤ min (τ * Real.log (p : ℝ)) 2 := by
    have h := norm_one_sub_cpow_I_le hp.one_le (-2 * Real.pi * ξ)
    have habs : |-2 * Real.pi * ξ| = τ := by
      dsimp only [τ]
      rw [show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, abs_neg, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    rwa [habs] at h
  have hfq_le : fq ≤ min (τ * Real.log (q : ℝ)) 2 := by
    have h := norm_one_sub_cpow_I_le hq.one_le (-2 * Real.pi * ξ)
    have habs : |-2 * Real.pi * ξ| = τ := by
      dsimp only [τ]
      rw [show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, abs_neg, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    rwa [habs] at h
  have hLHS :
      ‖1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) ^ 2 *
        ((1 - (p : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
          ((1 - (q : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
            ∏ x ∈ A.primeFactors, (1 - (x : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ)))))‖ ^ 2 +
      ‖1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
        ((1 - (p : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
          ((1 - (q : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
            ∏ x ∈ A.primeFactors, (1 - (x : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ)))))‖ ^ 2 =
      ((1 + τ ^ 2) / τ ^ 4 * (fp ^ 2 * fq ^ 2)) * P_A := by
    simp only [norm_mul, norm_div, norm_one, norm_pow, hα_norm]
    simp only [mul_pow, hP_A_eq]
    dsimp only [τ, fp, fq]
    field_simp [hτ_pos.ne']
  rw [hLHS]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  split_ifs with hle1
  · have hτ_le : τ ^ 2 ≤ 4 * Real.pi ^ 2 := by
      dsimp only [τ]
      have h1 : |ξ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ξ]
      nlinarith [sq_nonneg Real.pi]
    have hfp2 : fp ^ 2 ≤ τ ^ 2 * Real.log (p : ℝ) ^ 2 := by
      have h1 : fp ≤ τ * Real.log (p : ℝ) := hfp_le.trans (min_le_left _ _)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [mul_pow τ (Real.log (p : ℝ)) 2]
    have hfq2 : fq ^ 2 ≤ min (τ * Real.log (q : ℝ)) 2 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfq_le 2
    calc (1 + τ ^ 2) / τ ^ 4 * (fp ^ 2 * fq ^ 2)
        ≤ (1 + 4 * Real.pi ^ 2) / τ ^ 4 * ((τ ^ 2 * Real.log (p : ℝ) ^ 2) * min (τ * Real.log (q : ℝ)) 2 ^ 2) := by
          gcongr
      _ = (1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 * (min (τ * Real.log (q : ℝ)) 2 ^ 2 / τ ^ 2) := by
          field_simp [hτ_pos.ne']
  · push Not at hle1
    have hτ_ge1 : 1 ≤ τ ^ 2 := by
      dsimp only [τ]
      have h1 : 2 * Real.pi * |ξ| ≥ 1 := by nlinarith [Real.two_le_pi]
      nlinarith
    have hfp2 : fp ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hfp_le.trans (min_le_right _ _)) 2
      linarith
    have hfq2 : fq ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hfq_le.trans (min_le_right _ _)) 2
      linarith
    calc (1 + τ ^ 2) / τ ^ 4 * (fp ^ 2 * fq ^ 2)
        ≤ (τ ^ 2 + τ ^ 2) / τ ^ 4 * (4 * 4) := by gcongr
      _ = 32 / τ ^ 2 := by field_simp [hτ_pos.ne']; ring

/-- Same pointwise Fourier-norm-squared bound for the translated difference `hingeDiff (p * q * A) H`
and `hingeDiffDeriv (p * q * A) H` (valid for ALL `H ≥ 0` and `ξ ≠ 0`), using `1 + H` in place of `log p`. -/
lemma fourier_norm_sq_diff_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {Z : ℝ} {A : ℕ} (hA : A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime))
    {H : ℝ} (hH : 0 ≤ H) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
    ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2 ≤
      (if |ξ| ≤ 1 then
        4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 *
          (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)
       else
        128 / (2 * Real.pi * |ξ|) ^ 2) *
      ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 := by
  obtain ⟨hsq, hcard, hp_not, hq_not, hpf⟩ := pqA_props hp hq hpq hA
  have hm1 : 1 < p * q * A := by
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff (fun _ hr => (Finset.mem_filter.mp hr).2)).mp hA).1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    nlinarith
  rw [fourier_hingeDiff hsq hcard H hξ, fourier_hingeDiffDeriv hsq hm1 H hξ]
  rw [hpf, Finset.prod_insert hp_not, Finset.prod_insert hq_not]
  set P_A : ℝ := ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
  have hP_A_eq : ‖∏ r ∈ A.primeFactors, ((1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)))‖ ^ 2 = P_A := by
    rw [norm_prod, ← Finset.prod_pow]
  have hα_norm : ‖2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I‖ = 2 * Real.pi * |ξ| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  set τ : ℝ := 2 * Real.pi * |ξ|
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  set fH : ℝ := ‖Complex.exp (((2 * Real.pi * H * ξ : ℝ) : ℂ) * Complex.I) - 1‖
  set fp : ℝ := ‖(1 : ℂ) - (p : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖
  set fq : ℝ := ‖(1 : ℂ) - (q : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖
  have hfH_le : fH ≤ min (τ * H) 2 := by
    have h := norm_exp_I_sub_one_le (2 * Real.pi * H * ξ)
    have habs : |2 * Real.pi * H * ξ| = τ * H := by
      dsimp only [τ]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_nonneg hH]
      ring
    rwa [habs] at h
  have hfp_le2 : fp ≤ 2 := (norm_one_sub_cpow_I_le hp.one_le _).trans (min_le_right _ _)
  have hfq_le : fq ≤ min (τ * Real.log (q : ℝ)) 2 := by
    have h := norm_one_sub_cpow_I_le hq.one_le (-2 * Real.pi * ξ)
    have habs : |-2 * Real.pi * ξ| = τ := by
      dsimp only [τ]
      rw [show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, abs_neg, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    rwa [habs] at h
  have hLHS :
      ‖(Complex.exp (↑(2 * Real.pi * H * ξ) * Complex.I) - 1) *
        (1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) ^ 2) *
        ((1 - (p : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
          ((1 - (q : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
            ∏ x ∈ A.primeFactors, (1 - (x : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ)))))‖ ^ 2 +
      ‖(Complex.exp (↑(2 * Real.pi * H * ξ) * Complex.I) - 1) *
        (1 / (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I)) *
        ((1 - (p : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
          ((1 - (q : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ))) *
            ∏ x ∈ A.primeFactors, (1 - (x : ℂ) ^ (Complex.I * ↑(-2 * Real.pi * ξ)))))‖ ^ 2 =
      ((1 + τ ^ 2) / τ ^ 4 * (fH ^ 2 * fp ^ 2 * fq ^ 2)) * P_A := by
    simp only [norm_mul, norm_div, norm_one, norm_pow, hα_norm]
    simp only [mul_pow, hP_A_eq]
    dsimp only [τ, fH, fp, fq]
    field_simp [hτ_pos.ne']
  rw [hLHS]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  have hfp2 : fp ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfp_le2 2; linarith
  split_ifs with hle1
  · have hτ_le : τ ^ 2 ≤ 4 * Real.pi ^ 2 := by
      dsimp only [τ]
      have h1 : |ξ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ξ]
      nlinarith [sq_nonneg Real.pi]
    have hfH2 : fH ^ 2 ≤ τ ^ 2 * (1 + H) ^ 2 := by
      have h1 : fH ≤ τ * (1 + H) := (hfH_le.trans (min_le_left _ _)).trans (by nlinarith)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [mul_pow τ (1 + H) 2]
    have hfq2 : fq ^ 2 ≤ min (τ * Real.log (q : ℝ)) 2 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfq_le 2
    calc (1 + τ ^ 2) / τ ^ 4 * (fH ^ 2 * fp ^ 2 * fq ^ 2)
        ≤ (1 + 4 * Real.pi ^ 2) / τ ^ 4 * ((τ ^ 2 * (1 + H) ^ 2) * 4 * min (τ * Real.log (q : ℝ)) 2 ^ 2) := by
          gcongr
      _ = 4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 * (min (τ * Real.log (q : ℝ)) 2 ^ 2 / τ ^ 2) := by
          field_simp [hτ_pos.ne']
  · push Not at hle1
    have hτ_ge1 : 1 ≤ τ ^ 2 := by
      dsimp only [τ]
      have h1 : 2 * Real.pi * |ξ| ≥ 1 := by nlinarith [Real.two_le_pi]
      nlinarith
    have hfH2 : fH ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hfH_le.trans (min_le_right _ _)) 2; linarith
    have hfq2 : fq ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hfq_le.trans (min_le_right _ _)) 2; linarith
    calc (1 + τ ^ 2) / τ ^ 4 * (fH ^ 2 * fp ^ 2 * fq ^ 2)
        ≤ (τ ^ 2 + τ ^ 2) / τ ^ 4 * (4 * 4 * 4) := by gcongr
      _ = 128 / τ ^ 2 := by field_simp [hτ_pos.ne']; ring

/-- Helper: any `f : ℝ → ℝ` in `L¹` whose Fourier transform satisfies `‖𝓕 f ξ‖² ≤ M / ξ²` for `|ξ| > 1`
has `MemLp (𝓕 (fun u => (f u : ℂ))) 2 volume`. -/
lemma memLp_two_fourier_of_tail_bound {f : ℝ → ℝ} (hf1 : Integrable f volume) {M : ℝ} (_hM : 0 ≤ M)
    (htail : ∀ ξ : ℝ, 1 < |ξ| → ‖𝓕 (fun u => (f u : ℂ)) ξ‖ ^ 2 ≤ M / ξ ^ 2) :
    MemLp (𝓕 (fun u => (f u : ℂ))) 2 volume := by
  set fC : ℝ → ℂ := fun u => (f u : ℂ)
  have hfC1 : Integrable fC volume := hf1.ofReal
  have hcont : Continuous (𝓕 fC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfC1
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  -- Split `ℝ = Icc (-1) 1 ∪ {|ξ| > 1}`.
  have hlow : IntegrableOn (fun ξ : ℝ => ‖𝓕 fC ξ‖ ^ 2) (Set.Icc (-1 : ℝ) 1) volume :=
    (hcont.norm.pow 2).continuousOn.integrableOn_Icc
  have hset_eq : {ξ : ℝ | 1 < |ξ|} = Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith); exact Or.inl h; exact Or.inr (by linarith)]
  have hint_sq_Ioi : IntegrableOn (fun ξ : ℝ => 1 / ξ ^ 2) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).congr_fun ?_ measurableSet_Ioi
    intro ξ hξ
    dsimp only
    have hpos : 0 < ξ := lt_trans zero_lt_one (Set.mem_Ioi.mp hξ)
    rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
  have hint_sq_Iio : IntegrableOn (fun ξ : ℝ => 1 / ξ ^ 2) (Set.Iio (-1 : ℝ)) volume := by
    have hcomp : IntegrableOn (fun ξ : ℝ => 1 / (-ξ) ^ 2) (Set.Ioi (1 : ℝ)) volume := by
      simpa using hint_sq_Ioi
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun ξ : ℝ => -ξ) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    have heq := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun ξ : ℝ => 1 / ξ ^ 2) (s := Set.Iio (-1 : ℝ))
    rw [hpre] at heq
    exact heq.mp hcomp
  have hhigh : IntegrableOn (fun ξ : ℝ => ‖𝓕 fC ξ‖ ^ 2) {ξ : ℝ | 1 < |ξ|} volume := by
    have hmaj : IntegrableOn (fun ξ : ℝ => M * (1 / ξ ^ 2)) {ξ : ℝ | 1 < |ξ|} volume := by
      rw [hset_eq]; exact (hint_sq_Ioi.union hint_sq_Iio).const_mul M
    refine hmaj.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio)]
    filter_upwards with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one_div]
    exact htail ξ hξ
  have hunion : Set.Icc (-1 : ℝ) 1 ∪ {ξ : ℝ | 1 < |ξ|} = Set.univ := by
    ext ξ
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : |ξ| ≤ 1
    · left; exact abs_le.mp h
    · right; exact not_le.mp h
  rw [← integrableOn_univ, ← hunion]
  exact hlow.union hhigh

/-- Unified tilted `L²` Plancherel bound (covers both fixed hinge `isDiff = false` and translated
difference `isDiff = true` via the exact same Euler-product swap). -/
lemma tilted_l2_sum_fixed {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℕ, p.Prime → q.Prime → p < q → ∀ Z : ℝ, (q : ℝ) ≤ Z →
      ∑ A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime),
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          ((∫ u, hingeKernel (p * q * A) u ^ 2) + (∫ t, hingeDeriv (p * q * A) t ^ 2)) ≤
      C * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) *
        (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEuler⟩ := euler_product_fourier_bound hκ
  obtain ⟨C_tail, hC_tail, htail_int, htail_le⟩ := integrable_high_freq_tail C₂ hC₂.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B_low : ℝ := (1 + 4 * Real.pi ^ 2) * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ * (4 / Real.pi)
  let B_high : ℝ := (32 / (4 * Real.pi ^ 2)) * C_tail / (Real.log 2) ^ 3
  let C : ℝ := C₁ * (B_low + B_high)
  have hlogpi_pos : 0 < 1 + Real.log (2 + 2 * Real.pi) := by
    linarith [Real.log_nonneg (by linarith [Real.pi_pos] : (1 : ℝ) ≤ 2 + 2 * Real.pi)]
  refine ⟨C, by dsimp only [C, B_low, B_high]; positivity, fun p q hp hq hpq Z hqZ => ?_⟩
  set S := (Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime
  have hS : ∀ r ∈ S, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hq2
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlog2 hlogq_ge
  -- For each `A ∈ squarefreeOn S`, apply `plancherel_l1_l2` to `hingeKernel` and `hingeDeriv`!
  have hplanch : ∀ A ∈ squarefreeOn S,
      (∫ u, hingeKernel (p * q * A) u ^ 2) + (∫ t, hingeDeriv (p * q * A) t ^ 2) =
      ∫ ξ, (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
            ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2) := by
    intro A hA
    obtain ⟨hsq, hcard, _, _, _⟩ := pqA_props hp hq hpq hA
    have hm1 : 1 < p * q * A := by
      have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
      have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      nlinarith
    let MA : ℝ := (32 / (4 * Real.pi ^ 2)) * (4 : ℝ) ^ A.primeFactors.card
    have htail_both : ∀ ξ : ℝ, 1 < |ξ| →
        ‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
        ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2 ≤ MA / ξ ^ 2 := by
      intro ξ hξ
      have hξ0 : ξ ≠ 0 := by intro h; subst h; simp at hξ; linarith
      have hb := fourier_norm_sq_fixed_bound hp hq hpq hA hξ0
      rw [ite_eq_right (not_le.mpr hξ)] at hb
      have hprod4 : ∏ r ∈ A.primeFactors,
          ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 ≤ (4 : ℝ) ^ A.primeFactors.card := by
        calc ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
            ≤ ∏ _r ∈ A.primeFactors, (4 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun r hr => ?_
              have hrp := Nat.prime_of_mem_primeFactors hr
              have h2 := (norm_one_sub_cpow_I_le hrp.one_le (-2 * Real.pi * ξ)).trans (min_le_right _ _)
              have := pow_le_pow_left₀ (norm_nonneg _) h2 2; linarith
          _ = (4 : ℝ) ^ A.primeFactors.card := by simp
      refine hb.trans ?_
      calc (32 / (2 * Real.pi * |ξ|) ^ 2) *
              ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
          ≤ (32 / (2 * Real.pi * |ξ|) ^ 2) * (4 : ℝ) ^ A.primeFactors.card := by gcongr
        _ = MA / ξ ^ 2 := by dsimp only [MA]; rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hξ0]; ring
    have hF1 : MemLp (𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ))) 2 volume :=
      memLp_two_fourier_of_tail_bound (hingeKernel_integrable hsq hcard) (by dsimp only [MA]; positivity)
        (fun ξ hξ => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (htail_both ξ hξ))
    have hF2 : MemLp (𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ))) 2 volume :=
      memLp_two_fourier_of_tail_bound (hingeDeriv_integrable hm1) (by dsimp only [MA]; positivity)
        (fun ξ hξ => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (htail_both ξ hξ))
    rw [plancherel_l1_l2 (hingeKernel_integrable hsq hcard) (hingeKernel_memLp_two hsq hcard) hF1,
        plancherel_l1_l2 (hingeDeriv_integrable hm1) (hingeDeriv_memLp_two hm1) hF2]
    rw [← integral_add
      ((memLp_two_iff_integrable_sq_norm hF1.aestronglyMeasurable).mp hF1)
      ((memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).mp hF2)]
  -- Swap finite sum over `A` inside `∫ ξ`!
  have hsum_int : ∀ A ∈ squarefreeOn S,
      Integrable (fun ξ => (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
        (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
         ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2)) volume := by
    intro A hA
    obtain ⟨hsq, hcard, _, _, _⟩ := pqA_props hp hq hpq hA
    have hm1 : 1 < p * q * A := by
      have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
      have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      nlinarith
    let MA : ℝ := (32 / (4 * Real.pi ^ 2)) * (4 : ℝ) ^ A.primeFactors.card
    have htail_both : ∀ ξ : ℝ, 1 < |ξ| →
        ‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
        ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2 ≤ MA / ξ ^ 2 := by
      intro ξ hξ
      have hξ0 : ξ ≠ 0 := by intro h; subst h; simp at hξ; linarith
      have hb := fourier_norm_sq_fixed_bound hp hq hpq hA hξ0
      rw [ite_eq_right (not_le.mpr hξ)] at hb
      have hprod4 : ∏ r ∈ A.primeFactors,
          ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 ≤ (4 : ℝ) ^ A.primeFactors.card := by
        calc ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
            ≤ ∏ _r ∈ A.primeFactors, (4 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun r hr => ?_
              have hrp := Nat.prime_of_mem_primeFactors hr
              have h2 := (norm_one_sub_cpow_I_le hrp.one_le (-2 * Real.pi * ξ)).trans (min_le_right _ _)
              have := pow_le_pow_left₀ (norm_nonneg _) h2 2; linarith
          _ = (4 : ℝ) ^ A.primeFactors.card := by simp
      refine hb.trans ?_
      calc (32 / (2 * Real.pi * |ξ|) ^ 2) *
              ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
          ≤ (32 / (2 * Real.pi * |ξ|) ^ 2) * (4 : ℝ) ^ A.primeFactors.card := by gcongr
        _ = MA / ξ ^ 2 := by dsimp only [MA]; rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hξ0]; ring
    have hF1 := memLp_two_fourier_of_tail_bound (hingeKernel_integrable hsq hcard) (by dsimp only [MA]; positivity)
      (fun ξ hξ => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (htail_both ξ hξ))
    have hF2 := memLp_two_fourier_of_tail_bound (hingeDeriv_integrable hm1) (by dsimp only [MA]; positivity)
      (fun ξ hξ => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (htail_both ξ hξ))
    exact (((memLp_two_iff_integrable_sq_norm hF1.aestronglyMeasurable).mp hF1).add
      ((memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).mp hF2)).const_mul _
  have hrew :
      ∑ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          ((∫ u, hingeKernel (p * q * A) u ^ 2) + (∫ t, hingeDeriv (p * q * A) t ^ 2)) =
      ∫ ξ, ∑ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
           ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2) := by
    have h1 : ∀ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          ((∫ u, hingeKernel (p * q * A) u ^ 2) + (∫ t, hingeDeriv (p * q * A) t ^ 2)) =
        ∫ ξ, (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
           ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2) := by
      intro A hA; rw [hplanch A hA, integral_const_mul]
    rw [Finset.sum_congr rfl h1, integral_finsetSum _ hsum_int]
  rw [hrew]
  -- Pointwise Euler product bound inside `∫ ξ` for every `ξ ≠ 0`!
  let M_maj : ℝ → ℝ := fun ξ =>
    C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
      (if |ξ| ≤ 1 then
        (1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ *
          (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)
       else
        (32 / (4 * Real.pi ^ 2)) * ((1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂))
  have hpt_ae : ∀ᵐ ξ ∂volume,
      ∑ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
           ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2) ≤ M_maj ξ := by
    have hne0 : ∀ᵐ (ξ : ℝ) ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne0] with ξ hξ
    -- Bound each term by `fourier_norm_sq_fixed_bound`, factor out `M_pq(ξ)`, then evaluate the Euler product!
    let M_pq : ℝ :=
      if |ξ| ≤ 1 then
        (1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 *
          (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)
      else 32 / (2 * Real.pi * |ξ|) ^ 2
    have hM_pq_nn : 0 ≤ M_pq := by dsimp only [M_pq]; split_ifs <;> positivity
    have hsum1 :
        ∑ A ∈ squarefreeOn S,
          (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
            (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
             ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2) ≤
        M_pq * ∑ A ∈ squarefreeOn S,
          (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
            ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have hb := fourier_norm_sq_fixed_bound hp hq hpq hA hξ
      have hw : 0 ≤ sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ) := by
        exact div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A)
      calc (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
              (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
               ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2)
          ≤ (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
              (M_pq * ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb hw
        _ = M_pq * ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
              ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2) := by ring
    -- Evaluate the squarefree sum via `sum_squarefreeOn_eq_prod`!
    let g : ℕ → ℝ := fun A =>
      (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
        ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
    have hg1 : g 1 = 1 := by simp [g, sWeight_one]
    have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
      intro a b hcop
      by_cases ha : a = 0
      · subst ha; simp [g, sWeight_zero]
      · by_cases hb : b = 0
        · subst hb; simp [g, sWeight_zero]
        · have hdisj : Disjoint a.primeFactors b.primeFactors := by
            rw [Finset.disjoint_left]
            intro r hra hrb
            have hrp := Nat.prime_of_mem_primeFactors hra
            have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hra) (Nat.dvd_of_mem_primeFactors hrb)
            rw [hcop.gcd_eq_one] at hdvd
            exact hrp.not_dvd_one hdvd
          dsimp only [g]
          rw [sWeight_mul_of_coprime hcop, Nat.primeFactors_mul ha hb,
            Finset.card_union_of_disjoint hdisj, pow_add, Finset.prod_union hdisj, Nat.cast_mul]
          ring
    have heuler_eq : ∑ A ∈ squarefreeOn S, g A =
        ∏ r ∈ (Finset.Ioc ⌊(q : ℝ)⌋₊ ⌊Z⌋₊).filter Nat.Prime,
          (1 + sWeight r * ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 / (κ * (r : ℝ))) := by
      rw [sum_squarefreeOn_eq_prod hS hg1 hgmul]
      have hSeq : S = (Finset.Ioc ⌊(q : ℝ)⌋₊ ⌊Z⌋₊).filter Nat.Prime := by
        dsimp only [S]; rw [Nat.floor_natCast]
      rw [hSeq]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrp := (Finset.mem_filter.mp hr).2
      dsimp only [g]
      rw [hrp.primeFactors, Finset.card_singleton, pow_one, Finset.prod_singleton]
      field_simp [hκ.ne', (by exact_mod_cast hrp.ne_zero : (r : ℝ) ≠ 0)]
    have heuler_le : ∑ A ∈ squarefreeOn S, g A ≤
        C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ := by
      rw [heuler_eq]
      have h := hEuler (q : ℝ) Z hq2 hqZ (-2 * Real.pi * ξ)
      have habs : |-2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
        rw [show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, abs_neg, abs_mul, abs_mul,
          abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      rwa [habs] at h
    refine hsum1.trans ?_
    have h2 : M_pq * ∑ A ∈ squarefreeOn S, g A ≤
        M_pq * (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂) :=
      mul_le_mul_of_nonneg_left heuler_le hM_pq_nn
    refine h2.trans ?_
    dsimp only [M_maj, M_pq]
    split_ifs with hle1
    · have hlog_le : (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ ≤ (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ := by
        refine Real.rpow_le_rpow ?_ ?_ hC₂.le
        · linarith [Real.log_nonneg (by nlinarith [Real.pi_pos, abs_nonneg ξ] : (1 : ℝ) ≤ 2 + 2 * Real.pi * |ξ|)]
        · have h1 : 2 + 2 * Real.pi * |ξ| ≤ 2 + 2 * Real.pi := by nlinarith [Real.pi_pos]
          linarith [Real.log_le_log (by positivity) h1]
      have hnn : 0 ≤ C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
          ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 *
            (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)) := by
        have : 0 ≤ Real.log Z / Real.log (q : ℝ) := div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le
        positivity
      calc (1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 *
              (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2) *
              (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂)
          = (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
              ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 *
                (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2))) *
              (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ := by ring
        _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
              ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 *
                (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2))) *
              (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ := mul_le_mul_of_nonneg_left hlog_le hnn
        _ = C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
              ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ *
                (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)) := by ring
    · have hrew_sq : 32 / (2 * Real.pi * |ξ|) ^ 2 = (32 / (4 * Real.pi ^ 2)) * (1 / ξ ^ 2) := by
        rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hξ]; ring
      rw [hrew_sq]; ring_nf; exact le_rfl
  -- Integrate `M_maj` by splitting `ℝ = Icc (-1) 1 ∪ {|ξ| > 1}`!
  obtain ⟨hlow_int, hlow_le⟩ := integral_low_freq_bound hlogq_pos
  have hmaj_low : IntegrableOn M_maj (Set.Icc (-1 : ℝ) 1) volume := by
    have heq : Set.EqOn M_maj (fun ξ =>
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
          ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂)) *
        (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)) (Set.Icc (-1 : ℝ) 1) := by
      intro ξ hξ
      dsimp only [M_maj]
      rw [ite_eq_left (abs_le.mpr hξ)]; ring
    exact IntegrableOn.congr_fun (hlow_int.const_mul _) heq.symm measurableSet_Icc
  have hset_eq : {ξ : ℝ | 1 < |ξ|} = Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith); exact Or.inl h; exact Or.inr (by linarith)]
  have hmaj_high : IntegrableOn M_maj {ξ : ℝ | 1 < |ξ|} volume := by
    have heq : Set.EqOn M_maj (fun ξ =>
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (32 / (4 * Real.pi ^ 2))) *
        ((1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂)) {ξ : ℝ | 1 < |ξ|} := by
      intro ξ hξ
      dsimp only [M_maj]
      rw [ite_eq_right (not_le.mpr hξ)]; ring
    exact IntegrableOn.congr_fun (htail_int.const_mul _) heq.symm (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio)
  have hmaj_int : Integrable M_maj volume := by
    have hunion : Set.Icc (-1 : ℝ) 1 ∪ {ξ : ℝ | 1 < |ξ|} = Set.univ := by
      ext ξ; simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases h : |ξ| ≤ 1
      · left; exact abs_le.mp h
      · right; exact not_le.mp h
    rw [← integrableOn_univ, ← hunion]
    exact hmaj_low.union hmaj_high
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) {ξ : ℝ | 1 < |ξ|} := by
    rw [Set.disjoint_left]; intro ξ h1 h2; exact (not_lt.mpr (abs_le.mpr h1)) h2
  have hunion : Set.Icc (-1 : ℝ) 1 ∪ {ξ : ℝ | 1 < |ξ|} = Set.univ := by
    ext ξ; simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : |ξ| ≤ 1
    · left; exact abs_le.mp h
    · right; exact not_le.mp h
  have hM_split : ∫ ξ, M_maj ξ = (∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ) + ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio) hmaj_low hmaj_high]
  have hlow_eval : ∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ ≤
      C₁ * B_low * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
    have hcongr : ∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ =
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
          ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂)) *
        ∫ ξ in Set.Icc (-1 : ℝ) 1, min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ => ?_
      dsimp only [M_maj]; rw [ite_eq_left (abs_le.mpr hξ)]; ring
    rw [hcongr]
    have hRnn : 0 ≤ Real.log Z / Real.log (q : ℝ) := div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le
    have hpref_nn : 0 ≤ C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
        ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂) := by
      have : 0 ≤ 1 + Real.log (2 + 2 * Real.pi) := by linarith [Real.log_nonneg (by linarith [Real.pi_pos] : (1 : ℝ) ≤ 2 + 2 * Real.pi)]
      positivity
    calc _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
              ((1 + 4 * Real.pi ^ 2) * Real.log (p : ℝ) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂)) *
              ((4 / Real.pi) * Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left hlow_le hpref_nn
      _ = C₁ * B_low * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
          dsimp only [B_low]; ring
  have hhigh_eval : ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ ≤
      C₁ * B_high * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
    have hcongr : ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ =
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (32 / (4 * Real.pi ^ 2))) *
        ∫ ξ in {ξ : ℝ | 1 < |ξ|}, (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio) fun ξ hξ => ?_
      dsimp only [M_maj]; rw [ite_eq_right (not_le.mpr hξ)]; ring
    rw [hcongr]
    have hRnn : 0 ≤ Real.log Z / Real.log (q : ℝ) := div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le
    have hlog3 : (Real.log 2) ^ 3 ≤ Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) := by
      have hp2 : (Real.log 2) ^ 2 ≤ Real.log (p : ℝ) ^ 2 := pow_le_pow_left₀ hlog2.le hlogp_ge 2
      have h1 : (Real.log 2) ^ 3 = (Real.log 2) ^ 2 * Real.log 2 := by ring
      rw [h1]
      exact mul_le_mul hp2 hlogq_ge hlog2.le (sq_nonneg _)
    have h1_le : 1 ≤ Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) / (Real.log 2) ^ 3 :=
      (one_le_div (pow_pos hlog2 3)).mpr hlog3
    calc _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (32 / (4 * Real.pi ^ 2))) * C_tail := by
            gcongr
      _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (32 / (4 * Real.pi ^ 2))) * C_tail *
            (Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) / (Real.log 2) ^ 3) :=
            le_mul_of_one_le_right (by positivity) h1_le
      _ = C₁ * B_high * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
          dsimp only [B_high]; ring
  calc ∫ ξ, ∑ A ∈ squarefreeOn S,
          (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
            (‖𝓕 (fun u : ℝ => (hingeKernel (p * q * A) u : ℂ)) ξ‖ ^ 2 +
             ‖𝓕 (fun u : ℝ => (hingeDeriv (p * q * A) u : ℂ)) ξ‖ ^ 2)
      ≤ ∫ ξ, M_maj ξ := integral_mono_ae (integrable_finsetSum _ hsum_int) hmaj_int hpt_ae
    _ = (∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ) + ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ := hM_split
    _ ≤ C₁ * B_low * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) +
        C₁ * B_high * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) :=
        add_le_add hlow_eval hhigh_eval
    _ = C * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
        dsimp only [C]; ring

/-- Tilted `L²` Plancherel bound for the translated difference `hingeDiff` / `hingeDiffDeriv`
(for any `H ≥ 0`). -/
lemma tilted_l2_sum_diff {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℕ, p.Prime → q.Prime → p < q → ∀ Z H : ℝ, (q : ℝ) ≤ Z → 0 ≤ H →
      ∑ A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime),
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          ((∫ u, hingeDiff (p * q * A) H u ^ 2) + (∫ t, hingeDiffDeriv (p * q * A) H t ^ 2)) ≤
      C * (1 + H) ^ 2 * Real.log (q : ℝ) *
        (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEuler⟩ := euler_product_fourier_bound hκ
  obtain ⟨C_tail, hC_tail, htail_int, htail_le⟩ := integrable_high_freq_tail C₂ hC₂.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B_low : ℝ := 4 * (1 + 4 * Real.pi ^ 2) * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ * (4 / Real.pi)
  let B_high : ℝ := (128 / (4 * Real.pi ^ 2)) * C_tail / Real.log 2
  let C : ℝ := C₁ * (B_low + B_high)
  have hlogpi_pos : 0 < 1 + Real.log (2 + 2 * Real.pi) := by
    linarith [Real.log_nonneg (by linarith [Real.pi_pos] : (1 : ℝ) ≤ 2 + 2 * Real.pi)]
  refine ⟨C, by dsimp only [C, B_low, B_high]; positivity, fun p q hp hq hpq Z H hqZ hH => ?_⟩
  set S := (Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime
  have hS : ∀ r ∈ S, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hq2
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlog2 hlogq_ge
  have hplanch : ∀ A ∈ squarefreeOn S,
      (∫ u, hingeDiff (p * q * A) H u ^ 2) + (∫ t, hingeDiffDeriv (p * q * A) H t ^ 2) =
      ∫ ξ, (‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
            ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2) := by
    intro A hA
    obtain ⟨hsq, hcard, _, _, _⟩ := pqA_props hp hq hpq hA
    have hm1 : 1 < p * q * A := by
      have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
      have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      nlinarith
    let MA : ℝ := (128 / (4 * Real.pi ^ 2)) * (4 : ℝ) ^ A.primeFactors.card
    have htail_both : ∀ ξ : ℝ, 1 < |ξ| →
        ‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
        ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2 ≤ MA / ξ ^ 2 := by
      intro ξ hξ
      have hξ0 : ξ ≠ 0 := by intro h; subst h; simp at hξ; linarith
      have hb := fourier_norm_sq_diff_bound hp hq hpq hA hH hξ0
      rw [ite_eq_right (not_le.mpr hξ)] at hb
      have hprod4 : ∏ r ∈ A.primeFactors,
          ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 ≤ (4 : ℝ) ^ A.primeFactors.card := by
        calc ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
            ≤ ∏ _r ∈ A.primeFactors, (4 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun r hr => ?_
              have hrp := Nat.prime_of_mem_primeFactors hr
              have h2 := (norm_one_sub_cpow_I_le hrp.one_le (-2 * Real.pi * ξ)).trans (min_le_right _ _)
              have := pow_le_pow_left₀ (norm_nonneg _) h2 2; linarith
          _ = (4 : ℝ) ^ A.primeFactors.card := by simp
      refine hb.trans ?_
      calc (128 / (2 * Real.pi * |ξ|) ^ 2) *
              ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
          ≤ (128 / (2 * Real.pi * |ξ|) ^ 2) * (4 : ℝ) ^ A.primeFactors.card := by gcongr
        _ = MA / ξ ^ 2 := by dsimp only [MA]; rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hξ0]; ring
    have hF1 : MemLp (𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ))) 2 volume :=
      memLp_two_fourier_of_tail_bound (hingeDiff_integrable hsq hcard H) (by dsimp only [MA]; positivity)
        (fun ξ hξ => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (htail_both ξ hξ))
    have hF2 : MemLp (𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ))) 2 volume :=
      memLp_two_fourier_of_tail_bound (hingeDiffDeriv_integrable hm1 H) (by dsimp only [MA]; positivity)
        (fun ξ hξ => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (htail_both ξ hξ))
    rw [plancherel_l1_l2 (hingeDiff_integrable hsq hcard H) (hingeDiff_memLp_two hsq hcard H) hF1,
        plancherel_l1_l2 (hingeDiffDeriv_integrable hm1 H) (hingeDiffDeriv_memLp_two hm1 H) hF2]
    rw [← integral_add
      ((memLp_two_iff_integrable_sq_norm hF1.aestronglyMeasurable).mp hF1)
      ((memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).mp hF2)]
  have hsum_int : ∀ A ∈ squarefreeOn S,
      Integrable (fun ξ => (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
        (‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
         ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2)) volume := by
    intro A hA
    obtain ⟨hsq, hcard, _, _, _⟩ := pqA_props hp hq hpq hA
    have hm1 : 1 < p * q * A := by
      have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
      have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      nlinarith
    let MA : ℝ := (128 / (4 * Real.pi ^ 2)) * (4 : ℝ) ^ A.primeFactors.card
    have htail_both : ∀ ξ : ℝ, 1 < |ξ| →
        ‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
        ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2 ≤ MA / ξ ^ 2 := by
      intro ξ hξ
      have hξ0 : ξ ≠ 0 := by intro h; subst h; simp at hξ; linarith
      have hb := fourier_norm_sq_diff_bound hp hq hpq hA hH hξ0
      rw [ite_eq_right (not_le.mpr hξ)] at hb
      have hprod4 : ∏ r ∈ A.primeFactors,
          ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 ≤ (4 : ℝ) ^ A.primeFactors.card := by
        calc ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
            ≤ ∏ _r ∈ A.primeFactors, (4 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun r hr => ?_
              have hrp := Nat.prime_of_mem_primeFactors hr
              have h2 := (norm_one_sub_cpow_I_le hrp.one_le (-2 * Real.pi * ξ)).trans (min_le_right _ _)
              have := pow_le_pow_left₀ (norm_nonneg _) h2 2; linarith
          _ = (4 : ℝ) ^ A.primeFactors.card := by simp
      refine hb.trans ?_
      calc (128 / (2 * Real.pi * |ξ|) ^ 2) *
              ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
          ≤ (128 / (2 * Real.pi * |ξ|) ^ 2) * (4 : ℝ) ^ A.primeFactors.card := by gcongr
        _ = MA / ξ ^ 2 := by dsimp only [MA]; rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hξ0]; ring
    have hF1 := memLp_two_fourier_of_tail_bound (hingeDiff_integrable hsq hcard H) (by dsimp only [MA]; positivity)
      (fun ξ hξ => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (htail_both ξ hξ))
    have hF2 := memLp_two_fourier_of_tail_bound (hingeDiffDeriv_integrable hm1 H) (by dsimp only [MA]; positivity)
      (fun ξ hξ => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (htail_both ξ hξ))
    exact (((memLp_two_iff_integrable_sq_norm hF1.aestronglyMeasurable).mp hF1).add
      ((memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).mp hF2)).const_mul _
  have hrew :
      ∑ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          ((∫ u, hingeDiff (p * q * A) H u ^ 2) + (∫ t, hingeDiffDeriv (p * q * A) H t ^ 2)) =
      ∫ ξ, ∑ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          (‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
           ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2) := by
    have h1 : ∀ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          ((∫ u, hingeDiff (p * q * A) H u ^ 2) + (∫ t, hingeDiffDeriv (p * q * A) H t ^ 2)) =
        ∫ ξ, (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          (‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
           ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2) := by
      intro A hA; rw [hplanch A hA, integral_const_mul]
    rw [Finset.sum_congr rfl h1, integral_finsetSum _ hsum_int]
  rw [hrew]
  let M_maj : ℝ → ℝ := fun ξ =>
    C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
      (if |ξ| ≤ 1 then
        4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ *
          (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)
       else
        (128 / (4 * Real.pi ^ 2)) * ((1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂))
  have hpt_ae : ∀ᵐ ξ ∂volume,
      ∑ A ∈ squarefreeOn S,
        (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
          (‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
           ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2) ≤ M_maj ξ := by
    have hne0 : ∀ᵐ (ξ : ℝ) ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne0] with ξ hξ
    let M_pq : ℝ :=
      if |ξ| ≤ 1 then
        4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 *
          (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)
      else 128 / (2 * Real.pi * |ξ|) ^ 2
    have hM_pq_nn : 0 ≤ M_pq := by dsimp only [M_pq]; split_ifs <;> positivity
    let g : ℕ → ℝ := fun A =>
      (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
        ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2
    have hsum1 :
        ∑ A ∈ squarefreeOn S,
          (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
            (‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
             ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2) ≤
        M_pq * ∑ A ∈ squarefreeOn S, g A := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have hb := fourier_norm_sq_diff_bound hp hq hpq hA hH hξ
      have hw : 0 ≤ sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ) :=
        div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A)
      calc _ ≤ (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
              (M_pq * ∏ r ∈ A.primeFactors, ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb hw
        _ = M_pq * g A := by dsimp only [g]; ring
    have hg1 : g 1 = 1 := by simp [g, sWeight_one]
    have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
      intro a b hcop
      by_cases ha : a = 0
      · subst ha; simp [g, sWeight_zero]
      · by_cases hb : b = 0
        · subst hb; simp [g, sWeight_zero]
        · have hdisj : Disjoint a.primeFactors b.primeFactors := by
            rw [Finset.disjoint_left]; intro r hra hrb
            have hrp := Nat.prime_of_mem_primeFactors hra
            have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hra) (Nat.dvd_of_mem_primeFactors hrb)
            rw [hcop.gcd_eq_one] at hdvd; exact hrp.not_dvd_one hdvd
          dsimp only [g]
          rw [sWeight_mul_of_coprime hcop, Nat.primeFactors_mul ha hb,
            Finset.card_union_of_disjoint hdisj, pow_add, Finset.prod_union hdisj, Nat.cast_mul]; ring
    have heuler_le : ∑ A ∈ squarefreeOn S, g A ≤
        C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ := by
      have heq : ∑ A ∈ squarefreeOn S, g A =
          ∏ r ∈ (Finset.Ioc ⌊(q : ℝ)⌋₊ ⌊Z⌋₊).filter Nat.Prime,
            (1 + sWeight r * ‖(1 : ℂ) - (r : ℂ) ^ (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ))‖ ^ 2 / (κ * (r : ℝ))) := by
        rw [sum_squarefreeOn_eq_prod hS hg1 hgmul]
        have hSeq : S = (Finset.Ioc ⌊(q : ℝ)⌋₊ ⌊Z⌋₊).filter Nat.Prime := by dsimp only [S]; rw [Nat.floor_natCast]
        rw [hSeq]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrp := (Finset.mem_filter.mp hr).2
        dsimp only [g]; rw [hrp.primeFactors, Finset.card_singleton, pow_one, Finset.prod_singleton]
        field_simp [hκ.ne', (by exact_mod_cast hrp.ne_zero : (r : ℝ) ≠ 0)]
      rw [heq]
      have h := hEuler (q : ℝ) Z hq2 hqZ (-2 * Real.pi * ξ)
      have habs : |-2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
        rw [show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, abs_neg, abs_mul, abs_mul,
          abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      rwa [habs] at h
    refine hsum1.trans ((mul_le_mul_of_nonneg_left heuler_le hM_pq_nn).trans ?_)
    dsimp only [M_maj, M_pq]
    split_ifs with hle1
    · have hlog_le : (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ ≤ (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ := by
        refine Real.rpow_le_rpow ?_ ?_ hC₂.le
        · linarith [Real.log_nonneg (by nlinarith [Real.pi_pos, abs_nonneg ξ] : (1 : ℝ) ≤ 2 + 2 * Real.pi * |ξ|)]
        · linarith [Real.log_le_log (by positivity) (by nlinarith [Real.pi_pos] : 2 + 2 * Real.pi * |ξ| ≤ 2 + 2 * Real.pi)]
      have hnn : 0 ≤ C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
          (4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 *
            (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)) := by
        have : 0 ≤ Real.log Z / Real.log (q : ℝ) := div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le
        positivity
      calc _ = (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
              (4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 *
                (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2))) *
              (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ := by ring
        _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
              (4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 *
                (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2))) *
              (1 + Real.log (2 + 2 * Real.pi)) ^ C₂ := mul_le_mul_of_nonneg_left hlog_le hnn
        _ = _ := by ring
    · have hrew_sq : 128 / (2 * Real.pi * |ξ|) ^ 2 = (128 / (4 * Real.pi ^ 2)) * (1 / ξ ^ 2) := by
        rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hξ]; ring
      rw [hrew_sq]; ring_nf; exact le_rfl
  obtain ⟨hlow_int, hlow_le⟩ := integral_low_freq_bound hlogq_pos
  have hset_eq : {ξ : ℝ | 1 < |ξ|} = Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith); exact Or.inl h; exact Or.inr (by linarith)]
  have hmaj_low : IntegrableOn M_maj (Set.Icc (-1 : ℝ) 1) volume := by
    have heq : Set.EqOn M_maj (fun ξ =>
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
          (4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂)) *
        (min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2)) (Set.Icc (-1 : ℝ) 1) := by
      intro ξ hξ; dsimp only [M_maj]; rw [ite_eq_left (abs_le.mpr hξ)]; ring
    exact IntegrableOn.congr_fun (hlow_int.const_mul _) heq.symm measurableSet_Icc
  have hmaj_high : IntegrableOn M_maj {ξ : ℝ | 1 < |ξ|} volume := by
    have heq : Set.EqOn M_maj (fun ξ =>
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (128 / (4 * Real.pi ^ 2))) *
        ((1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂)) {ξ : ℝ | 1 < |ξ|} := by
      intro ξ hξ; dsimp only [M_maj]; rw [ite_eq_right (not_le.mpr hξ)]; ring
    exact IntegrableOn.congr_fun (htail_int.const_mul _) heq.symm (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio)
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) {ξ : ℝ | 1 < |ξ|} := by
    rw [Set.disjoint_left]; intro ξ h1 h2; exact (not_lt.mpr (abs_le.mpr h1)) h2
  have hunion : Set.Icc (-1 : ℝ) 1 ∪ {ξ : ℝ | 1 < |ξ|} = Set.univ := by
    ext ξ; simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : |ξ| ≤ 1
    · left; exact abs_le.mp h
    · right; exact not_le.mp h
  have hmaj_int : Integrable M_maj volume := by
    rw [← integrableOn_univ, ← hunion]; exact hmaj_low.union hmaj_high
  have hM_split : ∫ ξ, M_maj ξ = (∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ) + ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio) hmaj_low hmaj_high]
  have hRnn : 0 ≤ Real.log Z / Real.log (q : ℝ) := div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le
  have hlow_eval : ∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ ≤
      C₁ * B_low * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
    have hcongr : ∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ =
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
          (4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂)) *
        ∫ ξ in Set.Icc (-1 : ℝ) 1, min (2 * Real.pi * |ξ| * Real.log (q : ℝ)) 2 ^ 2 / (2 * Real.pi * |ξ|) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ => ?_
      dsimp only [M_maj]; rw [ite_eq_left (abs_le.mpr hξ)]; ring
    rw [hcongr]
    have hpref_nn : 0 ≤ C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
        (4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂) := by
      have : 0 ≤ 1 + Real.log (2 + 2 * Real.pi) := by linarith [Real.log_nonneg (by linarith [Real.pi_pos] : (1 : ℝ) ≤ 2 + 2 * Real.pi)]
      positivity
    calc _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) *
              (4 * (1 + 4 * Real.pi ^ 2) * (1 + H) ^ 2 * (1 + Real.log (2 + 2 * Real.pi)) ^ C₂)) *
              ((4 / Real.pi) * Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left hlow_le hpref_nn
      _ = C₁ * B_low * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
          dsimp only [B_low]; ring
  have hhigh_eval : ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ ≤
      C₁ * B_high * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
    have hcongr : ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ =
        (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (128 / (4 * Real.pi ^ 2))) *
        ∫ ξ in {ξ : ℝ | 1 < |ξ|}, (1 / ξ ^ 2) * (1 + Real.log (2 + 2 * Real.pi * |ξ|)) ^ C₂ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (by rw [hset_eq]; exact measurableSet_Ioi.union measurableSet_Iio) fun ξ hξ => ?_
      dsimp only [M_maj]; rw [ite_eq_right (not_le.mpr hξ)]; ring
    rw [hcongr]
    have h1_le : 1 ≤ (1 + H) ^ 2 * Real.log (q : ℝ) / Real.log 2 := by
      have h1 : 1 ≤ (1 + H) ^ 2 := by nlinarith
      exact (one_le_div hlog2).mpr (by nlinarith)
    calc _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (128 / (4 * Real.pi ^ 2))) * C_tail := by
            gcongr
      _ ≤ (C₁ * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) * (128 / (4 * Real.pi ^ 2))) * C_tail *
            ((1 + H) ^ 2 * Real.log (q : ℝ) / Real.log 2) :=
            le_mul_of_one_le_right (by positivity) h1_le
      _ = C₁ * B_high * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
          dsimp only [B_high]; ring
  calc ∫ ξ, ∑ A ∈ squarefreeOn S,
          (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
            (‖𝓕 (fun u : ℝ => (hingeDiff (p * q * A) H u : ℂ)) ξ‖ ^ 2 +
             ‖𝓕 (fun u : ℝ => (hingeDiffDeriv (p * q * A) H u : ℂ)) ξ‖ ^ 2)
      ≤ ∫ ξ, M_maj ξ := integral_mono_ae (integrable_finsetSum _ hsum_int) hmaj_int hpt_ae
    _ = (∫ ξ in Set.Icc (-1 : ℝ) 1, M_maj ξ) + ∫ ξ in {ξ : ℝ | 1 < |ξ|}, M_maj ξ := hM_split
    _ ≤ C₁ * B_low * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) +
        C₁ * B_high * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) :=
        add_le_add hlow_eval hhigh_eval
    _ = C * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) := by
        dsimp only [C]; ring

/-! ### Section 5: Main tilted Plancherel means at `κ = √2` -/

/-- **Fixed-Hinge Tilted Plancherel Mean:**
There exists an absolute constant `C > 0` such that for all primes `p < q` and real `Z ≥ q`,
`∑_{A ∈ squarefreeOn S} (s(A) / A) (‖F_{pqA}‖₁ + ‖F'_{pqA}‖₁) ≤ C * log p * log q * (log Z / log q)^(1/2 + √2)`. -/
theorem weighted_plancherel_fixed :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℕ, p.Prime → q.Prime → p < q → ∀ Z : ℝ, (q : ℝ) ≤ Z →
      ∑ A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime),
        (sWeight A / (A : ℝ)) *
          ((∫ u, |hingeKernel (p * q * A) u|) + (∫ t, |hingeDeriv (p * q * A) t|)) ≤
      C * Real.log (p : ℝ) * Real.log (q : ℝ) *
        (Real.log Z / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2) := by
  let κ : ℝ := Real.sqrt 2
  have hκ : 0 < κ := Real.sqrt_pos.mpr two_pos
  obtain ⟨C_log, hC_log, hLog⟩ := tilted_log_sum_bound hκ
  obtain ⟨C_l2, hC_l2, hL2⟩ := tilted_l2_sum_fixed hκ
  let C : ℝ := Real.sqrt (2 * C_log * C_l2)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun p q hp hq hpq Z hqZ => ?_⟩
  set S := (Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime
  have hS : ∀ r ∈ S, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  -- For each `A ∈ squarefreeOn S`, apply support Cauchy–Schwarz on `[0, log(p q A)]`:
  -- `(‖F‖₁ + ‖F'‖₁) ≤ √(2 * log(p q A)) * √(‖F‖₂² + ‖F'‖₂²)`.
  have hpt : ∀ A ∈ squarefreeOn S,
      (sWeight A / (A : ℝ)) *
        ((∫ u, |hingeKernel (p * q * A) u|) + (∫ t, |hingeDeriv (p * q * A) t|)) ≤
      Real.sqrt (2 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
      Real.sqrt ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
        ((∫ u, hingeKernel (p * q * A) u ^ 2) + (∫ t, hingeDeriv (p * q * A) t ^ 2))) := by
    intro A hA
    obtain ⟨hsq, hcard, _, _, _⟩ := pqA_props hp hq hpq hA
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have hm1 : 1 < p * q * A := by nlinarith
    have hlogm_nn : 0 ≤ Real.log ((p * q * A : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1.le)
    have h1 := integral_abs_le_sqrt_mul_l2 (a := 0) (b := Real.log ((p * q * A : ℕ) : ℝ)) hlogm_nn
      (fun u hu => by
        rw [Set.mem_Icc, not_and_or] at hu
        rcases hu with h | h
        · exact hingeKernel_eq_zero_of_nonpos _ (le_of_lt (not_le.mp h))
        · exact hingeKernel_eq_zero_of_log_le hsq hcard (le_of_lt (not_le.mp h)))
      (hingeKernel_integrable hsq hcard)
      (by
        have h := (memLp_two_iff_integrable_sq_norm (hingeKernel_memLp_two hsq hcard).aestronglyMeasurable).mp
          (hingeKernel_memLp_two hsq hcard)
        simpa [Complex.norm_real] using h)
    have h2 := integral_abs_le_sqrt_mul_l2 (a := 0) (b := Real.log ((p * q * A : ℕ) : ℝ)) hlogm_nn
      (fun u hu => by
        rw [Set.mem_Icc, not_and_or] at hu
        rcases hu with h | h
        · exact hingeDeriv_eq_zero_of_nonpos _ (le_of_lt (not_le.mp h))
        · exact hingeDeriv_eq_zero_of_log_lt hm1 (not_le.mp h))
      (hingeDeriv_integrable hm1)
      (by
        have h := (memLp_two_iff_integrable_sq_norm (hingeDeriv_memLp_two hm1).aestronglyMeasurable).mp
          (hingeDeriv_memLp_two hm1)
        simpa [Complex.norm_real] using h)
    simp only [sub_zero] at h1 h2
    -- `(√a + √b) ≤ √(2 * (a + b))`!
    set I₁ := ∫ u, hingeKernel (p * q * A) u ^ 2
    set I₂ := ∫ t, hingeDeriv (p * q * A) t ^ 2
    have hI1_nn : 0 ≤ I₁ := integral_nonneg fun _ => sq_nonneg _
    have hI2_nn : 0 ≤ I₂ := integral_nonneg fun _ => sq_nonneg _
    have hsum_sqrt : Real.sqrt I₁ + Real.sqrt I₂ ≤ Real.sqrt (2 * (I₁ + I₂)) := by
      have hsq_le : (Real.sqrt I₁ + Real.sqrt I₂) ^ 2 ≤ 2 * (I₁ + I₂) := by
        have h1 : Real.sqrt I₁ ^ 2 = I₁ := Real.sq_sqrt hI1_nn
        have h2 : Real.sqrt I₂ ^ 2 = I₂ := Real.sq_sqrt hI2_nn
        nlinarith [sq_nonneg (Real.sqrt I₁ - Real.sqrt I₂)]
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_le
    have hκ_cancel : κ ^ A.primeFactors.card * (κ⁻¹) ^ A.primeFactors.card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hκ.ne', one_pow]
    have hw_nn : 0 ≤ sWeight A / (A : ℝ) := div_nonneg (sWeight_nonneg A) (Nat.cast_nonneg A)
    calc (sWeight A / (A : ℝ)) *
            ((∫ u, |hingeKernel (p * q * A) u|) + (∫ t, |hingeDeriv (p * q * A) t|))
        ≤ (sWeight A / (A : ℝ)) * (Real.sqrt (Real.log ((p * q * A : ℕ) : ℝ)) * (Real.sqrt I₁ + Real.sqrt I₂)) := by
          gcongr; linarith
      _ ≤ (sWeight A / (A : ℝ)) * (Real.sqrt (Real.log ((p * q * A : ℕ) : ℝ)) * Real.sqrt (2 * (I₁ + I₂))) := by
          gcongr
      _ = Real.sqrt ((sWeight A / (A : ℝ)) ^ 2 * (2 * Real.log ((p * q * A : ℕ) : ℝ) * (I₁ + I₂))) := by
          conv_lhs => rw [← Real.sqrt_mul hlogm_nn, ← Real.sqrt_sq hw_nn, ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; ring
      _ = Real.sqrt ((2 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
            ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) * (I₁ + I₂))) := by
          congr 1
          calc (sWeight A / (A : ℝ)) ^ 2 * (2 * Real.log ((p * q * A : ℕ) : ℝ) * (I₁ + I₂))
              = (sWeight A / (A : ℝ)) ^ 2 * (κ ^ A.primeFactors.card * (κ⁻¹) ^ A.primeFactors.card) *
                  (2 * Real.log ((p * q * A : ℕ) : ℝ) * (I₁ + I₂)) := by rw [hκ_cancel, mul_one]
            _ = (2 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
                  ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) * (I₁ + I₂)) := by ring
      _ = Real.sqrt (2 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
          Real.sqrt ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) * (I₁ + I₂)) :=
          Real.sqrt_mul (by
            have : 0 ≤ sWeight A * κ ^ A.primeFactors.card / (A : ℝ) :=
              div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A)
            positivity) _
  -- Apply finite Cauchy–Schwarz across `A ∈ squarefreeOn S`!
  set a_fun : ℕ → ℝ := fun A =>
    2 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))
  set b_fun : ℕ → ℝ := fun A =>
    (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
      ((∫ u, hingeKernel (p * q * A) u ^ 2) + (∫ t, hingeDeriv (p * q * A) t ^ 2))
  have ha_nn : ∀ A ∈ squarefreeOn S, 0 ≤ a_fun A := by
    intro A hA
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have hm1 : 1 ≤ p * q * A := by nlinarith
    dsimp only [a_fun]
    exact mul_nonneg zero_le_two (mul_nonneg (div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A))
      (Real.log_nonneg (by exact_mod_cast hm1)))
  have hb_nn : ∀ A ∈ squarefreeOn S, 0 ≤ b_fun A := by
    intro A _
    dsimp only [b_fun]
    exact mul_nonneg (div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A))
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  have hCS : ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) * Real.sqrt (b_fun A) ≤
      Real.sqrt ((∑ A ∈ squarefreeOn S, a_fun A) * (∑ A ∈ squarefreeOn S, b_fun A)) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (squarefreeOn S)
      (fun A => Real.sqrt (a_fun A)) (fun A => Real.sqrt (b_fun A))
    have h1 : ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) ^ 2 = ∑ A ∈ squarefreeOn S, a_fun A :=
      Finset.sum_congr rfl fun A hA => Real.sq_sqrt (ha_nn A hA)
    have h2 : ∑ A ∈ squarefreeOn S, Real.sqrt (b_fun A) ^ 2 = ∑ A ∈ squarefreeOn S, b_fun A :=
      Finset.sum_congr rfl fun A hA => Real.sq_sqrt (hb_nn A hA)
    rw [h1, h2] at hsq
    have hsum_nn : 0 ≤ ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) * Real.sqrt (b_fun A) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt hsq
  have hA_bound : ∑ A ∈ squarefreeOn S, a_fun A ≤
      2 * C_log * Real.log Z * (Real.log Z / Real.log (q : ℝ)) ^ κ := by
    dsimp only [a_fun]
    rw [← Finset.mul_sum]
    have h := hLog p q hp hq hpq Z hqZ
    linarith
  have hB_bound : ∑ A ∈ squarefreeOn S, b_fun A ≤
      C_l2 * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) :=
    hL2 p q hp hq hpq Z hqZ
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlogZ_pos : 0 < Real.log Z := lt_of_lt_of_le hlogq_pos (Real.log_le_log (by exact_mod_cast hq.pos) hqZ)
  have hR_pos : 0 < Real.log Z / Real.log (q : ℝ) := div_pos hlogZ_pos hlogq_pos
  have hexp_eq : 1 + κ + 2 / κ = 2 * ((1 : ℝ) / 2 + Real.sqrt 2) := by
    dsimp only [κ]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    nlinarith
  calc ∑ A ∈ squarefreeOn S,
          (sWeight A / (A : ℝ)) *
            ((∫ u, |hingeKernel (p * q * A) u|) + (∫ t, |hingeDeriv (p * q * A) t|))
      ≤ ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) * Real.sqrt (b_fun A) := Finset.sum_le_sum hpt
    _ ≤ Real.sqrt ((∑ A ∈ squarefreeOn S, a_fun A) * (∑ A ∈ squarefreeOn S, b_fun A)) := hCS
    _ ≤ Real.sqrt ((2 * C_log * Real.log Z * (Real.log Z / Real.log (q : ℝ)) ^ κ) *
          (C_l2 * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ))) :=
        Real.sqrt_le_sqrt (mul_le_mul hA_bound hB_bound (Finset.sum_nonneg hb_nn) (by positivity))
    _ = Real.sqrt ((2 * C_log * C_l2) * (Real.log (p : ℝ) * Real.log (q : ℝ)) ^ 2 *
          ((Real.log Z / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2)) ^ 2) := by
        congr 1
        set R := Real.log Z / Real.log (q : ℝ)
        have hZ_eq : Real.log Z = Real.log (q : ℝ) * R := by dsimp only [R]; field_simp [hlogq_pos.ne']
        have hpow_comb : R * R ^ κ * R ^ (2 / κ) = (R ^ ((1 : ℝ) / 2 + Real.sqrt 2)) ^ 2 := by
          rw [← Real.rpow_one_add' hR_pos.le (by positivity : (1 : ℝ) + κ ≠ 0)]
          rw [← Real.rpow_add hR_pos, hexp_eq, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
          congr 1; push_cast; ring
        calc (2 * C_log * Real.log Z * R ^ κ) *
                (C_l2 * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * R ^ (2 / κ))
            = (2 * C_log * (Real.log (q : ℝ) * R) * R ^ κ) *
                (C_l2 * Real.log (p : ℝ) ^ 2 * Real.log (q : ℝ) * R ^ (2 / κ)) := by rw [← hZ_eq]
          _ = (2 * C_log * C_l2) * (Real.log (p : ℝ) * Real.log (q : ℝ)) ^ 2 * (R * R ^ κ * R ^ (2 / κ)) := by ring
          _ = (2 * C_log * C_l2) * (Real.log (p : ℝ) * Real.log (q : ℝ)) ^ 2 *
                (R ^ ((1 : ℝ) / 2 + Real.sqrt 2)) ^ 2 := by rw [hpow_comb]
    _ = C * Real.log (p : ℝ) * Real.log (q : ℝ) *
          (Real.log Z / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (mul_nonneg hlogp_pos.le hlogq_pos.le),
          Real.sqrt_sq (Real.rpow_nonneg hR_pos.le _)]
        dsimp only [C]; ring

/-- **Translated-Difference Tilted Plancherel Mean:**
There exists an absolute constant `C > 0` such that for all primes `p < q`, real `Z ≥ q`,
and `0 ≤ H ≤ log p`,
`∑_{A ∈ squarefreeOn S} (s(A) / A) (‖F_{pqA,H}‖₁ + ‖F'_{pqA,H}‖₁) ≤ C * (1 + H) * log q * (log Z / log q)^(1/2 + √2)`. -/
theorem weighted_plancherel_diff :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℕ, p.Prime → q.Prime → p < q → ∀ Z H : ℝ,
      (q : ℝ) ≤ Z → 0 ≤ H → H ≤ Real.log (p : ℝ) →
      ∑ A ∈ squarefreeOn ((Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime),
        (sWeight A / (A : ℝ)) *
          ((∫ u, |hingeDiff (p * q * A) H u|) + (∫ t, |hingeDiffDeriv (p * q * A) H t|)) ≤
      C * (1 + H) * Real.log (q : ℝ) *
        (Real.log Z / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2) := by
  let κ : ℝ := Real.sqrt 2
  have hκ : 0 < κ := Real.sqrt_pos.mpr two_pos
  obtain ⟨C_log, hC_log, hLog⟩ := tilted_log_sum_bound hκ
  obtain ⟨C_l2, hC_l2, hL2⟩ := tilted_l2_sum_diff hκ
  let C : ℝ := Real.sqrt (4 * C_log * C_l2)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun p q hp hq hpq Z H hqZ hH hHp => ?_⟩
  set S := (Finset.Ioc q ⌊Z⌋₊).filter Nat.Prime
  have hS : ∀ r ∈ S, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hpt : ∀ A ∈ squarefreeOn S,
      (sWeight A / (A : ℝ)) *
        ((∫ u, |hingeDiff (p * q * A) H u|) + (∫ t, |hingeDiffDeriv (p * q * A) H t|)) ≤
      Real.sqrt (4 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
      Real.sqrt ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
        ((∫ u, hingeDiff (p * q * A) H u ^ 2) + (∫ t, hingeDiffDeriv (p * q * A) H t ^ 2))) := by
    intro A hA
    obtain ⟨hsq, hcard, _, _, _⟩ := pqA_props hp hq hpq hA
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have hm1 : 1 < p * q * A := by nlinarith
    have hlogm_ge_p : Real.log (p : ℝ) ≤ Real.log ((p * q * A : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp.pos) (by
        have h1 : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
        have h2 : p * q ≤ p * q * A := Nat.le_mul_of_pos_right (p * q) hA1
        exact_mod_cast h1.trans h2)
    have hlogm_nn : 0 ≤ Real.log ((p * q * A : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1.le)
    have hlen_le : Real.log ((p * q * A : ℕ) : ℝ) - (-H) ≤ 2 * Real.log ((p * q * A : ℕ) : ℝ) := by linarith
    have h1 := integral_abs_le_sqrt_mul_l2 (a := -H) (b := Real.log ((p * q * A : ℕ) : ℝ)) (by linarith)
      (fun u hu => by
        rw [Set.mem_Icc, not_and_or] at hu
        rcases hu with h | h
        · exact hingeDiff_eq_zero_of_le_neg hH (le_of_lt (not_le.mp h))
        · exact hingeDiff_eq_zero_of_log_le hsq hcard hH (le_of_lt (not_le.mp h)))
      (hingeDiff_integrable hsq hcard H)
      (by
        have h := (memLp_two_iff_integrable_sq_norm (hingeDiff_memLp_two hsq hcard H).aestronglyMeasurable).mp
          (hingeDiff_memLp_two hsq hcard H)
        simpa [Complex.norm_real] using h)
    have h2 := integral_abs_le_sqrt_mul_l2 (a := -H) (b := Real.log ((p * q * A : ℕ) : ℝ)) (by linarith)
      (fun u hu => by
        rw [Set.mem_Icc, not_and_or] at hu
        rcases hu with h | h
        · exact hingeDiffDeriv_eq_zero_of_le_neg hH (le_of_lt (not_le.mp h))
        · exact hingeDiffDeriv_eq_zero_of_log_lt hm1 hH (not_le.mp h))
      (hingeDiffDeriv_integrable hm1 H)
      (by
        have h := (memLp_two_iff_integrable_sq_norm (hingeDiffDeriv_memLp_two hm1 H).aestronglyMeasurable).mp
          (hingeDiffDeriv_memLp_two hm1 H)
        simpa [Complex.norm_real] using h)
    set I₁ := ∫ u, hingeDiff (p * q * A) H u ^ 2
    set I₂ := ∫ t, hingeDiffDeriv (p * q * A) H t ^ 2
    have hI1_nn : 0 ≤ I₁ := integral_nonneg fun _ => sq_nonneg _
    have hI2_nn : 0 ≤ I₂ := integral_nonneg fun _ => sq_nonneg _
    have hsum_sqrt : Real.sqrt I₁ + Real.sqrt I₂ ≤ Real.sqrt (2 * (I₁ + I₂)) := by
      have hsq_le : (Real.sqrt I₁ + Real.sqrt I₂) ^ 2 ≤ 2 * (I₁ + I₂) := by
        have h1s : Real.sqrt I₁ ^ 2 = I₁ := Real.sq_sqrt hI1_nn
        have h2s : Real.sqrt I₂ ^ 2 = I₂ := Real.sq_sqrt hI2_nn
        nlinarith [sq_nonneg (Real.sqrt I₁ - Real.sqrt I₂)]
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_le
    have hκ_cancel : κ ^ A.primeFactors.card * (κ⁻¹) ^ A.primeFactors.card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hκ.ne', one_pow]
    have hw_nn : 0 ≤ sWeight A / (A : ℝ) := div_nonneg (sWeight_nonneg A) (Nat.cast_nonneg A)
    calc (sWeight A / (A : ℝ)) *
            ((∫ u, |hingeDiff (p * q * A) H u|) + (∫ t, |hingeDiffDeriv (p * q * A) H t|))
        ≤ (sWeight A / (A : ℝ)) * (Real.sqrt (Real.log ((p * q * A : ℕ) : ℝ) - -H) * (Real.sqrt I₁ + Real.sqrt I₂)) := by
          gcongr; linarith
      _ ≤ (sWeight A / (A : ℝ)) * (Real.sqrt (2 * Real.log ((p * q * A : ℕ) : ℝ)) * Real.sqrt (2 * (I₁ + I₂))) := by
          gcongr
      _ = Real.sqrt ((sWeight A / (A : ℝ)) ^ 2 * (4 * Real.log ((p * q * A : ℕ) : ℝ) * (I₁ + I₂))) := by
          conv_lhs => rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_sq hw_nn, ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; ring
      _ = Real.sqrt ((4 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
            ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) * (I₁ + I₂))) := by
          congr 1
          calc (sWeight A / (A : ℝ)) ^ 2 * (4 * Real.log ((p * q * A : ℕ) : ℝ) * (I₁ + I₂))
              = (sWeight A / (A : ℝ)) ^ 2 * (κ ^ A.primeFactors.card * (κ⁻¹) ^ A.primeFactors.card) *
                  (4 * Real.log ((p * q * A : ℕ) : ℝ) * (I₁ + I₂)) := by rw [hκ_cancel, mul_one]
            _ = (4 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
                  ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) * (I₁ + I₂)) := by ring
      _ = Real.sqrt (4 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))) *
          Real.sqrt ((sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) * (I₁ + I₂)) :=
          Real.sqrt_mul (by
            have : 0 ≤ sWeight A * κ ^ A.primeFactors.card / (A : ℝ) :=
              div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A)
            positivity) _
  set a_fun : ℕ → ℝ := fun A =>
    4 * ((sWeight A * κ ^ A.primeFactors.card / (A : ℝ)) * Real.log ((p * q * A : ℕ) : ℝ))
  set b_fun : ℕ → ℝ := fun A =>
    (sWeight A * (κ⁻¹) ^ A.primeFactors.card / (A : ℝ)) *
      ((∫ u, hingeDiff (p * q * A) H u ^ 2) + (∫ t, hingeDiffDeriv (p * q * A) H t ^ 2))
  have ha_nn : ∀ A ∈ squarefreeOn S, 0 ≤ a_fun A := by
    intro A hA
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hS).mp hA).1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have hm1 : 1 ≤ p * q * A := by nlinarith
    dsimp only [a_fun]
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A))
      (Real.log_nonneg (by exact_mod_cast hm1)))
  have hb_nn : ∀ A ∈ squarefreeOn S, 0 ≤ b_fun A := by
    intro A _
    dsimp only [b_fun]
    exact mul_nonneg (div_nonneg (mul_nonneg (sWeight_nonneg A) (by positivity)) (Nat.cast_nonneg A))
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  have hCS : ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) * Real.sqrt (b_fun A) ≤
      Real.sqrt ((∑ A ∈ squarefreeOn S, a_fun A) * (∑ A ∈ squarefreeOn S, b_fun A)) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (squarefreeOn S)
      (fun A => Real.sqrt (a_fun A)) (fun A => Real.sqrt (b_fun A))
    have h1 : ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) ^ 2 = ∑ A ∈ squarefreeOn S, a_fun A :=
      Finset.sum_congr rfl fun A hA => Real.sq_sqrt (ha_nn A hA)
    have h2 : ∑ A ∈ squarefreeOn S, Real.sqrt (b_fun A) ^ 2 = ∑ A ∈ squarefreeOn S, b_fun A :=
      Finset.sum_congr rfl fun A hA => Real.sq_sqrt (hb_nn A hA)
    rw [h1, h2] at hsq
    have hsum_nn : 0 ≤ ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) * Real.sqrt (b_fun A) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt hsq
  have hA_bound : ∑ A ∈ squarefreeOn S, a_fun A ≤
      4 * C_log * Real.log Z * (Real.log Z / Real.log (q : ℝ)) ^ κ := by
    dsimp only [a_fun]; rw [← Finset.mul_sum]; linarith [hLog p q hp hq hpq Z hqZ]
  have hB_bound : ∑ A ∈ squarefreeOn S, b_fun A ≤
      C_l2 * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ) :=
    hL2 p q hp hq hpq Z H hqZ hH
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlogZ_pos : 0 < Real.log Z := lt_of_lt_of_le hlogq_pos (Real.log_le_log (by exact_mod_cast hq.pos) hqZ)
  have hR_pos : 0 < Real.log Z / Real.log (q : ℝ) := div_pos hlogZ_pos hlogq_pos
  have hexp_eq : 1 + κ + 2 / κ = 2 * ((1 : ℝ) / 2 + Real.sqrt 2) := by
    dsimp only [κ]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']; nlinarith
  calc ∑ A ∈ squarefreeOn S,
          (sWeight A / (A : ℝ)) *
            ((∫ u, |hingeDiff (p * q * A) H u|) + (∫ t, |hingeDiffDeriv (p * q * A) H t|))
      ≤ ∑ A ∈ squarefreeOn S, Real.sqrt (a_fun A) * Real.sqrt (b_fun A) := Finset.sum_le_sum hpt
    _ ≤ Real.sqrt ((∑ A ∈ squarefreeOn S, a_fun A) * (∑ A ∈ squarefreeOn S, b_fun A)) := hCS
    _ ≤ Real.sqrt ((4 * C_log * Real.log Z * (Real.log Z / Real.log (q : ℝ)) ^ κ) *
          (C_l2 * (1 + H) ^ 2 * Real.log (q : ℝ) * (Real.log Z / Real.log (q : ℝ)) ^ (2 / κ))) :=
        Real.sqrt_le_sqrt (mul_le_mul hA_bound hB_bound (Finset.sum_nonneg hb_nn) (by positivity))
    _ = Real.sqrt ((4 * C_log * C_l2) * ((1 + H) * Real.log (q : ℝ)) ^ 2 *
          ((Real.log Z / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2)) ^ 2) := by
        congr 1
        set R := Real.log Z / Real.log (q : ℝ)
        have hZ_eq : Real.log Z = Real.log (q : ℝ) * R := by dsimp only [R]; field_simp [hlogq_pos.ne']
        have hpow_comb : R * R ^ κ * R ^ (2 / κ) = (R ^ ((1 : ℝ) / 2 + Real.sqrt 2)) ^ 2 := by
          rw [← Real.rpow_one_add' hR_pos.le (by positivity : (1 : ℝ) + κ ≠ 0)]
          rw [← Real.rpow_add hR_pos, hexp_eq, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
          congr 1; push_cast; ring
        calc (4 * C_log * Real.log Z * R ^ κ) *
                (C_l2 * (1 + H) ^ 2 * Real.log (q : ℝ) * R ^ (2 / κ))
            = (4 * C_log * (Real.log (q : ℝ) * R) * R ^ κ) *
                (C_l2 * (1 + H) ^ 2 * Real.log (q : ℝ) * R ^ (2 / κ)) := by rw [← hZ_eq]
          _ = (4 * C_log * C_l2) * ((1 + H) * Real.log (q : ℝ)) ^ 2 * (R * R ^ κ * R ^ (2 / κ)) := by ring
          _ = (4 * C_log * C_l2) * ((1 + H) * Real.log (q : ℝ)) ^ 2 *
                (R ^ ((1 : ℝ) / 2 + Real.sqrt 2)) ^ 2 := by rw [hpow_comb]
    _ = C * (1 + H) * Real.log (q : ℝ) *
          (Real.log Z / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (mul_nonneg (by linarith) hlogq_pos.le),
          Real.sqrt_sq (Real.rpow_nonneg hR_pos.le _)]
        dsimp only [C]; ring

end TruncatedMangoldtHolder
