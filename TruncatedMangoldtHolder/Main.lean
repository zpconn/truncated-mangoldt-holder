import Mathlib
import TruncatedMangoldtHolder.Defs
import TruncatedMangoldtHolder.ArithTools
import TruncatedMangoldtHolder.PrimeCosineBound
import TruncatedMangoldtHolder.HingeKernel
import TruncatedMangoldtHolder.WeightedPlancherel
import TruncatedMangoldtHolder.SelbergSieve
import TruncatedMangoldtHolder.EndpointHelpers
import TruncatedMangoldtHolder.EndpointMajorants

/-!
# Main Theorems: `O(X)` Absolute Twin Correlation, Quantitative Hölder Continuity, Rough Squarefree Localization, and Threshold Bridging

This file proves the three main theorem suites of the project unconditionally from
`EndpointMajorants.lean`:

## Theorem 1 (`abs_twin_correlation_bound`, `holder_single_shift_bound`, `holder_double_shift_bound`)
Uniformly for every compact `[c₁, c₂] ⊂ (1/2, 1)`, every fixed nonzero shift `h : ℤ`, every
`X ≥ 2`, every `s, t, u, v ∈ [c₁, c₂]`, and every exponent `0 < ρ < γ₀ = 3/2 - √2`:
* `∑_{1 ≤ n ≤ X} |λ_t(n) λ_u((n + h).toNat)| ≤ C * X`,
* `∑_{1 ≤ n ≤ X} |λ_t(n) - λ_s(n)| * |λ_u((n + h).toNat)| ≤ C * X * ((log X)⁻¹ + |t - s|)^ρ`,
* `∑_{1 ≤ n ≤ X} |(λ_t(n) - λ_s(n)) * (λ_v((n + h).toNat) - λ_u((n + h).toNat))| ≤ C * X * (((log X)⁻¹ + |t - s|) * ((log X)⁻¹ + |v - u|))^ρ`.

## Theorem 2 (`lambdaExp_*` and `shell_*`)
For both `λ_t` and the three-cutoff divisor shell `B_{a,b,t}` (`c₁ ≤ a < b ≤ c₂`):
* `O_h(X)` absolute twin correlation (`shell_abs_correlation_bound`),
* quantitative localization to `X^ε`-rough pairs with explicit decay `(ε / δ)^{κ₀}` (`κ₀ = γ₀ / 2`)
  (`lambdaExp_rough_localization`, `shell_rough_localization`),
* vanishing normalized `limsup = 0` on pairs where either entry is non-squarefree
  (`lambdaExp_nonsquarefree_vanishing`, `shell_nonsquarefree_vanishing`).

## Theorem 3 (`discrepancy_holder_bound`, `threshold_bridge_*`, `mixed_rectangle_*`)
For `discrepancy h c_const X t = X⁻¹ ∑_{1 ≤ n ≤ X} λ_t(n) λ_t((n + h).toNat) - c_const`:
* Hölder regularity `|D_X(t) - D_X(s)| ≤ C * ((log X)⁻¹ + |t - s|)^ρ`,
* automatic threshold bridging from either side (`threshold_bridge_uniform_bound`,
  `threshold_bridge_tendsto`),
* mixed-rectangle `d^{2ρ}` bridging bound (`mixed_rectangle_holder_bound`,
  `threshold_bridge_mixed_rectangle_bound`).
-/

open scoped BigOperators
open Classical Filter Topology

namespace TruncatedMangoldtHolder

/-! ### Section 1: Elementary helpers and trivial finite-`X` bounds -/

lemma gammaZero_lt_half : gammaZero < 1 / 2 := by
  unfold gammaZero
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

lemma kappaZero_lt_quarter : kappaZero < 1 / 4 := by
  unfold kappaZero; linarith [gammaZero_lt_half]

/-- Trivial pointwise bound `|lambdaExp X t n| ≤ n * log X` for `X ≥ 1` and `t ∈ [0, 1]`. -/
private lemma abs_lambdaExp_le_mul_log {X n : ℕ} {t : ℝ}
    (hX : 1 ≤ X) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |lambdaExp X t n| ≤ (n : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hL_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  by_cases hn0 : n = 0
  · simp [hn0, lambdaExp, truncLambda]
  · unfold lambdaExp
    rw [truncLambda_eq_sum_posPart (Real.rpow_pos_of_pos hXpos t), Real.log_rpow hXpos]
    have hcard : n.divisors.card ≤ n := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    calc |∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max (t * Real.log (X : ℝ) - Real.log (d : ℝ)) 0|
        ≤ ∑ d ∈ n.divisors, |(ArithmeticFunction.moebius d : ℝ) * max (t * Real.log (X : ℝ) - Real.log (d : ℝ)) 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ n.divisors, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul, abs_of_nonneg (le_max_right (t * Real.log (X : ℝ) - Real.log (d : ℝ)) 0)]
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
          refine (mul_le_of_le_one_left (le_max_right _ _) hμ).trans (max_le ?_ hL_nn)
          have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hd)
          nlinarith
      _ = (n.divisors.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL_nn

/-- Finite-`X` fallback bound for `2 ≤ X < X₀` on `∑_{1 ≤ n ≤ X} |λ_t(n) λ_u((n+h).toNat)|`. -/
private lemma small_X_abs_correlation_le {X : ℕ} {h : ℤ} {X₀ t u : ℝ}
    (hX2 : 2 ≤ X) (hX_le : (X : ℝ) ≤ X₀) (hX₀_ge2 : 2 ≤ X₀)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hL_le : Real.log (X : ℝ) ≤ Real.log X₀ := Real.log_le_log (by exact_mod_cast hX1) hX_le
  have hL_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  have hL0_nn : 0 ≤ Real.log X₀ := Real.log_nonneg (by linarith)
  calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|
      ≤ ∑ _n ∈ Finset.Icc 1 X, (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul]
        have hnX : (n : ℝ) ≤ X₀ := (show (n : ℝ) ≤ (X : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hn).2).trans hX_le
        have hnh_le : (((n : ℤ) + h).toNat : ℝ) ≤ X₀ + (h.natAbs : ℝ) := by
          have h1 : ((n : ℤ) + h).toNat ≤ n + h.natAbs := by omega
          have h2 : (((n : ℤ) + h).toNat : ℝ) ≤ (n : ℝ) + (h.natAbs : ℝ) := by exact_mod_cast h1
          linarith
        have h1 : |lambdaExp X t n| ≤ X₀ * Real.log X₀ :=
          (abs_lambdaExp_le_mul_log hX1 ht0 ht1).trans (mul_le_mul hnX hL_le hL_nn (by linarith))
        have h2 : |lambdaExp X u ((n : ℤ) + h).toNat| ≤ (X₀ + (h.natAbs : ℝ)) * Real.log X₀ :=
          (abs_lambdaExp_le_mul_log hX1 hu0 hu1).trans (mul_le_mul hnh_le hL_le hL_nn (by linarith [Nat.cast_nonneg (α := ℝ) h.natAbs]))
        calc |lambdaExp X t n| * |lambdaExp X u ((n : ℤ) + h).toNat|
            ≤ (X₀ * Real.log X₀) * ((X₀ + (h.natAbs : ℝ)) * Real.log X₀) :=
              mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by linarith) hL0_nn)
          _ = X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2 := by ring
    _ = ((Finset.Icc 1 X).card : ℝ) * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by
        rw [Nat.card_Icc]; push_cast; ring

/-- Subadditivity `(a + b)^κ ≤ a^κ + b^κ` for `0 ≤ a, b` and `0 < κ ≤ 1`. -/
private lemma rpow_add_le_add_rpow {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (a + b) ^ κ ≤ a ^ κ + b ^ κ := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hκ0.ne']
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have h1 : (a / (a + b)) ≤ (a / (a + b)) ^ κ := by
      by_cases ha0 : a = 0
      · simp [ha0, Real.zero_rpow hκ0.ne']
      · have hapos : 0 < a / (a + b) := div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hpos
        calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (a / (a + b)) ^ κ := Real.rpow_le_rpow_of_exponent_ge hapos ((div_le_one hpos).mpr (by linarith)) hκ1
    have h2 : (b / (a + b)) ≤ (b / (a + b)) ^ κ := by
      by_cases hb0 : b = 0
      · simp [hb0, Real.zero_rpow hκ0.ne']
      · have hbpos : 0 < b / (a + b) := div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hpos
        calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (b / (a + b)) ^ κ := Real.rpow_le_rpow_of_exponent_ge hbpos ((div_le_one hpos).mpr (by linarith)) hκ1
    have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ κ + (b / (a + b)) ^ κ := by
      have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hpos.ne']
      linarith
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div, one_le_div (Real.rpow_pos_of_pos hpos κ)] at hsum
    exact hsum

/-- Helper packaging the Full-Hinge `O(1)` endpoint majorant for `|λ_t|`. -/
private lemma full_hinge_majorant_package {c₁ c₂ : ℝ}
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) :
    ∃ C_thr : ℝ, 2 ≤ C_thr ∧ ∃ M_full : ℝ, 0 < M_full ∧
      ∀ {X a b : ℕ} {t : ℝ},
        BulkSetup c₁ c₂ C_thr X → IsBulkInterval X a b → c₁ ≤ t → t ≤ c₂ →
        let σ := min (c₁ - 1 / 2) (1 - c₂)
        let z := (X : ℝ) ^ (σ / 2000)
        let L := Real.log (X : ℝ)
        ∃ L_maj : List SieveLabel,
          (∀ ℓ ∈ L_maj, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
          MajorizesOn L_maj (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then |lambdaExp X t n| else 0) (Finset.Icc a b) ∧
          labelMass L_maj ≤ M_full := by
  obtain ⟨C_thr, hCthr, C_fix, hCfix, hFix⟩ := exists_fixed_endpoint_majorant hc1 hc12 hc2
  set C_p : ℝ := max 1 powerfulSumConst
  have hCp : 0 < C_p := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C_thr, hCthr, C_fix * C_p, mul_pos hCfix hCp, fun {X a b t} hs hab ht1 ht2 => ?_⟩
  intro σ z L
  have hLpos : 0 < L := by linarith [hs.L_ge200]
  let P_set : Finset ℕ := (Finset.Icc 1 ⌊L ^ 100⌋₊).filter IsPowerful
  have hP_set : ∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ L ^ 100 := fun P hP =>
    ⟨(Finset.mem_filter.mp hP).2,
     (show (P : ℝ) ≤ (⌊L ^ 100⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hP).1).2).trans
       (Nat.floor_le (pow_nonneg hLpos.le 100))⟩
  obtain ⟨Lm, hmod, hmaj, hmass⟩ := hFix (Y := 2) false P_set hs hab ht1 ht2 hP_set (fun h => Bool.noConfusion h)
  refine ⟨Lm, hmod, ?_, ?_⟩
  · intro n hn
    have h1 := hmaj n hn
    dsimp only
    split_ifs with hPle
    · have hP_mem : powerfulPart n ∈ P_set :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨powerfulPart_pos n, Nat.le_floor hPle⟩, isPowerful_powerfulPart n⟩
      simpa only [hP_mem, true_and, true_or, ↓reduceIte] using h1
    · exact evalLabels_nonneg Lm n
  · have hZ_pos : 0 < (σ / 2000) * L := lt_of_lt_of_le (by norm_num) hs.hZ_ge4
    have h1_ratio : ((σ / 2000 * L) / (σ / 2000 * L)) ^ kappaZero = 1 := by
      rw [div_self hZ_pos.ne', Real.one_rpow]
    simp only [Bool.false_eq_true, ↓reduceIte] at hmass
    have hmass' : labelMass Lm ≤ C_fix * ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) := by
      have hdiv : (min (c₁ - 1 / 2) (1 - c₂) / 2000 * Real.log (X : ℝ) /
          (min (c₁ - 1 / 2) (1 - c₂) / 2000 * Real.log (X : ℝ))) ^ kappaZero = 1 := h1_ratio
      rw [hdiv, mul_one] at hmass; exact hmass
    have hSP : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_p := by
      have h1 := powerfulSum_rad_le_tail (M := 0) (S := P_set) fun P hP => ⟨(hP_set P hP).1, Nat.pos_of_ne_zero (hP_set P hP).1.1⟩
      rw [powerfulTail_zero_eq] at h1; exact h1.trans (le_max_right _ _)
    exact hmass'.trans (mul_le_mul_of_nonneg_left hSP hCfix.le)

/-! ### Section 2: Theorem 1 — `O(X)` Absolute Twin Correlation & Quantitative Hölder Continuity -/

/-- **Theorem 1(a) (`O_h(X)` Absolute Twin Correlation):**
Uniformly on any compact `[c₁, c₂] ⊂ (1/2, 1)` and any fixed nonzero integer shift `h ≠ 0`,
`∑_{1 ≤ n ≤ X} |λ_t(n) λ_u((n + h).toNat)| ≤ C * X` for all `X ≥ 2` and `t, u ∈ [c₁, c₂]`. -/
theorem abs_twin_correlation_bound {c₁ c₂ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤ C * (X : ℝ) := by
  obtain ⟨X_bi, hXbi, hBi⟩ := bilinear_endpoint_correlation h hh hc1 hc12 hc2
  obtain ⟨C_thr, hCthr, M_full, hMfull, hFull⟩ := full_hinge_majorant_package hc1 hc12 hc2
  obtain ⟨X_bk, hXbk, hBulk⟩ := exists_bulkSetup_threshold hc1 hc12 hc2 hCthr
  obtain ⟨X_tl, hXtl, C_tail, hCtail, hTail⟩ := tail_prefix_and_powerful_bound h
  set X₀ : ℝ := max (max X_bi X_bk) X_tl
  have hX₀_ge2 : 2 ≤ X₀ := by
    have : (2 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    exact this.trans (hXbi.trans ((le_max_left _ _).trans (le_max_left _ _)))
  set C_big : ℝ := 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * M_full * M_full + C_tail
  set C_sm : ℝ := X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2
  let C : ℝ := max C_big (max C_sm 1)
  refine ⟨C, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)), fun X hX2 t u ht1 ht2 hu1 hu2 => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht1' : t ≤ 1 := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hu1' : u ≤ 1 := by linarith
  by_cases hX : X₀ ≤ (X : ℝ)
  · have hX_bi : X_bi ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
    have hX_bk : X_bk ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
    have hX_tl : X_tl ≤ (X : ℝ) := (le_max_right _ _).trans hX
    have hs : BulkSetup c₁ c₂ C_thr X := hBulk X hX_bk
    have hL_ge1 : 1 ≤ Real.log (X : ℝ) := by linarith [hs.L_ge200]
    have hsum := hBi hX_bi hMfull.le hMfull.le (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
      (by
        have htl := hTail X t u hX_tl ht0 ht1' hu0 hu1'
        refine (le_of_eq (Finset.sum_congr rfl fun n _ => (abs_mul _ _).symm)).trans htl)
      (fun a b hab => hFull hs hab ht1 ht2)
      (fun a b hab => hFull hs hab hu1 hu2)
    have h_eq : ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| =
        ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * |lambdaExp X u ((n : ℤ) + h).toNat| :=
      Finset.sum_congr rfl fun _ _ => abs_mul _ _
    rw [h_eq]
    have htail_le : C_tail * (X : ℝ) / Real.log (X : ℝ) ≤ C_tail * (X : ℝ) :=
      div_le_self (mul_nonneg hCtail.le (Nat.cast_nonneg X)) hL_ge1
    calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * |lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) * M_full * M_full +
          C_tail * (X : ℝ) / Real.log (X : ℝ) := hsum
      _ ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) * M_full * M_full +
          C_tail * (X : ℝ) := add_le_add_right htail_le _
      _ = C_big * (X : ℝ) := by dsimp only [C_big]; ring
      _ ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X)
  · push Not at hX
    refine (small_X_abs_correlation_le hX2 hX.le hX₀_ge2 ht0 ht1' hu0 hu1').trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg X)

/-- **Theorem 1(b) (Single-Shift Quantitative Hölder Continuity, Left Shift):**
For every compact `[c₁, c₂] ⊂ (1/2, 1)`, fixed `h ≠ 0`, and exponent `0 < ρ < γ₀ = 3/2 - √2`,
`∑_{1 ≤ n ≤ X} |λ_t(n) - λ_s(n)| * |λ_u((n + h).toNat)| ≤ C * X * ((log X)⁻¹ + |t - s|)^ρ`
uniformly for all `X ≥ 2` and `s, t, u ∈ [c₁, c₂]`. -/
theorem holder_single_shift_bound {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t u : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X u ((n : ℤ) + h).toNat| ≤
        C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by
  obtain ⟨X_bi, hXbi, hBi⟩ := bilinear_endpoint_correlation h hh hc1 hc12 hc2
  obtain ⟨C_thr1, hC1, M_full, hMfull, hFull⟩ := full_hinge_majorant_package hc1 hc12 hc2
  obtain ⟨C_thr2, hC2, C_diff, hCdiff, hDiff⟩ := exists_diff_endpoint_majorant hc1 hc12 hc2 hρ0 hρ1
  set C_thr : ℝ := max C_thr1 C_thr2
  obtain ⟨X_bk, hXbk, hBulk⟩ := exists_bulkSetup_threshold hc1 hc12 hc2 (hC1.trans (le_max_left _ _))
  obtain ⟨X_tl, hXtl, C_tail, hCtail, hTail⟩ := tail_prefix_and_powerful_bound h
  set X₀ : ℝ := max (max X_bi X_bk) X_tl
  have hX₀_ge2 : 2 ≤ X₀ := by
    have : (2 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    exact this.trans (hXbi.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  set C_big : ℝ := 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * C_diff * M_full + 2 * C_tail
  set C_sm : ℝ := 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * Real.log X₀ ^ ρ
  let C : ℝ := max C_big (max C_sm 1)
  refine ⟨C, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)),
    fun X hX2 s t u hs1 hs2 ht1 ht2 hu1 hu2 => ?_⟩
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hMod_pos : 0 < (Real.log (X : ℝ))⁻¹ + |t - s| := add_pos_of_pos_of_nonneg (inv_pos.mpr hL_pos) (abs_nonneg _)
  have hρ_lt1 : ρ < 1 := lt_trans hρ1 (lt_trans gammaZero_lt_half (by norm_num))
  by_cases hX : X₀ ≤ (X : ℝ)
  · have hX_bi : X_bi ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
    have hX_bk : X_bk ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
    have hX_tl : X_tl ≤ (X : ℝ) := (le_max_right _ _).trans hX
    have hs_all : BulkSetup c₁ c₂ C_thr X := hBulk X hX_bk
    have hs1_bk : BulkSetup c₁ c₂ C_thr1 X :=
      ⟨hs_all.hc1, hs_all.hc12, hs_all.hc2, hC1, hs_all.hX_exp200, hs_all.hZ_ge4, hs_all.hL100, hs_all.hL110,
       (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hs_all.hCbin⟩
    have hs2_bk : BulkSetup c₁ c₂ C_thr2 X :=
      ⟨hs_all.hc1, hs_all.hc12, hs_all.hc2, hC2, hs_all.hX_exp200, hs_all.hZ_ge4, hs_all.hL100, hs_all.hL110,
       (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hs_all.hCbin⟩
    have hL_ge1 : 1 ≤ Real.log (X : ℝ) := by linarith [hs_all.L_ge200]
    have htail_2 :
        let L := Real.log (X : ℝ)
        let N_lo := Nat.ceil ((X : ℝ) / L ^ 10)
        let bulk (n : ℕ) : Prop :=
          N_lo ≤ n ∧ 0 < (n : ℤ) + h ∧
          (powerfulPart n : ℝ) ≤ L ^ 100 ∧
          (powerfulPart ((n : ℤ) + h).toNat : ℝ) ≤ L ^ 100
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
          |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X u ((n : ℤ) + h).toNat| ≤
          2 * C_tail * (X : ℝ) / L := by
      intro L N_lo bulk
      have htl_t := hTail X t u hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      have htl_s := hTail X s u hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
            |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X u ((n : ℤ) + h).toNat|
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
              (|lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| +
               |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul, ← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
        _ = (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
              |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
            (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
              |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|) := Finset.sum_add_distrib
        _ ≤ C_tail * (X : ℝ) / L + C_tail * (X : ℝ) / L := add_le_add htl_t htl_s
        _ = 2 * C_tail * (X : ℝ) / L := by ring
    have hM1_nn : 0 ≤ C_diff * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ :=
      mul_nonneg hCdiff.le (Real.rpow_nonneg hMod_pos.le _)
    have hsum := hBi hX_bi hM1_nn hMfull.le (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
      htail_2
      (fun a b hab => hDiff hs2_bk hab hs1 hs2 ht1 ht2)
      (fun a b hab => hFull hs1_bk hab hu1 hu2)
    have hLinv_le : (Real.log (X : ℝ))⁻¹ ≤ ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by
      have h1 : (Real.log (X : ℝ))⁻¹ ≤ ((Real.log (X : ℝ))⁻¹) ^ ρ := by
        calc (Real.log (X : ℝ))⁻¹ = ((Real.log (X : ℝ))⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((Real.log (X : ℝ))⁻¹) ^ ρ :=
              Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hL_pos) (inv_le_one_of_one_le₀ hL_ge1) hρ_lt1.le
      exact h1.trans (Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) (by linarith [abs_nonneg (t - s)]) hρ0.le)
    have htail_le : 2 * C_tail * (X : ℝ) / Real.log (X : ℝ) ≤
        2 * C_tail * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hLinv_le (mul_nonneg (by positivity) (Nat.cast_nonneg X))
    calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) * M_full +
          2 * C_tail * (X : ℝ) / Real.log (X : ℝ) := hsum
      _ ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) * M_full +
          2 * C_tail * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := add_le_add_right htail_le _
      _ = C_big * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by dsimp only [C_big]; ring
      _ ≤ C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
            (Real.rpow_nonneg hMod_pos.le _)
  · push Not at hX
    have htri : ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X u ((n : ℤ) + h).toNat| ≤
        2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by
      have ht_b := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := t) (u := u)
      have hs_b := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := s) (u := u)
      calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X u ((n : ℤ) + h).toNat|
          ≤ ∑ n ∈ Finset.Icc 1 X, (|lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| +
              |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul, ← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
        _ = (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
            (∑ n ∈ Finset.Icc 1 X, |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|) := Finset.sum_add_distrib
        _ ≤ _ := by linarith
    have h1_le : 1 ≤ Real.log X₀ ^ ρ * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by
      rw [← Real.mul_rpow hlogX₀_pos.le hMod_pos.le]
      refine Real.one_le_rpow ?_ hρ0.le
      have hlog_le : Real.log (X : ℝ) ≤ Real.log X₀ := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX.le
      have hinv : (Real.log X₀)⁻¹ ≤ (Real.log (X : ℝ))⁻¹ := inv_anti₀ hL_pos hlog_le
      calc (1 : ℝ) = Real.log X₀ * (Real.log X₀)⁻¹ := (mul_inv_cancel₀ hlogX₀_pos.ne').symm
        _ ≤ Real.log X₀ * ((Real.log (X : ℝ))⁻¹ + |t - s|) :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (t - s)]) hlogX₀_pos.le
    have hcoeff_nn : 0 ≤ 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by positivity
    calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) * 1 := by linarith
      _ ≤ 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) *
          (Real.log X₀ ^ ρ * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) := mul_le_mul_of_nonneg_left h1_le hcoeff_nn
      _ = C_sm * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by dsimp only [C_sm]; ring
      _ ≤ C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg X))
            (Real.rpow_nonneg hMod_pos.le _)

/-- **Theorem 1(b') (Single-Shift Quantitative Hölder Continuity, Right Shift):**
Symmetric version with the cutoff difference on the shifted entry `(n + h).toNat`. -/
theorem holder_single_shift_right_bound {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ t u v : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ → c₁ ≤ v → v ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat| ≤
        C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := by
  obtain ⟨X_bi, hXbi, hBi⟩ := bilinear_endpoint_correlation h hh hc1 hc12 hc2
  obtain ⟨C_thr1, hC1, M_full, hMfull, hFull⟩ := full_hinge_majorant_package hc1 hc12 hc2
  obtain ⟨C_thr2, hC2, C_diff, hCdiff, hDiff⟩ := exists_diff_endpoint_majorant hc1 hc12 hc2 hρ0 hρ1
  set C_thr : ℝ := max C_thr1 C_thr2
  obtain ⟨X_bk, hXbk, hBulk⟩ := exists_bulkSetup_threshold hc1 hc12 hc2 (hC1.trans (le_max_left _ _))
  obtain ⟨X_tl, hXtl, C_tail, hCtail, hTail⟩ := tail_prefix_and_powerful_bound h
  set X₀ : ℝ := max (max X_bi X_bk) X_tl
  have hX₀_ge2 : 2 ≤ X₀ := by
    have : (2 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    exact this.trans (hXbi.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  set C_big : ℝ := 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * M_full * C_diff + 2 * C_tail
  set C_sm : ℝ := 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * Real.log X₀ ^ ρ
  let C : ℝ := max C_big (max C_sm 1)
  refine ⟨C, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)),
    fun X hX2 t u v ht1 ht2 hu1 hu2 hv1 hv2 => ?_⟩
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hMod_pos : 0 < (Real.log (X : ℝ))⁻¹ + |v - u| := add_pos_of_pos_of_nonneg (inv_pos.mpr hL_pos) (abs_nonneg _)
  have hρ_lt1 : ρ < 1 := lt_trans hρ1 (lt_trans gammaZero_lt_half (by norm_num))
  by_cases hX : X₀ ≤ (X : ℝ)
  · have hX_bi : X_bi ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
    have hX_bk : X_bk ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
    have hX_tl : X_tl ≤ (X : ℝ) := (le_max_right _ _).trans hX
    have hs_all : BulkSetup c₁ c₂ C_thr X := hBulk X hX_bk
    have hs1_bk : BulkSetup c₁ c₂ C_thr1 X :=
      ⟨hs_all.hc1, hs_all.hc12, hs_all.hc2, hC1, hs_all.hX_exp200, hs_all.hZ_ge4, hs_all.hL100, hs_all.hL110,
       (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hs_all.hCbin⟩
    have hs2_bk : BulkSetup c₁ c₂ C_thr2 X :=
      ⟨hs_all.hc1, hs_all.hc12, hs_all.hc2, hC2, hs_all.hX_exp200, hs_all.hZ_ge4, hs_all.hL100, hs_all.hL110,
       (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hs_all.hCbin⟩
    have hL_ge1 : 1 ≤ Real.log (X : ℝ) := by linarith [hs_all.L_ge200]
    have htail_2 :
        let L := Real.log (X : ℝ)
        let N_lo := Nat.ceil ((X : ℝ) / L ^ 10)
        let bulk (n : ℕ) : Prop :=
          N_lo ≤ n ∧ 0 < (n : ℤ) + h ∧
          (powerfulPart n : ℝ) ≤ L ^ 100 ∧
          (powerfulPart ((n : ℤ) + h).toNat : ℝ) ≤ L ^ 100
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
          |lambdaExp X t n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat| ≤
          2 * C_tail * (X : ℝ) / L := by
      intro L N_lo bulk
      have htl_v := hTail X t v hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      have htl_u := hTail X t u hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
            |lambdaExp X t n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
              (|lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat| +
               |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul, ← mul_add]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ = (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
              |lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat|) +
            (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
              |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) := Finset.sum_add_distrib
        _ ≤ C_tail * (X : ℝ) / L + C_tail * (X : ℝ) / L := add_le_add htl_v htl_u
        _ = 2 * C_tail * (X : ℝ) / L := by ring
    have hM2_nn : 0 ≤ C_diff * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ :=
      mul_nonneg hCdiff.le (Real.rpow_nonneg hMod_pos.le _)
    have hsum := hBi hX_bi hMfull.le hM2_nn (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
      htail_2
      (fun a b hab => hFull hs1_bk hab ht1 ht2)
      (fun a b hab => hDiff hs2_bk hab hu1 hu2 hv1 hv2)
    have hLinv_le : (Real.log (X : ℝ))⁻¹ ≤ ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := by
      have h1 : (Real.log (X : ℝ))⁻¹ ≤ ((Real.log (X : ℝ))⁻¹) ^ ρ := by
        calc (Real.log (X : ℝ))⁻¹ = ((Real.log (X : ℝ))⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((Real.log (X : ℝ))⁻¹) ^ ρ :=
              Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hL_pos) (inv_le_one_of_one_le₀ hL_ge1) hρ_lt1.le
      exact h1.trans (Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) (by linarith [abs_nonneg (v - u)]) hρ0.le)
    have htail_le : 2 * C_tail * (X : ℝ) / Real.log (X : ℝ) ≤
        2 * C_tail * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hLinv_le (mul_nonneg (by positivity) (Nat.cast_nonneg X))
    calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) * M_full *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) +
          2 * C_tail * (X : ℝ) / Real.log (X : ℝ) := hsum
      _ ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) * M_full *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) +
          2 * C_tail * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := add_le_add_right htail_le _
      _ = C_big * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := by dsimp only [C_big]; ring
      _ ≤ C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
            (Real.rpow_nonneg hMod_pos.le _)
  · push Not at hX
    have htri : ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat| ≤
        2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by
      have hv_b := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := t) (u := v)
      have hu_b := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := t) (u := u)
      calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
          ≤ ∑ n ∈ Finset.Icc 1 X, (|lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat| +
              |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_mul, ← mul_add]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ = (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat|) +
            (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) := Finset.sum_add_distrib
        _ ≤ _ := by linarith
    have h1_le : 1 ≤ Real.log X₀ ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := by
      rw [← Real.mul_rpow hlogX₀_pos.le hMod_pos.le]
      refine Real.one_le_rpow ?_ hρ0.le
      have hlog_le : Real.log (X : ℝ) ≤ Real.log X₀ := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX.le
      have hinv : (Real.log X₀)⁻¹ ≤ (Real.log (X : ℝ))⁻¹ := inv_anti₀ hL_pos hlog_le
      calc (1 : ℝ) = Real.log X₀ * (Real.log X₀)⁻¹ := (mul_inv_cancel₀ hlogX₀_pos.ne').symm
        _ ≤ Real.log X₀ * ((Real.log (X : ℝ))⁻¹ + |v - u|) :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (v - u)]) hlogX₀_pos.le
    have hcoeff_nn : 0 ≤ 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by positivity
    calc ∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) * 1 := by linarith
      _ ≤ 2 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) *
          (Real.log X₀ ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) := mul_le_mul_of_nonneg_left h1_le hcoeff_nn
      _ = C_sm * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := by dsimp only [C_sm]; ring
      _ ≤ C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg X))
            (Real.rpow_nonneg hMod_pos.le _)

/-- **Theorem 1(c) (Simultaneous Double-Shift Quantitative Hölder Continuity):**
For every compact `[c₁, c₂] ⊂ (1/2, 1)`, fixed `h ≠ 0`, and exponent `0 < ρ < γ₀ = 3/2 - √2`,
`∑_{1 ≤ n ≤ X} |(λ_t(n) - λ_s(n)) * (λ_v((n + h).toNat) - λ_u((n + h).toNat))| ≤ C * X * (((log X)⁻¹ + |t - s|) * ((log X)⁻¹ + |v - u|))^ρ`
uniformly for all `X ≥ 2` and `s, t, u, v ∈ [c₁, c₂]`. -/
theorem holder_double_shift_bound {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t u v : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ → c₁ ≤ v → v ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X,
          |(lambdaExp X t n - lambdaExp X s n) *
           (lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat)| ≤
        C * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) * ((Real.log (X : ℝ))⁻¹ + |v - u|)) ^ ρ := by
  obtain ⟨X_bi, hXbi, hBi⟩ := bilinear_endpoint_correlation h hh hc1 hc12 hc2
  obtain ⟨C_thr, hCthr, C_diff, hCdiff, hDiff⟩ := exists_diff_endpoint_majorant hc1 hc12 hc2 hρ0 hρ1
  obtain ⟨X_bk, hXbk, hBulk⟩ := exists_bulkSetup_threshold hc1 hc12 hc2 hCthr
  obtain ⟨X_tl, hXtl, C_tail, hCtail, hTail⟩ := tail_prefix_and_powerful_bound h
  set X₀ : ℝ := max (max X_bi X_bk) X_tl
  have hX₀_ge2 : 2 ≤ X₀ := by
    have : (2 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    exact this.trans (hXbi.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  set C_big : ℝ := 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * C_diff * C_diff + 4 * C_tail
  set C_sm : ℝ := 4 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (Real.log X₀ ^ 2) ^ ρ
  let C : ℝ := max C_big (max C_sm 1)
  refine ⟨C, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)),
    fun X hX2 s t u v hs1 hs2 ht1 ht2 hu1 hu2 hv1 hv2 => ?_⟩
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hM1_pos : 0 < (Real.log (X : ℝ))⁻¹ + |t - s| := add_pos_of_pos_of_nonneg (inv_pos.mpr hL_pos) (abs_nonneg _)
  have hM2_pos : 0 < (Real.log (X : ℝ))⁻¹ + |v - u| := add_pos_of_pos_of_nonneg (inv_pos.mpr hL_pos) (abs_nonneg _)
  have h2ρ_lt1 : 2 * ρ < 1 := by linarith [gammaZero_lt_half]
  have h_eq : ∑ n ∈ Finset.Icc 1 X,
      |(lambdaExp X t n - lambdaExp X s n) * (lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat)| =
      ∑ n ∈ Finset.Icc 1 X,
      |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat| :=
    Finset.sum_congr rfl fun _ _ => abs_mul _ _
  rw [h_eq, Real.mul_rpow hM1_pos.le hM2_pos.le]
  by_cases hX : X₀ ≤ (X : ℝ)
  · have hX_bi : X_bi ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
    have hX_bk : X_bk ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
    have hX_tl : X_tl ≤ (X : ℝ) := (le_max_right _ _).trans hX
    have hs_bk : BulkSetup c₁ c₂ C_thr X := hBulk X hX_bk
    have hL_ge1 : 1 ≤ Real.log (X : ℝ) := by linarith [hs_bk.L_ge200]
    have htail_4 :
        let L := Real.log (X : ℝ)
        let N_lo := Nat.ceil ((X : ℝ) / L ^ 10)
        let bulk (n : ℕ) : Prop :=
          N_lo ≤ n ∧ 0 < (n : ℤ) + h ∧
          (powerfulPart n : ℝ) ≤ L ^ 100 ∧
          (powerfulPart ((n : ℤ) + h).toNat : ℝ) ≤ L ^ 100
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
          |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat| ≤
          4 * C_tail * (X : ℝ) / L := by
      intro L N_lo bulk
      have htv := hTail X t v hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      have htu := hTail X t u hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      have hsv := hTail X s v hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      have hsu := hTail X s u hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
      calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
            |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
              ((|lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat| +
                |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
               (|lambdaExp X s n * lambdaExp X v ((n : ℤ) + h).toNat| +
                |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|)) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h1 := abs_sub (lambdaExp X t n) (lambdaExp X s n)
            have h2 := abs_sub (lambdaExp X v ((n : ℤ) + h).toNat) (lambdaExp X u ((n : ℤ) + h).toNat)
            have hmul := mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
            simp only [abs_mul]
            linarith
        _ = ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n), |lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat|) +
             (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n), |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|)) +
            ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n), |lambdaExp X s n * lambdaExp X v ((n : ℤ) + h).toNat|) +
             (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n), |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|)) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ (C_tail * (X : ℝ) / L + C_tail * (X : ℝ) / L) +
            (C_tail * (X : ℝ) / L + C_tail * (X : ℝ) / L) :=
            add_le_add (add_le_add htv htu) (add_le_add hsv hsu)
        _ = 4 * C_tail * (X : ℝ) / L := by ring
    have hsum := hBi hX_bi
      (mul_nonneg hCdiff.le (Real.rpow_nonneg hM1_pos.le _))
      (mul_nonneg hCdiff.le (Real.rpow_nonneg hM2_pos.le _))
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
      htail_4
      (fun a b hab => hDiff hs_bk hab hs1 hs2 ht1 ht2)
      (fun a b hab => hDiff hs_bk hab hu1 hu2 hv1 hv2)
    -- Crucially `2 * ρ < 2 * γ₀ < 1`, so `L⁻¹ ≤ (L⁻¹)^(2ρ) = (L⁻¹)^ρ * (L⁻¹)^ρ`!
    have hLinv_le : (Real.log (X : ℝ))⁻¹ ≤
        ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ := by
      have h1 : (Real.log (X : ℝ))⁻¹ ≤ ((Real.log (X : ℝ))⁻¹) ^ (2 * ρ) := by
        calc (Real.log (X : ℝ))⁻¹ = ((Real.log (X : ℝ))⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((Real.log (X : ℝ))⁻¹) ^ (2 * ρ) :=
              Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hL_pos) (inv_le_one_of_one_le₀ hL_ge1) h2ρ_lt1.le
      have h2 : ((Real.log (X : ℝ))⁻¹) ^ (2 * ρ) =
          ((Real.log (X : ℝ))⁻¹) ^ ρ * ((Real.log (X : ℝ))⁻¹) ^ ρ := by
        rw [← Real.rpow_add (inv_pos.mpr hL_pos)]; congr 1; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul
        (Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) (by linarith [abs_nonneg (t - s)]) hρ0.le)
        (Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) (by linarith [abs_nonneg (v - u)]) hρ0.le)
        (Real.rpow_nonneg (inv_nonneg.mpr hL_pos.le) _) (Real.rpow_nonneg hM1_pos.le _))
    have htail_le : 4 * C_tail * (X : ℝ) / Real.log (X : ℝ) ≤
        4 * C_tail * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hLinv_le (mul_nonneg (by positivity) (Nat.cast_nonneg X))
    calc ∑ n ∈ Finset.Icc 1 X,
          |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) +
          4 * C_tail * (X : ℝ) / Real.log (X : ℝ) := hsum
      _ ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) *
            (C_diff * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) +
          4 * C_tail * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) :=
            add_le_add_right htail_le _
      _ = C_big * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) := by
          dsimp only [C_big]; ring
      _ ≤ C * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
            (mul_nonneg (Real.rpow_nonneg hM1_pos.le _) (Real.rpow_nonneg hM2_pos.le _))
  · push Not at hX
    have htri : ∑ n ∈ Finset.Icc 1 X,
        |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat| ≤
        4 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by
      have htv := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := t) (u := v)
      have htu := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := t) (u := u)
      have hsv := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := s) (u := v)
      have hsu := small_X_abs_correlation_le hX2 hX.le hX₀_ge2 (by linarith) (by linarith) (by linarith) (by linarith) (h := h) (t := s) (u := u)
      calc ∑ n ∈ Finset.Icc 1 X,
            |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
          ≤ ∑ n ∈ Finset.Icc 1 X,
              ((|lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat| +
                |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
               (|lambdaExp X s n * lambdaExp X v ((n : ℤ) + h).toNat| +
                |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|)) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h1 := abs_sub (lambdaExp X t n) (lambdaExp X s n)
            have h2 := abs_sub (lambdaExp X v ((n : ℤ) + h).toNat) (lambdaExp X u ((n : ℤ) + h).toNat)
            have hmul := mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
            simp only [abs_mul]; linarith
        _ = ((∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X v ((n : ℤ) + h).toNat|) +
             (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|)) +
            ((∑ n ∈ Finset.Icc 1 X, |lambdaExp X s n * lambdaExp X v ((n : ℤ) + h).toNat|) +
             (∑ n ∈ Finset.Icc 1 X, |lambdaExp X s n * lambdaExp X u ((n : ℤ) + h).toNat|)) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ _ := by linarith
    have hlog_le : Real.log (X : ℝ) ≤ Real.log X₀ := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX.le
    have hinv : (Real.log X₀)⁻¹ ≤ (Real.log (X : ℝ))⁻¹ := inv_anti₀ hL_pos hlog_le
    have h1_m : ∀ δ_abs : ℝ, 0 ≤ δ_abs → 1 ≤ Real.log X₀ ^ ρ * ((Real.log (X : ℝ))⁻¹ + δ_abs) ^ ρ := by
      intro δ_abs hδa
      rw [← Real.mul_rpow hlogX₀_pos.le (add_pos_of_pos_of_nonneg (inv_pos.mpr hL_pos) hδa).le]
      refine Real.one_le_rpow ?_ hρ0.le
      calc (1 : ℝ) = Real.log X₀ * (Real.log X₀)⁻¹ := (mul_inv_cancel₀ hlogX₀_pos.ne').symm
        _ ≤ Real.log X₀ * ((Real.log (X : ℝ))⁻¹ + δ_abs) := mul_le_mul_of_nonneg_left (by linarith) hlogX₀_pos.le
    have h1_le : 1 ≤ (Real.log X₀ ^ 2) ^ ρ * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) := by
      have hsq : (Real.log X₀ ^ 2) ^ ρ = Real.log X₀ ^ ρ * Real.log X₀ ^ ρ := by
        rw [sq, Real.mul_rpow hlogX₀_pos.le hlogX₀_pos.le]
      rw [hsq]
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (Real.log X₀ ^ ρ * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) *
            (Real.log X₀ ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) :=
            mul_le_mul (h1_m |t - s| (abs_nonneg _)) (h1_m |v - u| (abs_nonneg _)) zero_le_one (by positivity)
        _ = _ := by ring
    have hcoeff_nn : 0 ≤ 4 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) := by positivity
    calc ∑ n ∈ Finset.Icc 1 X,
          |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat|
        ≤ 4 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) * 1 := by linarith
      _ ≤ 4 * (X₀ * (X₀ + (h.natAbs : ℝ)) * Real.log X₀ ^ 2) * (X : ℝ) *
          ((Real.log X₀ ^ 2) ^ ρ * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ)) :=
          mul_le_mul_of_nonneg_left h1_le hcoeff_nn
      _ = C_sm * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) := by
          dsimp only [C_sm]; ring
      _ ≤ C * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg X))
            (mul_nonneg (Real.rpow_nonneg hM1_pos.le _) (Real.rpow_nonneg hM2_pos.le _))

/-! ### Section 3: Theorem 2 — Rough Squarefree Localization & Non-Squarefree Vanishing (`λ_t` and `B_{a,b,t}`) -/

/-- Small-prime correlation bound on the squarefree parts of `n` and `(n + h).toNat`. -/
theorem lambdaExp_small_prime_bound {c₁ c₂ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) :
    let δ := min (c₁ - 1 / 2) (1 - c₂) / 2000
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ, c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
        (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
            HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
            HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)),
          |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
          C * (ε / δ) ^ kappaZero := by
  intro δ
  have hσ_pos : 0 < min (c₁ - 1 / 2) (1 - c₂) := lt_min (by linarith) (by linarith)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨X_bi, _, hBi⟩ := bilinear_endpoint_correlation h hh hc1 hc12 hc2
  obtain ⟨C_thr, hCthr, C_fix, hCfix, hFix⟩ := exists_fixed_endpoint_majorant hc1 hc12 hc2
  obtain ⟨X_bk, _, hBulk⟩ := exists_bulkSetup_threshold hc1 hc12 hc2 hCthr
  obtain ⟨X_tl, _, C_tail, hCtail, hTail⟩ := tail_prefix_and_powerful_bound h
  set C_p : ℝ := max 1 powerfulSumConst
  have hCp : 0 < C_p := lt_of_lt_of_le one_pos (le_max_left _ _)
  set M_full : ℝ := C_fix * C_p
  set K_bi : ℝ := 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * M_full * M_full
  have hKbi_nn : 0 ≤ K_bi := by
    have := sWeight_nonneg (2 * h.natAbs); dsimp only [K_bi, M_full]; positivity
  let C : ℝ := 4 * K_bi + 2
  refine ⟨C, by dsimp only [C]; linarith, fun ε hε0 hεδ => ?_⟩
  have hεδ_pos : 0 < ε / δ := div_pos hε0 hδ_pos
  have hεδ_pow_pos : 0 < (ε / δ) ^ kappaZero := Real.rpow_pos_of_pos hεδ_pos _
  -- Choose `X₁` large enough so `X ≥ X_bi, X_bk, X_tl`, `X^ε ≥ 2`, `1 / (δ L) ≤ ε / δ`, and `2 C_tail / L ≤ (ε / δ)^κ₀`!
  set L_min : ℝ := max (max (2 / ε) (1 / ε)) (2 * C_tail / (ε / δ) ^ kappaZero + 1)
  set X₁ : ℝ := max (max (max X_bi X_bk) X_tl) (Real.exp L_min)
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil X₁ + 1, fun X hX_nat t u ht1 ht2 hu1 hu2 => ?_⟩
  have hX : X₁ ≤ (X : ℝ) := (Nat.le_ceil X₁).trans (by exact_mod_cast (by omega : Nat.ceil X₁ ≤ X))
  have hX_bi : X_bi ≤ (X : ℝ) := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hX
  have hX_bk : X_bk ≤ (X : ℝ) := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hX
  have hX_tl : X_tl ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_exp : Real.exp L_min ≤ (X : ℝ) := (le_max_right _ _).trans hX
  have hs : BulkSetup c₁ c₂ C_thr X := hBulk X hX_bk
  set L : ℝ := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hLpos : 0 < L := by linarith [hs.L_ge200]
  have hL_ge : L_min ≤ L := by
    have := Real.log_le_log (Real.exp_pos L_min) hX_exp; rwa [Real.log_exp] at this
  have hXeps_ge2 : 2 ≤ (X : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos hXpos]
    have h1 : 2 / ε ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
    have h2 : 2 ≤ L * ε := by
      have := mul_le_mul_of_nonneg_right h1 hε0.le
      rwa [div_mul_cancel₀ _ hε0.ne'] at this
    calc (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      _ ≤ Real.exp (L * ε) := Real.exp_le_exp.mpr h2
  have hXeps_le_z : (X : ℝ) ^ ε ≤ (X : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hX1 hεδ
  have h1_le_epsL : 1 ≤ ε * L := by
    have h1 : 1 / ε ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
    have := mul_le_mul_of_nonneg_right h1 hε0.le
    rwa [div_mul_cancel₀ _ hε0.ne', mul_comm] at this
  have hCtail_le : 2 * C_tail / L ≤ (ε / δ) ^ kappaZero := by
    have h1 : 2 * C_tail / (ε / δ) ^ kappaZero ≤ L := by linarith [(le_max_right _ _).trans hL_ge]
    rw [div_le_iff₀ hLpos]
    calc 2 * C_tail = (2 * C_tail / (ε / δ) ^ kappaZero) * (ε / δ) ^ kappaZero := by field_simp [hεδ_pow_pos.ne']
      _ ≤ L * (ε / δ) ^ kappaZero := mul_le_mul_of_nonneg_right h1 hεδ_pow_pos.le
      _ = (ε / δ) ^ kappaZero * L := mul_comm _ _
  -- Helper: majorant for `W_sm(t)` with mass `≤ 2 * M_full * (ε / δ)^κ₀`, and for `W_full(u)` with mass `≤ M_full`!
  have hMaj_sm : ∀ (r : ℝ), c₁ ≤ r → r ≤ c₂ → ∀ a b : ℕ, IsBulkInterval X a b →
      ∃ Lm : List SieveLabel,
        (∀ ℓ ∈ Lm, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - min (c₁ - 1 / 2) (1 - c₂) / 2) ∧ ℓ.u ≤ (X : ℝ) ^ δ) ∧
        MajorizesOn Lm (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then
            (if HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) then |lambdaExp X r n| else 0) else 0) (Finset.Icc a b) ∧
        labelMass Lm ≤ 2 * M_full * (ε / δ) ^ kappaZero := by
    intro r hr1 hr2 a b hab
    let P_set : Finset ℕ := (Finset.Icc 1 ⌊L ^ 100⌋₊).filter IsPowerful
    have hP_set : ∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ L ^ 100 := fun P hP =>
      ⟨(Finset.mem_filter.mp hP).2,
       (show (P : ℝ) ≤ (⌊L ^ 100⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hP).1).2).trans
         (Nat.floor_le (pow_nonneg hLpos.le 100))⟩
    obtain ⟨Lm, hmod, hmaj, hmass⟩ := hFix (Y := (X : ℝ) ^ ε) true P_set hs hab hr1 hr2 hP_set (fun _ => ⟨hXeps_ge2, hXeps_le_z⟩)
    refine ⟨Lm, hmod, ?_, ?_⟩
    · intro n hn
      have h1 := hmaj n hn
      dsimp only
      split_ifs with hPle hsp
      · have hP_mem : powerfulPart n ∈ P_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨powerfulPart_pos n, Nat.le_floor hPle⟩, isPowerful_powerfulPart n⟩
        simpa only [hP_mem, hsp, true_and, or_true, ↓reduceIte] using h1
      · exact evalLabels_nonneg Lm n
      · exact evalLabels_nonneg Lm n
    · have hSP : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_p := by
        have h1 := powerfulSum_rad_le_tail (M := 0) (S := P_set) fun P hP => ⟨(hP_set P hP).1, Nat.pos_of_ne_zero (hP_set P hP).1.1⟩
        rw [powerfulTail_zero_eq] at h1; exact h1.trans (le_max_right _ _)
      have hZ_pos : 0 < δ * L := by positivity
      have hratio : (min (Real.log ((X : ℝ) ^ ε) + 1) (δ * L) / (δ * L)) ^ kappaZero ≤ 2 * (ε / δ) ^ kappaZero := by
        have hmin_le : min (Real.log ((X : ℝ) ^ ε) + 1) (δ * L) ≤ 2 * (ε * L) := by
          refine (min_le_left _ _).trans ?_
          rw [Real.log_rpow hXpos]; linarith
        have hdiv : min (Real.log ((X : ℝ) ^ ε) + 1) (δ * L) / (δ * L) ≤ 2 * (ε / δ) := by
          calc min (Real.log ((X : ℝ) ^ ε) + 1) (δ * L) / (δ * L)
              ≤ (2 * (ε * L)) / (δ * L) := div_le_div_of_nonneg_right hmin_le hZ_pos.le
            _ = 2 * (ε / δ) := by field_simp [hδ_pos.ne', hLpos.ne']
        have h2pow : (2 : ℝ) ^ kappaZero ≤ 2 := by
          calc (2 : ℝ) ^ kappaZero ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [kappaZero_lt_quarter])
            _ = 2 := Real.rpow_one _
        calc (min (Real.log ((X : ℝ) ^ ε) + 1) (δ * L) / (δ * L)) ^ kappaZero
            ≤ (2 * (ε / δ)) ^ kappaZero :=
              Real.rpow_le_rpow (div_nonneg (le_min (by linarith [Real.log_rpow hXpos ε, mul_pos hε0 hLpos]) hZ_pos.le) hZ_pos.le) hdiv kappaZero_pos.le
          _ = (2 : ℝ) ^ kappaZero * (ε / δ) ^ kappaZero := Real.mul_rpow (by norm_num) hεδ_pos.le
          _ ≤ 2 * (ε / δ) ^ kappaZero := mul_le_mul_of_nonneg_right h2pow hεδ_pow_pos.le
      simp only [↓reduceIte] at hmass
      calc labelMass Lm
          ≤ C_fix * (∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
              (min (Real.log ((X : ℝ) ^ ε) + 1) (δ * L) / (δ * L)) ^ kappaZero := hmass
        _ ≤ (C_fix * C_p) * (2 * (ε / δ) ^ kappaZero) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hSP hCfix.le) hratio
              (Real.rpow_nonneg (div_nonneg (le_min (by linarith [Real.log_rpow hXpos ε, mul_pos hε0 hLpos]) hZ_pos.le) hZ_pos.le) _)
              (mul_nonneg hCfix.le hCp.le)
        _ = 2 * M_full * (ε / δ) ^ kappaZero := by dsimp only [M_full]; ring
  have hMaj_full : ∀ (r : ℝ), c₁ ≤ r → r ≤ c₂ → ∀ a b : ℕ, IsBulkInterval X a b →
      ∃ Lm : List SieveLabel,
        (∀ ℓ ∈ Lm, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - min (c₁ - 1 / 2) (1 - c₂) / 2) ∧ ℓ.u ≤ (X : ℝ) ^ δ) ∧
        MajorizesOn Lm (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then |lambdaExp X r n| else 0) (Finset.Icc a b) ∧
        labelMass Lm ≤ M_full := by
    intro r hr1 hr2 a b hab
    let P_set : Finset ℕ := (Finset.Icc 1 ⌊L ^ 100⌋₊).filter IsPowerful
    have hP_set : ∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ L ^ 100 := fun P hP =>
      ⟨(Finset.mem_filter.mp hP).2,
       (show (P : ℝ) ≤ (⌊L ^ 100⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hP).1).2).trans
         (Nat.floor_le (pow_nonneg hLpos.le 100))⟩
    obtain ⟨Lm, hmod, hmaj, hmass⟩ := hFix (Y := 2) false P_set hs hab hr1 hr2 hP_set (fun h => Bool.noConfusion h)
    refine ⟨Lm, hmod, ?_, ?_⟩
    · intro n hn
      have h1 := hmaj n hn
      dsimp only
      split_ifs with hPle
      · have hP_mem : powerfulPart n ∈ P_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨powerfulPart_pos n, Nat.le_floor hPle⟩, isPowerful_powerfulPart n⟩
        simpa only [hP_mem, true_and, true_or, ↓reduceIte] using h1
      · exact evalLabels_nonneg Lm n
    · have hZ_pos : 0 < δ * L := by positivity
      have h1_ratio : (δ * L / (δ * L)) ^ kappaZero = 1 := by rw [div_self hZ_pos.ne', Real.one_rpow]
      simp only [Bool.false_eq_true, ↓reduceIte] at hmass
      have hmass' : labelMass Lm ≤ C_fix * ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) := by
        rw [h1_ratio, mul_one] at hmass; exact hmass
      have hSP : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_p := by
        have h1 := powerfulSum_rad_le_tail (M := 0) (S := P_set) fun P hP => ⟨(hP_set P hP).1, Nat.pos_of_ne_zero (hP_set P hP).1.1⟩
        rw [powerfulTail_zero_eq] at h1; exact h1.trans (le_max_right _ _)
      exact hmass'.trans (mul_le_mul_of_nonneg_left hSP hCfix.le)
  -- Apply `bilinear_endpoint_correlation` to the left small-prime sum AND the right small-prime sum!
  have htl := hTail X t u hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
  have hLeft := hBi hX_bi (by positivity : 0 ≤ 2 * M_full * (ε / δ) ^ kappaZero) (by dsimp only [M_full]; positivity)
    (fun n _ => by split_ifs; exact abs_nonneg _; exact le_rfl)
    (fun _ _ => abs_nonneg _)
    (by
      refine (Finset.sum_le_sum fun n _ => ?_).trans htl
      rw [abs_mul]; split_ifs
      · exact le_rfl
      · rw [zero_mul]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (hMaj_sm t ht1 ht2) (hMaj_full u hu1 hu2)
  have hRight := hBi hX_bi (by dsimp only [M_full]; positivity) (by positivity : 0 ≤ 2 * M_full * (ε / δ) ^ kappaZero)
    (fun _ _ => abs_nonneg _)
    (fun n _ => by split_ifs; exact abs_nonneg _; exact le_rfl)
    (by
      refine (Finset.sum_le_sum fun n _ => ?_).trans htl
      rw [abs_mul]; split_ifs
      · exact le_rfl
      · rw [mul_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (hMaj_full t ht1 ht2) (hMaj_sm u hu1 hu2)
  have hcomb : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)),
      |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      (∑ n ∈ Finset.Icc 1 X, (if HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat|) +
      (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * (if HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat) then |lambdaExp X u ((n : ℤ) + h).toNat| else 0)) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [abs_mul]
    by_cases h1 : HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) <;>
    by_cases h2 : HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)
    · simp [h1, h2]; positivity
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have htot : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)),
      |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      (X : ℝ) * (4 * K_bi * (ε / δ) ^ kappaZero + 2 * C_tail / L) := by
    have h1 := hcomb.trans (add_le_add hLeft hRight)
    refine h1.trans_eq ?_
    dsimp only [K_bi]; ring
  calc (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
          HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|
      ≤ (X : ℝ)⁻¹ * ((X : ℝ) * (4 * K_bi * (ε / δ) ^ kappaZero + 2 * C_tail / L)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hXpos.le)
    _ = 4 * K_bi * (ε / δ) ^ kappaZero + 2 * C_tail / L := by rw [← mul_assoc, inv_mul_cancel₀ hXpos.ne', one_mul]
    _ ≤ 4 * K_bi * (ε / δ) ^ kappaZero + (ε / δ) ^ kappaZero := add_le_add_right hCtail_le _
    _ ≤ C * (ε / δ) ^ kappaZero := by dsimp only [C]; nlinarith [hεδ_pow_pos]

/-- **Theorem 2(c) for `λ_t` (Non-Squarefree Vanishing):**
The normalized correlation sum over pairs `(n, (n + h).toNat)` where at least one entry is
not squarefree vanishes uniformly over `t, u ∈ [c₁, c₂]` as `X → ∞`. -/
theorem lambdaExp_nonsquarefree_vanishing {c₁ c₂ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤ η := by
  intro η hη
  set δ : ℝ := min (c₁ - 1 / 2) (1 - c₂) / 2000
  have hσ_pos : 0 < min (c₁ - 1 / 2) (1 - c₂) := lt_min (by linarith) (by linarith)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨X_bi, _, hBi⟩ := bilinear_endpoint_correlation h hh hc1 hc12 hc2
  obtain ⟨C_thr, hCthr, C_fix, hCfix, hFix⟩ := exists_fixed_endpoint_majorant hc1 hc12 hc2
  obtain ⟨X_bk, _, hBulk⟩ := exists_bulkSetup_threshold hc1 hc12 hc2 hCthr
  obtain ⟨X_tl, _, C_tail, hCtail, hTail⟩ := tail_prefix_and_powerful_bound h
  obtain ⟨C_sp, hCsp, hSp⟩ := lambdaExp_small_prime_bound h hh hc1 hc12 hc2
  set C_p : ℝ := max 1 powerfulSumConst
  have hCp : 0 < C_p := lt_of_lt_of_le one_pos (le_max_left _ _)
  set M_full : ℝ := C_fix * C_p
  set K_h : ℝ := 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs)
  have hKh_nn : 0 ≤ K_h := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sWeight_nonneg _)
  -- Step 1: Pick `M : ℕ` so large that `2 * K_h * C_fix * M_full * powerfulTail M ≤ η / 4`!
  set K_M : ℝ := 2 * K_h * C_fix * M_full + 1
  have hKM_pos : 0 < K_M := by
    have : 0 ≤ 2 * K_h * C_fix * M_full := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKh_nn) hCfix.le) (mul_nonneg hCfix.le hCp.le)
    linarith
  have hM_ev := (Metric.tendsto_atTop.mp tendsto_powerfulTail_zero) (η / (4 * K_M)) (by positivity)
  rcases hM_ev with ⟨M, hM_spec⟩
  have hTailM : powerfulTail M < η / (4 * K_M) := by
    have h1 := hM_spec M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (powerfulTail_nonneg M)] at h1
    exact h1
  -- Step 2: Pick `ε ∈ (0, δ]` so small that `C_sp * (ε / δ)^κ₀ ≤ η / 4`!
  set r_ε : ℝ := min 1 ((η / (4 * C_sp)) ^ (kappaZero⁻¹))
  have hrε_pos : 0 < r_ε := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  set ε : ℝ := δ * r_ε
  have hε0 : 0 < ε := mul_pos hδ_pos hrε_pos
  have hεδ : ε ≤ δ := mul_le_of_le_one_right hδ_pos.le (min_le_left _ _)
  have hCsp_eps : C_sp * (ε / δ) ^ kappaZero ≤ η / 4 := by
    have hr_eq : ε / δ = r_ε := mul_div_cancel_left₀ _ hδ_pos.ne'
    rw [hr_eq]
    have h1 : r_ε ^ kappaZero ≤ η / (4 * C_sp) := by
      calc r_ε ^ kappaZero ≤ ((η / (4 * C_sp)) ^ (kappaZero⁻¹)) ^ kappaZero :=
            Real.rpow_le_rpow hrε_pos.le (min_le_right _ _) kappaZero_pos.le
        _ = η / (4 * C_sp) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ kappaZero_pos.ne', Real.rpow_one]
    calc C_sp * r_ε ^ kappaZero ≤ C_sp * (η / (4 * C_sp)) := mul_le_mul_of_nonneg_left h1 hCsp.le
      _ = η / 4 := by field_simp [hCsp.ne']
  -- Step 3: Get the `O_{M, ε}(1 / L)` majorant for `1 < P ≤ M ∧ IsRough (X^ε) v`!
  obtain ⟨X_sm, _, C_sm, hCsm, hSm⟩ := exists_small_powerful_rough_majorant (c₁ := c₁) (c₂ := c₂) (ε := ε) M hc1 hc12 hc2 hε0
  -- Combine all eventual thresholds on `X`!
  have hEv_sp := hSp ε hε0 hεδ
  rcases Filter.eventually_atTop.mp hEv_sp with ⟨N_sp, hN_sp⟩
  set K_L : ℝ := 2 * K_h * C_sm * M_full + 4 * C_tail + 1
  have hKL_pos : 0 < K_L := by
    have : 0 ≤ 2 * K_h * C_sm * M_full := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKh_nn) hCsm.le) (mul_nonneg hCfix.le hCp.le)
    linarith
  set X_all : ℝ := max (max (max (max X_bi X_bk) X_tl) X_sm) (Real.exp (4 * K_L / η))
  refine Filter.eventually_atTop.mpr ⟨max N_sp (Nat.ceil X_all + 1), fun X hX_nat t u ht1 ht2 hu1 hu2 => ?_⟩
  have hX_sp : N_sp ≤ X := (le_max_left _ _).trans hX_nat
  have hX : X_all ≤ (X : ℝ) := (Nat.le_ceil X_all).trans (by exact_mod_cast (by omega : Nat.ceil X_all ≤ X))
  have hX_bi : X_bi ≤ (X : ℝ) := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hX
  have hX_bk : X_bk ≤ (X : ℝ) := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hX
  have hX_tl : X_tl ≤ (X : ℝ) := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hX
  have hX_sm : X_sm ≤ (X : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_exp : Real.exp (4 * K_L / η) ≤ (X : ℝ) := (le_max_right _ _).trans hX
  have hs : BulkSetup c₁ c₂ C_thr X := hBulk X hX_bk
  set L : ℝ := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hLpos : 0 < L := by linarith [hs.L_ge200]
  have hKL_div_L : K_L / L ≤ η / 4 := by
    have h1 : 4 * K_L / η ≤ L := by
      have := Real.log_le_log (Real.exp_pos _) hX_exp; rwa [Real.log_exp] at this
    rw [div_le_iff₀ hLpos]
    calc K_L = (4 * K_L / η) * (η / 4) := by field_simp [hη.ne']
      _ ≤ L * (η / 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (η / 4) * L := mul_comm _ _
  -- Helper: full-hinge majorant (`M_full`), large-powerful majorant (`C_fix * powerfulTail M`), small-powerful-rough majorant (`C_sm / L`)!
  have hMaj_full : ∀ (r : ℝ), c₁ ≤ r → r ≤ c₂ → ∀ a b : ℕ, IsBulkInterval X a b →
      ∃ Lm : List SieveLabel,
        (∀ ℓ ∈ Lm, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - min (c₁ - 1 / 2) (1 - c₂) / 2) ∧ ℓ.u ≤ (X : ℝ) ^ δ) ∧
        MajorizesOn Lm (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then |lambdaExp X r n| else 0) (Finset.Icc a b) ∧
        labelMass Lm ≤ M_full := by
    intro r hr1 hr2 a b hab
    let P_set : Finset ℕ := (Finset.Icc 1 ⌊L ^ 100⌋₊).filter IsPowerful
    have hP_set : ∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ L ^ 100 := fun P hP =>
      ⟨(Finset.mem_filter.mp hP).2,
       (show (P : ℝ) ≤ (⌊L ^ 100⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hP).1).2).trans
         (Nat.floor_le (pow_nonneg hLpos.le 100))⟩
    obtain ⟨Lm, hmod, hmaj, hmass⟩ := hFix (Y := 2) false P_set hs hab hr1 hr2 hP_set (fun h => Bool.noConfusion h)
    refine ⟨Lm, hmod, ?_, ?_⟩
    · intro n hn; have h1 := hmaj n hn
      dsimp only
      split_ifs with hPle
      · have hP_mem : powerfulPart n ∈ P_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨powerfulPart_pos n, Nat.le_floor hPle⟩, isPowerful_powerfulPart n⟩
        simpa only [hP_mem, true_and, true_or, ↓reduceIte] using h1
      · exact evalLabels_nonneg Lm n
    · have hZ_pos : 0 < δ * L := by positivity
      have h1_ratio : (δ * L / (δ * L)) ^ kappaZero = 1 := by rw [div_self hZ_pos.ne', Real.one_rpow]
      simp only [Bool.false_eq_true, ↓reduceIte] at hmass
      rw [h1_ratio, mul_one] at hmass
      have hSP : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_p := by
        have h1 := powerfulSum_rad_le_tail (M := 0) (S := P_set) fun P hP => ⟨(hP_set P hP).1, Nat.pos_of_ne_zero (hP_set P hP).1.1⟩
        rw [powerfulTail_zero_eq] at h1; exact h1.trans (le_max_right _ _)
      exact hmass.trans (mul_le_mul_of_nonneg_left hSP hCfix.le)
  have hMaj_gtM : ∀ (r : ℝ), c₁ ≤ r → r ≤ c₂ → ∀ a b : ℕ, IsBulkInterval X a b →
      ∃ Lm : List SieveLabel,
        (∀ ℓ ∈ Lm, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - min (c₁ - 1 / 2) (1 - c₂) / 2) ∧ ℓ.u ≤ (X : ℝ) ^ δ) ∧
        MajorizesOn Lm (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then
            (if M < powerfulPart n then |lambdaExp X r n| else 0) else 0) (Finset.Icc a b) ∧
        labelMass Lm ≤ C_fix * powerfulTail M := by
    intro r hr1 hr2 a b hab
    let P_set : Finset ℕ := (Finset.Ioc M ⌊L ^ 100⌋₊).filter IsPowerful
    have hP_set : ∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ L ^ 100 := fun P hP =>
      ⟨(Finset.mem_filter.mp hP).2,
       (show (P : ℝ) ≤ (⌊L ^ 100⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hP).1).2).trans
         (Nat.floor_le (pow_nonneg hLpos.le 100))⟩
    obtain ⟨Lm, hmod, hmaj, hmass⟩ := hFix (Y := 2) false P_set hs hab hr1 hr2 hP_set (fun h => Bool.noConfusion h)
    refine ⟨Lm, hmod, ?_, ?_⟩
    · intro n hn; have h1 := hmaj n hn
      dsimp only
      split_ifs with hPle hMgt
      · have hP_mem : powerfulPart n ∈ P_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hMgt, Nat.le_floor hPle⟩, isPowerful_powerfulPart n⟩
        simpa only [hP_mem, true_and, true_or, ↓reduceIte] using h1
      · exact evalLabels_nonneg Lm n
      · exact evalLabels_nonneg Lm n
    · have hZ_pos : 0 < δ * L := by positivity
      have h1_ratio : (δ * L / (δ * L)) ^ kappaZero = 1 := by rw [div_self hZ_pos.ne', Real.one_rpow]
      simp only [Bool.false_eq_true, ↓reduceIte] at hmass
      rw [h1_ratio, mul_one] at hmass
      have hSP : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ powerfulTail M :=
        powerfulSum_rad_le_tail fun P hP => ⟨(hP_set P hP).1, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hP).1).1⟩
      exact hmass.trans (mul_le_mul_of_nonneg_left hSP hCfix.le)
  have hMaj_sm : ∀ (r : ℝ), c₁ ≤ r → r ≤ c₂ → ∀ a b : ℕ, IsBulkInterval X a b →
      ∃ Lm : List SieveLabel,
        (∀ ℓ ∈ Lm, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - min (c₁ - 1 / 2) (1 - c₂) / 2) ∧ ℓ.u ≤ (X : ℝ) ^ δ) ∧
        MajorizesOn Lm (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then
            (if 1 < powerfulPart n ∧ powerfulPart n ≤ M ∧ IsRough ((X : ℝ) ^ ε) (squarefreePart n)
             then |lambdaExp X r n| else 0) else 0) (Finset.Icc a b) ∧
        labelMass Lm ≤ C_sm / L := by
    intro r hr1 hr2 a b hab
    obtain ⟨Lm, hmod, hmaj, hmass⟩ := hSm hX_sm hab hr1 hr2
    refine ⟨Lm, hmod, fun n hn => ?_, hmass⟩
    dsimp only
    by_cases hPle : (powerfulPart n : ℝ) ≤ L ^ 100
    · rw [ite_eq_left hPle]; exact hmaj n hn
    · rw [ite_eq_right hPle]; exact evalLabels_nonneg Lm n
  -- Bound the 4 bilinear pieces (`gtM` left/right, `sm` left/right) plus the small-prime piece!
  have htl := hTail X t u hX_tl (by linarith) (by linarith) (by linarith) (by linarith)
  have hB_gtM_L := hBi hX_bi (mul_nonneg hCfix.le (powerfulTail_nonneg M)) (mul_nonneg hCfix.le hCp.le)
    (fun _ _ => by split_ifs; exact abs_nonneg _; exact le_rfl) (fun _ _ => abs_nonneg _)
    (by refine (Finset.sum_le_sum fun n _ => ?_).trans htl; rw [abs_mul]; split_ifs; exact le_rfl; simp; positivity)
    (hMaj_gtM t ht1 ht2) (hMaj_full u hu1 hu2)
  have hB_gtM_R := hBi hX_bi (mul_nonneg hCfix.le hCp.le) (mul_nonneg hCfix.le (powerfulTail_nonneg M))
    (fun _ _ => abs_nonneg _) (fun _ _ => by split_ifs; exact abs_nonneg _; exact le_rfl)
    (by refine (Finset.sum_le_sum fun n _ => ?_).trans htl; rw [abs_mul]; split_ifs; exact le_rfl; simp; positivity)
    (hMaj_full t ht1 ht2) (hMaj_gtM u hu1 hu2)
  have hB_sm_L := hBi hX_bi (div_nonneg hCsm.le hLpos.le) (mul_nonneg hCfix.le hCp.le)
    (fun _ _ => by split_ifs; exact abs_nonneg _; exact le_rfl) (fun _ _ => abs_nonneg _)
    (by refine (Finset.sum_le_sum fun n _ => ?_).trans htl; rw [abs_mul]; split_ifs; exact le_rfl; simp; positivity)
    (hMaj_sm t ht1 ht2) (hMaj_full u hu1 hu2)
  have hB_sm_R := hBi hX_bi (mul_nonneg hCfix.le hCp.le) (div_nonneg hCsm.le hLpos.le)
    (fun _ _ => abs_nonneg _) (fun _ _ => by split_ifs; exact abs_nonneg _; exact le_rfl)
    (by refine (Finset.sum_le_sum fun n _ => ?_).trans htl; rw [abs_mul]; split_ifs; exact le_rfl; simp; positivity)
    (hMaj_full t ht1 ht2) (hMaj_sm u hu1 hu2)
  have hB_sp := (hN_sp X hX_sp t u ht1 ht2 hu1 hu2).trans hCsp_eps
  -- Every `n ∈ Icc 1 X` with `¬ Squarefree n ∨ ¬ Squarefree ((n + h).toNat)` falls into one of the 5 pieces!
  -- Wait: if `((n + h).toNat) = 0`, then `lambdaExp X u 0 = 0`, so the summand is `0`!
  have hsplit_pt : ∀ n ∈ Finset.Icc 1 X,
      (if ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat
       then |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| else 0) ≤
      (if M < powerfulPart n then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat| +
      |lambdaExp X t n| * (if M < powerfulPart ((n : ℤ) + h).toNat then |lambdaExp X u ((n : ℤ) + h).toNat| else 0) +
      (if 1 < powerfulPart n ∧ powerfulPart n ≤ M ∧ IsRough ((X : ℝ) ^ ε) (squarefreePart n)
       then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat| +
      |lambdaExp X t n| * (if 1 < powerfulPart ((n : ℤ) + h).toNat ∧ powerfulPart ((n : ℤ) + h).toNat ≤ M ∧
          IsRough ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)
       then |lambdaExp X u ((n : ℤ) + h).toNat| else 0) +
      (if HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
          HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)
       then |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| else 0) := by
    intro n hn
    have hA_nn : 0 ≤ (if M < powerfulPart n then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat| :=
      mul_nonneg (by split_ifs; exact abs_nonneg _; exact le_rfl) (abs_nonneg _)
    have hB_nn : 0 ≤ |lambdaExp X t n| * (if M < powerfulPart ((n : ℤ) + h).toNat then |lambdaExp X u ((n : ℤ) + h).toNat| else 0) :=
      mul_nonneg (abs_nonneg _) (by split_ifs; exact abs_nonneg _; exact le_rfl)
    have hC_nn : 0 ≤ (if 1 < powerfulPart n ∧ powerfulPart n ≤ M ∧ IsRough ((X : ℝ) ^ ε) (squarefreePart n)
        then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat| :=
      mul_nonneg (by split_ifs; exact abs_nonneg _; exact le_rfl) (abs_nonneg _)
    have hD_nn : 0 ≤ |lambdaExp X t n| * (if 1 < powerfulPart ((n : ℤ) + h).toNat ∧ powerfulPart ((n : ℤ) + h).toNat ≤ M ∧
        IsRough ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)
        then |lambdaExp X u ((n : ℤ) + h).toNat| else 0) :=
      mul_nonneg (abs_nonneg _) (by split_ifs; exact abs_nonneg _; exact le_rfl)
    have hE_nn : 0 ≤ (if HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)
        then |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| else 0) := by
      split_ifs; exact abs_nonneg _; exact le_rfl
    by_cases hnsq : ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat
    · rw [ite_eq_left hnsq]
      rcases hnsq with hns1 | hns2
      · have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        have hP_gt1 : 1 < powerfulPart n := by
          have hP1 := powerfulPart_pos n
          have hne1 : powerfulPart n ≠ 1 := fun h1 => hns1 ((powerfulPart_eq_one_iff_squarefree hn0).mp h1)
          omega
        by_cases hM : M < powerfulPart n
        · have h1 : |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| =
              (if M < powerfulPart n then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat| := by
            rw [ite_eq_left hM, abs_mul]
          linarith
        · by_cases hr : IsRough ((X : ℝ) ^ ε) (squarefreePart n)
          · have h1 : |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| =
                (if 1 < powerfulPart n ∧ powerfulPart n ≤ M ∧ IsRough ((X : ℝ) ^ ε) (squarefreePart n)
                 then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat| := by
              rw [ite_eq_left ⟨hP_gt1, not_lt.mp hM, hr⟩, abs_mul]
            linarith
          · have hsp : HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) := by
              unfold IsRough at hr; push Not at hr
              rcases hr with ⟨p, hp, hpd, hple⟩; exact ⟨p, hp, hpd, hple⟩
            have h1 : |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| =
                (if HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
                    HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)
                 then |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| else 0) := by
              rw [ite_eq_left (Or.inl hsp)]
            linarith
      · set m := ((n : ℤ) + h).toNat
        by_cases hm0 : m = 0
        · have hzero : |lambdaExp X t n * lambdaExp X u m| = 0 := by simp [hm0, lambdaExp, truncLambda]
          linarith
        · have hP_gt1 : 1 < powerfulPart m := by
            have hP1 := powerfulPart_pos m
            have hne1 : powerfulPart m ≠ 1 := fun h1 => hns2 ((powerfulPart_eq_one_iff_squarefree hm0).mp h1)
            omega
          by_cases hM : M < powerfulPart m
          · have h1 : |lambdaExp X t n * lambdaExp X u m| =
                |lambdaExp X t n| * (if M < powerfulPart m then |lambdaExp X u m| else 0) := by
              rw [ite_eq_left hM, abs_mul]
            linarith
          · by_cases hr : IsRough ((X : ℝ) ^ ε) (squarefreePart m)
            · have h1 : |lambdaExp X t n * lambdaExp X u m| =
                  |lambdaExp X t n| * (if 1 < powerfulPart m ∧ powerfulPart m ≤ M ∧ IsRough ((X : ℝ) ^ ε) (squarefreePart m)
                   then |lambdaExp X u m| else 0) := by
                rw [ite_eq_left ⟨hP_gt1, not_lt.mp hM, hr⟩, abs_mul]
              linarith
            · have hsp : HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart m) := by
                unfold IsRough at hr; push Not at hr
                rcases hr with ⟨p, hp, hpd, hple⟩; exact ⟨p, hp, hpd, hple⟩
              have h1 : |lambdaExp X t n * lambdaExp X u m| =
                  (if HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
                      HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart m)
                   then |lambdaExp X t n * lambdaExp X u m| else 0) := by
                rw [ite_eq_left (Or.inr hsp)]
              linarith
    · rw [ite_eq_right hnsq]
      linarith
  have hsum_split :
      (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      2 * K_h * C_fix * M_full * powerfulTail M +
      (2 * K_h * C_sm * M_full + 4 * C_tail) / L +
      (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
          HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| := by
    have h1 := Finset.sum_le_sum hsplit_pt
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at h1
    have h4 : (∑ n ∈ Finset.Icc 1 X, (if M < powerfulPart n then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat|) +
        (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * (if M < powerfulPart ((n : ℤ) + h).toNat then |lambdaExp X u ((n : ℤ) + h).toNat| else 0)) +
        (∑ n ∈ Finset.Icc 1 X, (if 1 < powerfulPart n ∧ powerfulPart n ≤ M ∧ IsRough ((X : ℝ) ^ ε) (squarefreePart n)
          then |lambdaExp X t n| else 0) * |lambdaExp X u ((n : ℤ) + h).toNat|) +
        (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n| * (if 1 < powerfulPart ((n : ℤ) + h).toNat ∧ powerfulPart ((n : ℤ) + h).toNat ≤ M ∧
            IsRough ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)
          then |lambdaExp X u ((n : ℤ) + h).toNat| else 0)) ≤
        (X : ℝ) * (2 * K_h * C_fix * M_full * powerfulTail M + (2 * K_h * C_sm * M_full + 4 * C_tail) / L) := by
      have hcomb4 := add_le_add (add_le_add (add_le_add hB_gtM_L hB_gtM_R) hB_sm_L) hB_sm_R
      refine hcomb4.trans_eq ?_
      dsimp only [K_h]; ring
    have hmul := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h4 _)) (inv_nonneg.mpr hXpos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hXpos.ne', one_mul] at hmul
    exact hmul
  have hpart1 : 2 * K_h * C_fix * M_full * powerfulTail M ≤ η / 4 := by
    calc 2 * K_h * C_fix * M_full * powerfulTail M
        ≤ K_M * powerfulTail M := mul_le_mul_of_nonneg_right (by dsimp only [K_M]; linarith) (powerfulTail_nonneg M)
      _ ≤ K_M * (η / (4 * K_M)) := mul_le_mul_of_nonneg_left hTailM.le hKM_pos.le
      _ = η / 4 := by field_simp [hKM_pos.ne']
  have hpart2 : (2 * K_h * C_sm * M_full + 4 * C_tail) / L ≤ η / 4 :=
    (div_le_div_of_nonneg_right (by dsimp only [K_L]; linarith) hLpos.le).trans hKL_div_L
  linarith

/-- **Theorem 2(b) for `λ_t` (`X^ε`-Rough Localization):**
Setting `δ = min(c₁ - 1/2, 1 - c₂) / 2000`, for every `0 < ε ≤ δ`, eventually for all `X` and
uniformly over `t, u ∈ [c₁, c₂]`, the normalized correlation sum over pairs where `n` or
`(n + h).toNat` is not `X^ε`-rough is `≤ C * (ε / δ)^{κ₀}`. -/
theorem lambdaExp_rough_localization {c₁ c₂ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) :
    let δ := min (c₁ - 1 / 2) (1 - c₂) / 2000
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ, c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
        (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ IsRough ((X : ℝ) ^ ε) n ∨ ¬ IsRough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat),
          |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
          C * (ε / δ) ^ kappaZero := by
  intro δ
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [lt_min (by linarith : (0 : ℝ) < c₁ - 1 / 2) (by linarith : (0 : ℝ) < 1 - c₂)]
  obtain ⟨C_sp, hCsp, hSp⟩ := lambdaExp_small_prime_bound h hh hc1 hc12 hc2
  have hNsq := lambdaExp_nonsquarefree_vanishing h hh hc1 hc12 hc2
  refine ⟨C_sp + 1, by linarith, fun ε hε0 hεδ => ?_⟩
  have hη : 0 < (ε / δ) ^ kappaZero := Real.rpow_pos_of_pos (div_pos hε0 hδ_pos) _
  filter_upwards [hSp ε hε0 hεδ, hNsq ((ε / δ) ^ kappaZero) hη] with X hX_sp hX_nsq t u ht1 ht2 hu1 hu2
  have hsub : (Finset.Icc 1 X).filter (fun n : ℕ =>
        ¬ IsRough ((X : ℝ) ^ ε) n ∨ ¬ IsRough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat) ⊆
      (Finset.Icc 1 X).filter (fun n : ℕ =>
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)) ∪
      (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hnr⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hsq : Squarefree n ∧ Squarefree ((n : ℤ) + h).toNat
    · left
      refine ⟨hI, ?_⟩
      rcases hnr with hnr1 | hnr2
      · left
        have h1 : squarefreePart n = n := by
          have hn0 : n ≠ 0 := hsq.1.ne_zero
          have hP := (powerfulPart_eq_one_iff_squarefree hn0).mpr hsq.1
          have hmul := powerfulPart_mul_squarefreePart hn0
          rw [hP, one_mul] at hmul; exact hmul
        rw [h1]; unfold IsRough at hnr1; push Not at hnr1
        rcases hnr1 with ⟨p, hp, hpd, hple⟩; exact ⟨p, hp, hpd, hple⟩
      · right
        have h1 : squarefreePart ((n : ℤ) + h).toNat = ((n : ℤ) + h).toNat := by
          have hm0 : ((n : ℤ) + h).toNat ≠ 0 := hsq.2.ne_zero
          have hP := (powerfulPart_eq_one_iff_squarefree hm0).mpr hsq.2
          have hmul := powerfulPart_mul_squarefreePart hm0
          rw [hP, one_mul] at hmul; exact hmul
        rw [h1]; unfold IsRough at hnr2; push Not at hnr2
        rcases hnr2 with ⟨p, hp, hpd, hple⟩; exact ⟨p, hp, hpd, hple⟩
    · right
      rw [not_and_or] at hsq
      exact ⟨hI, hsq⟩
  have hsum_le : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ IsRough ((X : ℝ) ^ ε) n ∨ ¬ IsRough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| ≤
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
          HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
    have hun := Finset.sum_union_inter
      (s₁ := (Finset.Icc 1 X).filter (fun n : ℕ =>
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat)))
      (s₂ := (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat))
      (f := fun n => |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|)
    have hinter : 0 ≤ ∑ n ∈ ((Finset.Icc 1 X).filter (fun n : ℕ =>
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart n) ∨
        HasSmallPrime ((X : ℝ) ^ ε) (squarefreePart ((n : ℤ) + h).toNat))) ∩
        ((Finset.Icc 1 X).filter (fun n : ℕ => ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat)),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hXnn : 0 ≤ (X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg X)
  have h1 := mul_le_mul_of_nonneg_left hsum_le hXnn
  rw [mul_add] at h1
  have h2 := hX_sp t u ht1 ht2 hu1 hu2
  have h3 := hX_nsq t u ht1 ht2 hu1 hu2
  calc (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ IsRough ((X : ℝ) ^ ε) n ∨ ¬ IsRough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat),
        |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|
      ≤ C_sp * (ε / δ) ^ kappaZero + (ε / δ) ^ kappaZero := h1.trans (add_le_add h2 h3)
    _ = (C_sp + 1) * (ε / δ) ^ kappaZero := by ring

/-- Pointwise domination of the piecewise-affine three-cutoff shell `shellB X a b t n`
by a bounded linear combination of `|λ_t|`, `|λ_b|`, `|λ_a|`. -/
private lemma abs_shellB_le {c₁ c₂ a b t : ℝ} (X n : ℕ)
    (ha1 : c₁ ≤ a) (hab : a < b) (hb2 : b ≤ c₂) (ht1 : c₁ ≤ t) (ht2 : t ≤ c₂) :
    |shellB X a b t n| ≤
      (1 + (c₂ - c₁) / (b - a)) * (|lambdaExp X t n| + |lambdaExp X b n| + |lambdaExp X a n|) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hK : 1 ≤ 1 + (c₂ - c₁) / (b - a) := by
    have : 0 ≤ (c₂ - c₁) / (b - a) := div_nonneg (by linarith) hba.le
    linarith
  have hc1 : |(t - a) / (b - a)| ≤ 1 + (c₂ - c₁) / (b - a) := by
    rw [abs_div, abs_of_pos hba]
    have hta : |t - a| ≤ c₂ - c₁ := abs_le.mpr ⟨by linarith, by linarith⟩
    have := div_le_div_of_nonneg_right hta hba.le
    linarith
  have hc2 : |(t - b) / (b - a)| ≤ 1 + (c₂ - c₁) / (b - a) := by
    rw [abs_div, abs_of_pos hba]
    have htb : |t - b| ≤ c₂ - c₁ := abs_le.mpr ⟨by linarith, by linarith⟩
    have := div_le_div_of_nonneg_right htb hba.le
    linarith
  unfold shellB
  calc |lambdaExp X t n - (t - a) / (b - a) * lambdaExp X b n + (t - b) / (b - a) * lambdaExp X a n|
      ≤ |lambdaExp X t n - (t - a) / (b - a) * lambdaExp X b n| +
          |(t - b) / (b - a) * lambdaExp X a n| := abs_add_le _ _
    _ ≤ (|lambdaExp X t n| + |(t - a) / (b - a) * lambdaExp X b n|) +
          |(t - b) / (b - a) * lambdaExp X a n| := add_le_add_left (abs_sub _ _) _
    _ = |lambdaExp X t n| + |(t - a) / (b - a)| * |lambdaExp X b n| +
          |(t - b) / (b - a)| * |lambdaExp X a n| := by rw [abs_mul, abs_mul]
    _ ≤ (1 + (c₂ - c₁) / (b - a)) * |lambdaExp X t n| +
          (1 + (c₂ - c₁) / (b - a)) * |lambdaExp X b n| +
          (1 + (c₂ - c₁) / (b - a)) * |lambdaExp X a n| :=
        add_le_add (add_le_add (le_mul_of_one_le_left (abs_nonneg _) hK)
          (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right hc2 (abs_nonneg _))
    _ = (1 + (c₂ - c₁) / (b - a)) * (|lambdaExp X t n| + |lambdaExp X b n| + |lambdaExp X a n|) := by ring

/-- Pointwise transfer of any nonnegative sum over `S` from `lambdaExp` to `shellB`. -/
private lemma sum_abs_shellB_le {c₁ c₂ a b t u : ℝ} {X : ℕ} {h : ℤ} {S : Finset ℕ} {B : ℝ}
    (ha1 : c₁ ≤ a) (hab : a < b) (hb2 : b ≤ c₂)
    (ht1 : c₁ ≤ t) (ht2 : t ≤ c₂) (hu1 : c₁ ≤ u) (hu2 : u ≤ c₂)
    (hB : ∀ r₁ r₂ : ℝ, c₁ ≤ r₁ → r₁ ≤ c₂ → c₁ ≤ r₂ → r₂ ≤ c₂ →
      ∑ n ∈ S, |lambdaExp X r₁ n * lambdaExp X r₂ ((n : ℤ) + h).toNat| ≤ B) :
    ∑ n ∈ S, |shellB X a b t n * shellB X a b u ((n : ℤ) + h).toNat| ≤
      9 * (1 + (c₂ - c₁) / (b - a)) ^ 2 * B := by
  set K : ℝ := 1 + (c₂ - c₁) / (b - a)
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ (c₂ - c₁) / (b - a) := div_nonneg (by linarith) (sub_pos.mpr hab).le
    dsimp only [K]; linarith
  have hpt : ∀ n ∈ S, |shellB X a b t n * shellB X a b u ((n : ℤ) + h).toNat| ≤
      K ^ 2 *
        ((|lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| +
          |lambdaExp X t n * lambdaExp X b ((n : ℤ) + h).toNat| +
          |lambdaExp X t n * lambdaExp X a ((n : ℤ) + h).toNat|) +
         (|lambdaExp X b n * lambdaExp X u ((n : ℤ) + h).toNat| +
          |lambdaExp X b n * lambdaExp X b ((n : ℤ) + h).toNat| +
          |lambdaExp X b n * lambdaExp X a ((n : ℤ) + h).toNat|) +
         (|lambdaExp X a n * lambdaExp X u ((n : ℤ) + h).toNat| +
          |lambdaExp X a n * lambdaExp X b ((n : ℤ) + h).toNat| +
          |lambdaExp X a n * lambdaExp X a ((n : ℤ) + h).toNat|)) := by
    intro n _
    rw [abs_mul]
    have h1 := abs_shellB_le X n ha1 hab hb2 ht1 ht2
    have h2 := abs_shellB_le X ((n : ℤ) + h).toNat ha1 hab hb2 hu1 hu2
    have hmul := mul_le_mul h1 h2 (abs_nonneg _)
      (mul_nonneg hK_nn (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)))
    refine hmul.trans_eq ?_
    simp only [abs_mul]; ring
  calc ∑ n ∈ S, |shellB X a b t n * shellB X a b u ((n : ℤ) + h).toNat|
      ≤ ∑ n ∈ S, K ^ 2 *
          ((|lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat| +
            |lambdaExp X t n * lambdaExp X b ((n : ℤ) + h).toNat| +
            |lambdaExp X t n * lambdaExp X a ((n : ℤ) + h).toNat|) +
           (|lambdaExp X b n * lambdaExp X u ((n : ℤ) + h).toNat| +
            |lambdaExp X b n * lambdaExp X b ((n : ℤ) + h).toNat| +
            |lambdaExp X b n * lambdaExp X a ((n : ℤ) + h).toNat|) +
           (|lambdaExp X a n * lambdaExp X u ((n : ℤ) + h).toNat| +
            |lambdaExp X a n * lambdaExp X b ((n : ℤ) + h).toNat| +
            |lambdaExp X a n * lambdaExp X a ((n : ℤ) + h).toNat|)) := Finset.sum_le_sum hpt
    _ = K ^ 2 *
          (((∑ n ∈ S, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
            (∑ n ∈ S, |lambdaExp X t n * lambdaExp X b ((n : ℤ) + h).toNat|) +
            (∑ n ∈ S, |lambdaExp X t n * lambdaExp X a ((n : ℤ) + h).toNat|)) +
           ((∑ n ∈ S, |lambdaExp X b n * lambdaExp X u ((n : ℤ) + h).toNat|) +
            (∑ n ∈ S, |lambdaExp X b n * lambdaExp X b ((n : ℤ) + h).toNat|) +
            (∑ n ∈ S, |lambdaExp X b n * lambdaExp X a ((n : ℤ) + h).toNat|)) +
           ((∑ n ∈ S, |lambdaExp X a n * lambdaExp X u ((n : ℤ) + h).toNat|) +
            (∑ n ∈ S, |lambdaExp X a n * lambdaExp X b ((n : ℤ) + h).toNat|) +
            (∑ n ∈ S, |lambdaExp X a n * lambdaExp X a ((n : ℤ) + h).toNat|))) := by
        rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]
    _ ≤ K ^ 2 * (9 * B) := by
        have h9 :
            ((∑ n ∈ S, |lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat|) +
             (∑ n ∈ S, |lambdaExp X t n * lambdaExp X b ((n : ℤ) + h).toNat|) +
             (∑ n ∈ S, |lambdaExp X t n * lambdaExp X a ((n : ℤ) + h).toNat|)) +
            ((∑ n ∈ S, |lambdaExp X b n * lambdaExp X u ((n : ℤ) + h).toNat|) +
             (∑ n ∈ S, |lambdaExp X b n * lambdaExp X b ((n : ℤ) + h).toNat|) +
             (∑ n ∈ S, |lambdaExp X b n * lambdaExp X a ((n : ℤ) + h).toNat|)) +
            ((∑ n ∈ S, |lambdaExp X a n * lambdaExp X u ((n : ℤ) + h).toNat|) +
             (∑ n ∈ S, |lambdaExp X a n * lambdaExp X b ((n : ℤ) + h).toNat|) +
             (∑ n ∈ S, |lambdaExp X a n * lambdaExp X a ((n : ℤ) + h).toNat|)) ≤ 9 * B := by
          have ha2 : a ≤ c₂ := hab.le.trans hb2
          have hb1 : c₁ ≤ b := ha1.trans hab.le
          linarith [hB t u ht1 ht2 hu1 hu2, hB t b ht1 ht2 hb1 hb2, hB t a ht1 ht2 ha1 ha2,
                    hB b u hb1 hb2 hu1 hu2, hB b b hb1 hb2 hb1 hb2, hB b a hb1 hb2 ha1 ha2,
                    hB a u ha1 ha2 hu1 hu2, hB a b ha1 ha2 hb1 hb2, hB a a ha1 ha2 ha1 ha2]
        exact mul_le_mul_of_nonneg_left h9 (sq_nonneg K)
    _ = 9 * K ^ 2 * B := by ring

/-- **Theorem 2(a) (`O_h(X)` Absolute Shell Correlation):**
For `1/2 < c₁ ≤ a < b ≤ c₂ < 1` and `h ≠ 0`, `∑_{1 ≤ n ≤ X} |B_{a,b,t}(n) B_{a,b,u}((n+h).toNat)| ≤ C * X`. -/
theorem shell_abs_correlation_bound {c₁ c₂ a b : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (ha1 : c₁ ≤ a) (hab : a < b) (hb2 : b ≤ c₂) (hc2 : c₂ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |shellB X a b t n * shellB X a b u ((n : ℤ) + h).toNat| ≤ C * (X : ℝ) := by
  have hc12 : c₁ ≤ c₂ := ha1.trans (hab.le.trans hb2)
  obtain ⟨C₀, hC₀, hAbs⟩ := abs_twin_correlation_bound h hh hc1 hc12 hc2
  set K : ℝ := 1 + (c₂ - c₁) / (b - a)
  have hK_pos : 0 < K := by
    have : 0 ≤ (c₂ - c₁) / (b - a) := div_nonneg (by linarith) (sub_pos.mpr hab).le
    dsimp only [K]; linarith
  refine ⟨9 * K ^ 2 * C₀, by positivity, fun X hX2 t u ht1 ht2 hu1 hu2 => ?_⟩
  have h1 := sum_abs_shellB_le ha1 hab hb2 ht1 ht2 hu1 hu2
    (fun r₁ r₂ hr1 hr2 hs1 hs2 => hAbs X hX2 r₁ r₂ hr1 hr2 hs1 hs2)
  linarith

/-- **Theorem 2(b) (`X^ε`-Rough Localization for Divisor Shells):**
For `1/2 < c₁ ≤ a < b ≤ c₂ < 1`, `h ≠ 0`, and `δ = min(c₁ - 1/2, 1 - c₂) / 2000`,
the normalized shell correlation over non-`X^ε`-rough pairs is `≤ C * (ε / δ)^{κ₀}` eventually. -/
theorem shell_rough_localization {c₁ c₂ a b : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (ha1 : c₁ ≤ a) (hab : a < b) (hb2 : b ≤ c₂) (hc2 : c₂ < 1) :
    let δ := min (c₁ - 1 / 2) (1 - c₂) / 2000
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ, c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
        (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ IsRough ((X : ℝ) ^ ε) n ∨ ¬ IsRough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat),
          |shellB X a b t n * shellB X a b u ((n : ℤ) + h).toNat| ≤
          C * (ε / δ) ^ kappaZero := by
  intro δ
  have hc12 : c₁ ≤ c₂ := ha1.trans (hab.le.trans hb2)
  obtain ⟨C₀, hC₀, hRough⟩ := lambdaExp_rough_localization h hh hc1 hc12 hc2
  set K : ℝ := 1 + (c₂ - c₁) / (b - a)
  have hK_pos : 0 < K := by
    have : 0 ≤ (c₂ - c₁) / (b - a) := div_nonneg (by linarith) (sub_pos.mpr hab).le
    dsimp only [K]; linarith
  refine ⟨9 * K ^ 2 * C₀, by positivity, fun ε hε0 hεδ => ?_⟩
  filter_upwards [hRough ε hε0 hεδ, Filter.eventually_ge_atTop 1] with X hX_r hX1 t u ht1 ht2 hu1 hu2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hB : ∀ r₁ r₂ : ℝ, c₁ ≤ r₁ → r₁ ≤ c₂ → c₁ ≤ r₂ → r₂ ≤ c₂ →
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ IsRough ((X : ℝ) ^ ε) n ∨ ¬ IsRough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat),
        |lambdaExp X r₁ n * lambdaExp X r₂ ((n : ℤ) + h).toNat| ≤
        (X : ℝ) * (C₀ * (ε / δ) ^ kappaZero) := by
    intro r₁ r₂ hr1 hr2 hs1 hs2
    have h1 := hX_r r₁ r₂ hr1 hr2 hs1 hs2
    have h2 := mul_le_mul_of_nonneg_left h1 hXpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hXpos.ne', one_mul] at h2
  have hsum := sum_abs_shellB_le ha1 hab hb2 ht1 ht2 hu1 hu2 hB
  have hK_eq : 1 + (c₂ - c₁) / (b - a) = K := rfl
  rw [hK_eq] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hXpos.le)
  refine hmul.trans_eq ?_
  field_simp [hXpos.ne']

/-- **Theorem 2(c) (Non-Squarefree Vanishing for Divisor Shells):**
The normalized shell correlation over non-squarefree pairs vanishes uniformly over `t, u ∈ [c₁, c₂]`. -/
theorem shell_nonsquarefree_vanishing {c₁ c₂ a b : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (ha1 : c₁ ≤ a) (hab : a < b) (hb2 : b ≤ c₂) (hc2 : c₂ < 1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat),
        |shellB X a b t n * shellB X a b u ((n : ℤ) + h).toNat| ≤ η := by
  intro η hη
  have hc12 : c₁ ≤ c₂ := ha1.trans (hab.le.trans hb2)
  set K : ℝ := 1 + (c₂ - c₁) / (b - a)
  have hK_pos : 0 < K := by
    have : 0 ≤ (c₂ - c₁) / (b - a) := div_nonneg (by linarith) (sub_pos.mpr hab).le
    dsimp only [K]; linarith
  have hNsq := lambdaExp_nonsquarefree_vanishing h hh hc1 hc12 hc2 (η / (9 * K ^ 2)) (by positivity)
  filter_upwards [hNsq, Filter.eventually_ge_atTop 1] with X hX_n hX1 t u ht1 ht2 hu1 hu2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hB : ∀ r₁ r₂ : ℝ, c₁ ≤ r₁ → r₁ ≤ c₂ → c₁ ≤ r₂ → r₂ ≤ c₂ →
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat),
        |lambdaExp X r₁ n * lambdaExp X r₂ ((n : ℤ) + h).toNat| ≤
        (X : ℝ) * (η / (9 * K ^ 2)) := by
    intro r₁ r₂ hr1 hr2 hs1 hs2
    have h1 := hX_n r₁ r₂ hr1 hr2 hs1 hs2
    have h2 := mul_le_mul_of_nonneg_left h1 hXpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hXpos.ne', one_mul] at h2
  have hsum := sum_abs_shellB_le ha1 hab hb2 ht1 ht2 hu1 hu2 hB
  have hK_eq : 1 + (c₂ - c₁) / (b - a) = K := rfl
  rw [hK_eq] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hXpos.le)
  refine hmul.trans_eq ?_
  field_simp [hXpos.ne', hK_pos.ne']

/-! ### Section 4: Theorem 3 — Cutoff Regularity and Threshold Bridging From Either Side -/

/-- Normalized two-parameter shifted correlation
`M_X(t, u) = X⁻¹ ∑_{1 ≤ n ≤ X} λ_t(n) λ_u((n + h).toNat)`. -/
noncomputable def mixedCorrelation (h : ℤ) (X : ℕ) (t u : ℝ) : ℝ :=
  (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, lambdaExp X t n * lambdaExp X u ((n : ℤ) + h).toNat

/-- Diagonal shifted correlation discrepancy against a target constant `c_const` (e.g., `𝔖(h)`):
`D_X(t) = X⁻¹ ∑_{1 ≤ n ≤ X} λ_t(n) λ_t((n + h).toNat) - c_const`. -/
noncomputable def discrepancy (h : ℤ) (c_const : ℝ) (X : ℕ) (t : ℝ) : ℝ :=
  mixedCorrelation h X t t - c_const

/-- **Theorem 3(1) (Quantitative Hölder Regularity of the Diagonal Discrepancy):**
Uniformly on `[c₁, c₂] ⊂ (1/2, 1)` for every `0 < ρ < γ₀ = 3/2 - √2` and every `X ≥ 2`,
`|D_X(t) - D_X(s)| ≤ C * ((log X)⁻¹ + |t - s|)^ρ`. -/
theorem discrepancy_holder_bound {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0) (c_const : ℝ)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ →
      |discrepancy h c_const X t - discrepancy h c_const X s| ≤
        C * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by
  obtain ⟨C_L, hCL, hLeft⟩ := holder_single_shift_bound h hh hc1 hc12 hc2 hρ0 hρ1
  obtain ⟨C_R, hCR, hRight⟩ := holder_single_shift_right_bound h hh hc1 hc12 hc2 hρ0 hρ1
  refine ⟨C_L + C_R, add_pos hCL hCR, fun X hX2 s t hs1 hs2 ht1 ht2 => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hdiff_eq : discrepancy h c_const X t - discrepancy h c_const X s =
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        ((lambdaExp X t n - lambdaExp X s n) * lambdaExp X t ((n : ℤ) + h).toNat +
         lambdaExp X s n * (lambdaExp X t ((n : ℤ) + h).toNat - lambdaExp X s ((n : ℤ) + h).toNat)) := by
    unfold discrepancy mixedCorrelation
    rw [sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hXpos)]
  have hL := hLeft X hX2 s t t hs1 hs2 ht1 ht2 ht1 ht2
  have hR := hRight X hX2 s s t hs1 hs2 hs1 hs2 ht1 ht2
  have htri : |∑ n ∈ Finset.Icc 1 X,
        ((lambdaExp X t n - lambdaExp X s n) * lambdaExp X t ((n : ℤ) + h).toNat +
         lambdaExp X s n * (lambdaExp X t ((n : ℤ) + h).toNat - lambdaExp X s ((n : ℤ) + h).toNat))| ≤
      (C_L + C_R) * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 X,
            |(lambdaExp X t n - lambdaExp X s n) * lambdaExp X t ((n : ℤ) + h).toNat +
             lambdaExp X s n * (lambdaExp X t ((n : ℤ) + h).toNat - lambdaExp X s ((n : ℤ) + h).toNat)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 X,
            (|lambdaExp X t n - lambdaExp X s n| * |lambdaExp X t ((n : ℤ) + h).toNat| +
             |lambdaExp X s n| * |lambdaExp X t ((n : ℤ) + h).toNat - lambdaExp X s ((n : ℤ) + h).toNat|) := by
          refine Finset.sum_le_sum fun n _ => ?_
          calc _ ≤ |(lambdaExp X t n - lambdaExp X s n) * lambdaExp X t ((n : ℤ) + h).toNat| +
                   |lambdaExp X s n * (lambdaExp X t ((n : ℤ) + h).toNat - lambdaExp X s ((n : ℤ) + h).toNat)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
      _ = (∑ n ∈ Finset.Icc 1 X, |lambdaExp X t n - lambdaExp X s n| * |lambdaExp X t ((n : ℤ) + h).toNat|) +
          (∑ n ∈ Finset.Icc 1 X, |lambdaExp X s n| * |lambdaExp X t ((n : ℤ) + h).toNat - lambdaExp X s ((n : ℤ) + h).toNat|) :=
          Finset.sum_add_distrib
      _ ≤ C_L * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ +
          C_R * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := add_le_add hL hR
      _ = (C_L + C_R) * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by ring
  calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 X,
          ((lambdaExp X t n - lambdaExp X s n) * lambdaExp X t ((n : ℤ) + h).toNat +
           lambdaExp X s n * (lambdaExp X t ((n : ℤ) + h).toNat - lambdaExp X s ((n : ℤ) + h).toNat))|
      ≤ (X : ℝ)⁻¹ * ((C_L + C_R) * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hXpos.le)
    _ = (C_L + C_R) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ := by field_simp [hXpos.ne']

/-- **Theorem 3(2a) (Quantitative Uniform Threshold Bridging Bound):**
If `t₀ ∈ (c₁, c₂) ⊂ (1/2, 1)` and `D_X(s) → 0` for every fixed `s ∈ [c₁, t₀)`, then for every
`0 < ρ < γ₀` there exists `C > 0` such that for every `0 < d ≤ min(t₀ - c₁, c₂ - t₀)`,
eventually `sup_{|t - t₀| ≤ d} |D_X(t)| ≤ C * d^ρ`. -/
theorem threshold_bridge_uniform_bound {c₁ c₂ t₀ ρ : ℝ} (h : ℤ) (hh : h ≠ 0) (c_const : ℝ)
    (hc1 : (1 : ℝ) / 2 < c₁) (ht0_lo : c₁ < t₀) (ht0_hi : t₀ < c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero)
    (hInterior : ∀ s : ℝ, c₁ ≤ s → s < t₀ →
      Tendsto (fun X : ℕ => discrepancy h c_const X s) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ min (t₀ - c₁) (c₂ - t₀) →
      ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t - t₀| ≤ d →
        |discrepancy h c_const X t| ≤ C * d ^ ρ := by
  have hc12 : c₁ ≤ c₂ := (lt_trans ht0_lo ht0_hi).le
  obtain ⟨C_H, hCH, hHold⟩ := discrepancy_holder_bound h hh c_const hc1 hc12 hc2 hρ0 hρ1
  let C : ℝ := 2 ^ ρ * C_H + 1
  have hC_pos : 0 < C := by
    have : 0 < (2 : ℝ) ^ ρ * C_H := mul_pos (Real.rpow_pos_of_pos two_pos _) hCH
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun d hd0 hd_le => ?_⟩
  set s : ℝ := t₀ - d / 2
  have hd_lo : d ≤ t₀ - c₁ := hd_le.trans (min_le_left _ _)
  have hd_hi : d ≤ c₂ - t₀ := hd_le.trans (min_le_right _ _)
  have hs1 : c₁ ≤ s := by dsimp only [s]; linarith
  have hs_lt : s < t₀ := by dsimp only [s]; linarith
  have hs2 : s ≤ c₂ := hs_lt.le.trans ht0_hi.le
  have hEv_s : ∀ᶠ X : ℕ in atTop, |discrepancy h c_const X s| < d ^ ρ := by
    have h1 := (Metric.tendsto_atTop.mp (hInterior s hs1 hs_lt)) (d ^ ρ) (Real.rpow_pos_of_pos hd0 _)
    rcases h1 with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun X hX => ?_⟩
    have h2 := hN X hX
    rwa [Real.dist_eq, sub_zero] at h2
  have hEv_L : ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ (Real.log (X : ℝ))⁻¹ ≤ d / 2 := by
    refine Filter.eventually_atTop.mpr ⟨max 2 (Nat.ceil (Real.exp (2 / d)) + 1), fun X hX => ?_⟩
    have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
    have hXexp : Real.exp (2 / d) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (2 / d)) ≤ X))
    have hL_ge : 2 / d ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
    have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (div_pos two_pos hd0) hL_ge
    refine ⟨hX2, ?_⟩
    calc (Real.log (X : ℝ))⁻¹ ≤ (2 / d)⁻¹ := inv_anti₀ (div_pos two_pos hd0) hL_ge
      _ = d / 2 := inv_div 2 d
  filter_upwards [hEv_s, hEv_L] with X hXs ⟨hX2, hXL⟩ t ht_d
  have ht1 : c₁ ≤ t := by linarith [(abs_le.mp ht_d).1]
  have ht2 : t ≤ c₂ := by linarith [(abs_le.mp ht_d).2]
  have hts : |t - s| ≤ (3 : ℝ) / 2 * d := by
    have h1 : t - s = (t - t₀) + d / 2 := by dsimp only [s]; ring
    rw [h1]
    calc |(t - t₀) + d / 2| ≤ |t - t₀| + |d / 2| := abs_add_le _ _
      _ = |t - t₀| + d / 2 := by rw [abs_of_pos (half_pos hd0)]
      _ ≤ (3 : ℝ) / 2 * d := by linarith
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmod_le : ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ ≤ (2 : ℝ) ^ ρ * d ^ ρ := by
    calc ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ
        ≤ (2 * d) ^ ρ := Real.rpow_le_rpow (add_nonneg (inv_nonneg.mpr hL_pos.le) (abs_nonneg _)) (by linarith) hρ0.le
      _ = (2 : ℝ) ^ ρ * d ^ ρ := Real.mul_rpow (by norm_num) hd0.le
  have hdiff := hHold X hX2 s t hs1 hs2 ht1 ht2
  calc |discrepancy h c_const X t|
      = |(discrepancy h c_const X t - discrepancy h c_const X s) + discrepancy h c_const X s| := by ring_nf
    _ ≤ |discrepancy h c_const X t - discrepancy h c_const X s| + |discrepancy h c_const X s| := abs_add_le _ _
    _ ≤ C_H * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ + d ^ ρ := add_le_add hdiff hXs.le
    _ ≤ C_H * ((2 : ℝ) ^ ρ * d ^ ρ) + d ^ ρ := add_le_add_left (mul_le_mul_of_nonneg_left hmod_le hCH.le) _
    _ = C * d ^ ρ := by dsimp only [C]; ring

/-- **Theorem 3(2b) (Automatic Threshold Bridging From Either Side):**
If `t₀ ∈ (1/2, 1)` and `D_X(s) → 0` for every fixed `s ∈ (1/2, t₀)`, then `D_X(t_X) → 0`
for **every** sequence `t_X → t₀` (whether approaching `t₀` from below, from above, or oscillating). -/
theorem threshold_bridge_tendsto {t₀ : ℝ} (h : ℤ) (hh : h ≠ 0) (c_const : ℝ)
    (ht0_lo : (1 : ℝ) / 2 < t₀) (ht0_hi : t₀ < 1)
    (hInterior : ∀ s : ℝ, (1 : ℝ) / 2 < s → s < t₀ →
      Tendsto (fun X : ℕ => discrepancy h c_const X s) atTop (𝓝 0))
    {t_seq : ℕ → ℝ} (ht_seq : Tendsto t_seq atTop (𝓝 t₀)) :
    Tendsto (fun X : ℕ => discrepancy h c_const X (t_seq X)) atTop (𝓝 0) := by
  set c₁ : ℝ := (1 / 2 + t₀) / 2
  set c₂ : ℝ := (t₀ + 1) / 2
  have hc1 : (1 : ℝ) / 2 < c₁ := by dsimp only [c₁]; linarith
  have hc1_t0 : c₁ < t₀ := by dsimp only [c₁]; linarith
  have ht0_c2 : t₀ < c₂ := by dsimp only [c₂]; linarith
  have hc2 : c₂ < 1 := by dsimp only [c₂]; linarith
  obtain ⟨C, hC, hBridge⟩ := threshold_bridge_uniform_bound (ρ := kappaZero) h hh c_const
    hc1 hc1_t0 ht0_c2 hc2 kappaZero_pos (by unfold kappaZero; linarith [gammaZero_pos])
    (fun s hs1 hs2 => hInterior s (lt_of_lt_of_le hc1 hs1) hs2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set d_max : ℝ := min (t₀ - c₁) (c₂ - t₀)
  have hd_max_pos : 0 < d_max := lt_min (by linarith) (by linarith)
  set d : ℝ := min d_max ((ε / (2 * C)) ^ (kappaZero⁻¹))
  have hd_pos : 0 < d := lt_min hd_max_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hd_le_max : d ≤ d_max := min_le_left _ _
  have hCd_lt : C * d ^ kappaZero < ε := by
    have h1 : d ^ kappaZero ≤ ε / (2 * C) := by
      calc d ^ kappaZero ≤ ((ε / (2 * C)) ^ (kappaZero⁻¹)) ^ kappaZero :=
            Real.rpow_le_rpow hd_pos.le (min_le_right _ _) kappaZero_pos.le
        _ = ε / (2 * C) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ kappaZero_pos.ne', Real.rpow_one]
    calc C * d ^ kappaZero ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = ε / 2 := by field_simp [hC.ne']
      _ < ε := by linarith
  have hEv_seq : ∀ᶠ X : ℕ in atTop, |t_seq X - t₀| ≤ d := by
    rcases (Metric.tendsto_atTop.mp ht_seq) d hd_pos with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun X hX => ?_⟩
    have h1 := hN X hX; rw [Real.dist_eq] at h1; exact h1.le
  have hEv : ∀ᶠ X : ℕ in atTop, |discrepancy h c_const X (t_seq X)| < ε := by
    filter_upwards [hBridge d hd_pos hd_le_max, hEv_seq] with X hXb hXt
    exact (hXb (t_seq X) hXt).trans_lt hCd_lt
  rcases Filter.eventually_atTop.mp hEv with ⟨N, hN⟩
  refine ⟨N, fun X hX => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hN X hX

/-- **Theorem 3(3a) (Mixed-Rectangle Second-Difference `2ρ`-Hölder Bound):**
Uniformly for `[c₁, c₂] ⊂ (1/2, 1)`, fixed `h ≠ 0`, `0 < ρ < γ₀`, `X ≥ 2`, and `s, t, u, v ∈ [c₁, c₂]`,
`|(M_X(t, v) - M_X(s, v)) - (M_X(t, u) - M_X(s, u))| ≤ C * (((log X)⁻¹ + |t - s|) * ((log X)⁻¹ + |v - u|))^ρ`. -/
theorem mixed_rectangle_holder_bound {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t u v : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ → c₁ ≤ v → v ≤ c₂ →
      |(mixedCorrelation h X t v - mixedCorrelation h X s v) -
       (mixedCorrelation h X t u - mixedCorrelation h X s u)| ≤
        C * (((Real.log (X : ℝ))⁻¹ + |t - s|) * ((Real.log (X : ℝ))⁻¹ + |v - u|)) ^ ρ := by
  obtain ⟨C, hC, hDbl⟩ := holder_double_shift_bound h hh hc1 hc12 hc2 hρ0 hρ1
  refine ⟨C, hC, fun X hX2 s t u v hs1 hs2 ht1 ht2 hu1 hu2 hv1 hv2 => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hid : (mixedCorrelation h X t v - mixedCorrelation h X s v) -
      (mixedCorrelation h X t u - mixedCorrelation h X s u) =
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        (lambdaExp X t n - lambdaExp X s n) *
        (lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat) := by
    unfold mixedCorrelation
    simp only [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hXpos)]
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans (hDbl X hX2 s t u v hs1 hs2 ht1 ht2 hu1 hu2 hv1 hv2)
  calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 X,
          (lambdaExp X t n - lambdaExp X s n) *
          (lambdaExp X v ((n : ℤ) + h).toNat - lambdaExp X u ((n : ℤ) + h).toNat)|
      ≤ (X : ℝ)⁻¹ * (C * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) * ((Real.log (X : ℝ))⁻¹ + |v - u|)) ^ ρ) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hXpos.le)
    _ = C * (((Real.log (X : ℝ))⁻¹ + |t - s|) * ((Real.log (X : ℝ))⁻¹ + |v - u|)) ^ ρ := by
        field_simp [hXpos.ne']

/-- **Theorem 3(3b) (Mixed-Rectangle `d^{2ρ}` Diagonal Reduction):**
For `s, t ∈ [c₁, c₂]`, `D_X(t)` differs from the asymmetric cross-combination
`(M_X(t, s) - c) + (M_X(s, t) - c) - D_X(s)` by at most `C * ((log X)⁻¹ + |t - s|)^{2ρ}`.
In particular, whenever `t₀ ∈ (c₁, c₂)` and `D_X(s) → 0` for fixed `s ∈ [c₁, t₀)`, the diagonal
discrepancy on `|t - t₀| ≤ d` is bounded by the two asymmetric cross-discrepancies plus `O(d^{2ρ})`. -/
theorem threshold_bridge_mixed_rectangle_bound {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0) (c_const : ℝ)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ →
      |discrepancy h c_const X t -
        ((mixedCorrelation h X t s - c_const) + (mixedCorrelation h X s t - c_const) -
          discrepancy h c_const X s)| ≤
        C * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ (2 * ρ) := by
  obtain ⟨C, hC, hRect⟩ := mixed_rectangle_holder_bound h hh hc1 hc12 hc2 hρ0 hρ1
  refine ⟨C, hC, fun X hX2 s t hs1 hs2 ht1 ht2 => ?_⟩
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hM_nn : 0 ≤ (Real.log (X : ℝ))⁻¹ + |t - s| := add_nonneg (inv_nonneg.mpr hL_pos.le) (abs_nonneg _)
  have h1 := hRect X hX2 s t s t hs1 hs2 ht1 ht2 hs1 hs2 ht1 ht2
  have h_alg : discrepancy h c_const X t -
      ((mixedCorrelation h X t s - c_const) + (mixedCorrelation h X s t - c_const) -
        discrepancy h c_const X s) =
      (mixedCorrelation h X t t - mixedCorrelation h X s t) -
      (mixedCorrelation h X t s - mixedCorrelation h X s s) := by
    unfold discrepancy; ring
  rw [h_alg]
  refine h1.trans_eq ?_
  rw [Real.mul_rpow hM_nn hM_nn, ← Real.rpow_add (add_pos_of_pos_of_nonneg (inv_pos.mpr hL_pos) (abs_nonneg _)),
    show ρ + ρ = 2 * ρ by ring]

end TruncatedMangoldtHolder
