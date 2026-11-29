import TruncatedMangoldtHolder

/-!
# Formal Solution: Quantitative Hölder Regularity and Rough Localization for Truncated von Mangoldt Correlations

This file proves the exact Mathlib-only theorem statements of `Challenge/Basic.lean`
from `TruncatedMangoldtHolder` with zero `sorry` and strictly Lean's three standard axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

namespace TruncatedMangoldtHolder.Challenge

open scoped BigOperators
open Classical Filter Topology

/-- Proof of `Challenge.abs_correlation_and_holder_continuity` (Theorem 1). -/
theorem abs_correlation_and_holder_continuity {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < (3 : ℝ) / 2 - Real.sqrt 2) :
    let lam (X : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
      ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ u),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((X : ℝ) ^ u / (d : ℝ))
    -- (1) O_h(X) absolute twin correlation
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |lam X t n * lam X u ((n : ℤ) + h).toNat| ≤ C * (X : ℝ)) ∧
    -- (2) Single-shift quantitative Hölder continuity (left cutoff)
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t u : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |lam X t n - lam X s n| * |lam X u ((n : ℤ) + h).toNat| ≤
        C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) ∧
    -- (3) Single-shift quantitative Hölder continuity (right cutoff)
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ t u v : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ → c₁ ≤ v → v ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |lam X t n| * |lam X v ((n : ℤ) + h).toNat - lam X u ((n : ℤ) + h).toNat| ≤
        C * (X : ℝ) * ((Real.log (X : ℝ))⁻¹ + |v - u|) ^ ρ) ∧
    -- (4) Simultaneous double-shift quantitative Hölder continuity
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t u v : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ → c₁ ≤ v → v ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X,
          |(lam X t n - lam X s n) * (lam X v ((n : ℤ) + h).toNat - lam X u ((n : ℤ) + h).toNat)| ≤
        C * (X : ℝ) * (((Real.log (X : ℝ))⁻¹ + |t - s|) * ((Real.log (X : ℝ))⁻¹ + |v - u|)) ^ ρ) := by
  have hlam : ∀ (X : ℕ) (u : ℝ) (n : ℕ),
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ u),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((X : ℝ) ^ u / (d : ℝ))) =
      TruncatedMangoldtHolder.lambdaExp X u n := fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hlam] using TruncatedMangoldtHolder.abs_twin_correlation_bound h hh hc1 hc12 hc2
  · simpa only [hlam] using TruncatedMangoldtHolder.holder_single_shift_bound h hh hc1 hc12 hc2 hρ0 hρ1
  · simpa only [hlam] using TruncatedMangoldtHolder.holder_single_shift_right_bound h hh hc1 hc12 hc2 hρ0 hρ1
  · simpa only [hlam] using TruncatedMangoldtHolder.holder_double_shift_bound h hh hc1 hc12 hc2 hρ0 hρ1

/-- Proof of `Challenge.rough_squarefree_localization` (Theorem 2). -/
theorem rough_squarefree_localization {c₁ c₂ a b : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (ha1 : c₁ ≤ a) (hab : a < b) (hb2 : b ≤ c₂) (hc2 : c₂ < 1) :
    let lam (X : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
      ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ u),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((X : ℝ) ^ u / (d : ℝ))
    let shell (X : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
      lam X t n - ((t - a) / (b - a)) * lam X b n + ((t - b) / (b - a)) * lam X a n
    let rough (y : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → y < (p : ℝ)
    let δ : ℝ := min (c₁ - 1 / 2) (1 - c₂) / 2000
    let κ₀ : ℝ := ((3 : ℝ) / 2 - Real.sqrt 2) / 2
    -- (1) X^ε-rough localization for λ_t
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ, c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
        (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ rough ((X : ℝ) ^ ε) n ∨ ¬ rough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat),
          |lam X t n * lam X u ((n : ℤ) + h).toNat| ≤ C * (ε / δ) ^ κ₀) ∧
    -- (2) Uniform non-squarefree vanishing for λ_t
    (∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat),
        |lam X t n * lam X u ((n : ℤ) + h).toNat| ≤ η) ∧
    -- (3) O_h(X) absolute correlation for divisor shells B_{a,b,t}
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      ∑ n ∈ Finset.Icc 1 X, |shell X t n * shell X u ((n : ℤ) + h).toNat| ≤ C * (X : ℝ)) ∧
    -- (4) X^ε-rough localization for divisor shells B_{a,b,t}
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ, c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
        (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ rough ((X : ℝ) ^ ε) n ∨ ¬ rough ((X : ℝ) ^ ε) ((n : ℤ) + h).toNat),
          |shell X t n * shell X u ((n : ℤ) + h).toNat| ≤ C * (ε / δ) ^ κ₀) ∧
    -- (5) Uniform non-squarefree vanishing for divisor shells B_{a,b,t}
    (∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ t u : ℝ,
      c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ →
      (X : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ Squarefree n ∨ ¬ Squarefree ((n : ℤ) + h).toNat),
        |shell X t n * shell X u ((n : ℤ) + h).toNat| ≤ η) := by
  have hc12 : c₁ ≤ c₂ := ha1.trans (hab.le.trans hb2)
  have hlam : ∀ (X : ℕ) (u : ℝ) (n : ℕ),
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ u),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((X : ℝ) ^ u / (d : ℝ))) =
      TruncatedMangoldtHolder.lambdaExp X u n := fun _ _ _ => rfl
  have hshell : ∀ (X : ℕ) (t : ℝ) (n : ℕ),
      (TruncatedMangoldtHolder.lambdaExp X t n -
        ((t - a) / (b - a)) * TruncatedMangoldtHolder.lambdaExp X b n +
        ((t - b) / (b - a)) * TruncatedMangoldtHolder.lambdaExp X a n) =
      TruncatedMangoldtHolder.shellB X a b t n := fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, hR⟩ := TruncatedMangoldtHolder.lambdaExp_rough_localization h hh hc1 hc12 hc2
    refine ⟨C, hC, fun ε hε0 hεδ => ?_⟩
    filter_upwards [hR ε hε0 hεδ] with X hX t u ht1 ht2 hu1 hu2
    have h1 := hX t u ht1 ht2 hu1 hu2
    refine (le_of_eq ?_).trans h1
    congr 1
  · simpa only [hlam] using TruncatedMangoldtHolder.lambdaExp_nonsquarefree_vanishing h hh hc1 hc12 hc2
  · simpa only [hlam, hshell] using TruncatedMangoldtHolder.shell_abs_correlation_bound h hh hc1 ha1 hab hb2 hc2
  · obtain ⟨C, hC, hR⟩ := TruncatedMangoldtHolder.shell_rough_localization h hh hc1 ha1 hab hb2 hc2
    refine ⟨C, hC, fun ε hε0 hεδ => ?_⟩
    filter_upwards [hR ε hε0 hεδ] with X hX t u ht1 ht2 hu1 hu2
    have h4 := hX t u ht1 ht2 hu1 hu2
    refine (le_of_eq ?_).trans h4
    congr 1
  · simpa only [hlam, hshell] using TruncatedMangoldtHolder.shell_nonsquarefree_vanishing h hh hc1 ha1 hab hb2 hc2

/-- Proof of `Challenge.cutoff_regularity_and_threshold_bridging` (Theorem 3). -/
theorem cutoff_regularity_and_threshold_bridging {c₁ c₂ ρ : ℝ} (h : ℤ) (hh : h ≠ 0) (c_const : ℝ)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < (3 : ℝ) / 2 - Real.sqrt 2) :
    let lam (X : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
      ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ u),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((X : ℝ) ^ u / (d : ℝ))
    let M (X : ℕ) (t u : ℝ) : ℝ :=
      (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, lam X t n * lam X u ((n : ℤ) + h).toNat
    let D (X : ℕ) (t : ℝ) : ℝ := M X t t - c_const
    -- (1) Diagonal discrepancy Hölder regularity
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ →
      |D X t - D X s| ≤ C * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ ρ) ∧
    -- (2) Quantitative uniform threshold bridging bound
    (∀ t₀ : ℝ, c₁ < t₀ → t₀ < c₂ →
      (∀ s : ℝ, c₁ ≤ s → s < t₀ → Tendsto (fun X : ℕ => D X s) atTop (𝓝 0)) →
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ min (t₀ - c₁) (c₂ - t₀) →
        ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t - t₀| ≤ d → |D X t| ≤ C * d ^ ρ) ∧
    -- (3) Automatic threshold bridging for arbitrary sequences t_X → t₀
    (∀ t₀ : ℝ, (1 : ℝ) / 2 < t₀ → t₀ < 1 →
      (∀ s : ℝ, (1 : ℝ) / 2 < s → s < t₀ → Tendsto (fun X : ℕ => D X s) atTop (𝓝 0)) →
      ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop (𝓝 t₀) →
        Tendsto (fun X : ℕ => D X (t_seq X)) atTop (𝓝 0)) ∧
    -- (4a) Mixed-rectangle second-difference bound
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t u v : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ → c₁ ≤ u → u ≤ c₂ → c₁ ≤ v → v ≤ c₂ →
      |(M X t v - M X s v) - (M X t u - M X s u)| ≤
        C * (((Real.log (X : ℝ))⁻¹ + |t - s|) * ((Real.log (X : ℝ))⁻¹ + |v - u|)) ^ ρ) ∧
    -- (4b) Mixed-rectangle 2ρ diagonal reduction
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ s t : ℝ,
      c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ →
      |D X t - ((M X t s - c_const) + (M X s t - c_const) - D X s)| ≤
        C * ((Real.log (X : ℝ))⁻¹ + |t - s|) ^ (2 * ρ)) := by
  have hlam : ∀ (X : ℕ) (u : ℝ) (n : ℕ),
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ u),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((X : ℝ) ^ u / (d : ℝ))) =
      TruncatedMangoldtHolder.lambdaExp X u n := fun _ _ _ => rfl
  have hM : ∀ (X : ℕ) (t u : ℝ),
      ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
        TruncatedMangoldtHolder.lambdaExp X t n *
          TruncatedMangoldtHolder.lambdaExp X u ((n : ℤ) + h).toNat) =
      TruncatedMangoldtHolder.mixedCorrelation h X t u := fun _ _ _ => rfl
  have hD : ∀ (X : ℕ) (t : ℝ),
      TruncatedMangoldtHolder.mixedCorrelation h X t t - c_const =
      TruncatedMangoldtHolder.discrepancy h c_const X t := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hlam, hM, hD] using
      TruncatedMangoldtHolder.discrepancy_holder_bound h hh c_const hc1 hc12 hc2 hρ0 hρ1
  · intro t₀ ht0_lo ht0_hi hInt
    simpa only [hlam, hM, hD] using
      TruncatedMangoldtHolder.threshold_bridge_uniform_bound h hh c_const hc1 ht0_lo ht0_hi hc2 hρ0 hρ1
        (by simpa only [hlam, hM, hD] using hInt)
  · intro t₀ ht0_lo ht0_hi hInt t_seq ht_seq
    simpa only [hlam, hM, hD] using
      TruncatedMangoldtHolder.threshold_bridge_tendsto h hh c_const ht0_lo ht0_hi
        (by simpa only [hlam, hM, hD] using hInt) ht_seq
  · simpa only [hlam, hM] using
      TruncatedMangoldtHolder.mixed_rectangle_holder_bound h hh hc1 hc12 hc2 hρ0 hρ1
  · simpa only [hlam, hM, hD] using
      TruncatedMangoldtHolder.threshold_bridge_mixed_rectangle_bound h hh c_const hc1 hc12 hc2 hρ0 hρ1

end TruncatedMangoldtHolder.Challenge
