import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Formal Challenge: Quantitative Hölder Regularity and Rough Localization for Truncated von Mangoldt Correlations

This file states the headline theorems of the accompanying manuscript directly over Mathlib
primitives, with zero project-local definitions or custom structures. It carries intentional
`sorry` placeholders and serves as the canonical formal specification verified against
`Solution/Basic.lean` using `leanprover/comparator` (`Comparator/comparator.json`).
-/

namespace TruncatedMangoldtHolder.Challenge

open scoped BigOperators
open Classical Filter Topology

/-- **Theorem 1 (`O_h(X)` Absolute Twin Correlation and Quantitative Hölder Continuity).**

For every compact interval `[c₁, c₂] ⊂ (1/2, 1)`, every fixed nonzero integer shift `h ≠ 0`,
and every exponent `0 < ρ < γ₀ = 3/2 - √2`, letting
`λ_u(n) = ∑_{d ∣ n, d ≤ X^u} μ(d) log(X^u / d)`, there exist constants `C > 0` such that
for all `X ≥ 2` and all `s, t, u, v ∈ [c₁, c₂]`:

1. `∑_{1 ≤ n ≤ X} |λ_t(n) λ_u((n + h).toNat)| ≤ C X`,
2. `∑_{1 ≤ n ≤ X} |λ_t(n) - λ_s(n)| |λ_u((n + h).toNat)| ≤ C X ((log X)⁻¹ + |t - s|)^ρ`,
3. `∑_{1 ≤ n ≤ X} |λ_t(n)| |λ_v((n + h).toNat) - λ_u((n + h).toNat)| ≤ C X ((log X)⁻¹ + |v - u|)^ρ`,
4. `∑_{1 ≤ n ≤ X} |(λ_t(n) - λ_s(n)) (λ_v((n + h).toNat) - λ_u((n + h).toNat))| ≤ C X (((log X)⁻¹ + |t - s|) ((log X)⁻¹ + |v - u|))^ρ`. -/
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
  sorry

/-- **Theorem 2 (Quantitative `X^ε`-Rough and Squarefree Localization for `λ_t` and Divisor Shells).**

For every compact `[c₁, c₂] ⊂ (1/2, 1)`, anchor pair `c₁ ≤ a < b ≤ c₂`, and fixed nonzero shift `h ≠ 0`,
with `δ = min(c₁ - 1/2, 1 - c₂) / 2000` and `κ₀ = (3/2 - √2) / 2`, both `λ_t` and the piecewise-affine
three-cutoff divisor shell
`B_{a,b,t}(n) = λ_t(n) - ((t - a) / (b - a)) λ_b(n) + ((t - b) / (b - a)) λ_a(n)` satisfy:

1. `O_h(X)` absolute correlation uniformly on `[c₁, c₂]²`,
2. quantitative `X^ε`-rough localization with explicit decay `C * (ε / δ)^{κ₀}` for every `0 < ε ≤ δ`,
3. uniform vanishing of the normalized correlation over non-squarefree pairs `(n, n + h)`. -/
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
  sorry

/-- **Theorem 3 (Cutoff Regularity, Threshold Bridging From Either Side, and Mixed-Rectangle `2ρ` Reduction).**

Let `M_X(t, u) = X⁻¹ ∑_{1 ≤ n ≤ X} λ_t(n) λ_u((n + h).toNat)` and `D_X(t) = M_X(t, t) - c_const`.
For every `[c₁, c₂] ⊂ (1/2, 1)`, fixed `h ≠ 0`, `c_const ∈ ℝ`, and `0 < ρ < γ₀ = 3/2 - √2`:

1. Uniform diagonal Hölder regularity: `|D_X(t) - D_X(s)| ≤ C ((log X)⁻¹ + |t - s|)^ρ`.
2. Quantitative threshold bridging: if `t₀ ∈ (c₁, c₂)` and `D_X(s) → 0` for every fixed `s ∈ [c₁, t₀)`,
   then `sup_{|t - t₀| ≤ d} |D_X(t)| ≤ C d^ρ` eventually for every `0 < d ≤ min(t₀ - c₁, c₂ - t₀)`.
3. Automatic threshold bridging from either side: if `t₀ ∈ (1/2, 1)` and `D_X(s) → 0` for every fixed
   `s ∈ (1/2, t₀)`, then `D_X(t_X) → 0` for every sequence `t_X → t₀`.
4. Mixed-rectangle second-difference `2ρ`-Hölder bound and diagonal cross-reduction:
   `|(M_X(t, v) - M_X(s, v)) - (M_X(t, u) - M_X(s, u))| ≤ C (((log X)⁻¹ + |t - s|) ((log X)⁻¹ + |v - u|))^ρ`
   and `|D_X(t) - ((M_X(t, s) - c_const) + (M_X(s, t) - c_const) - D_X(s))| ≤ C ((log X)⁻¹ + |t - s|)^{2ρ}`. -/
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
  sorry

end TruncatedMangoldtHolder.Challenge
