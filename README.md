# Quantitative Hölder Regularity and Rough Localization for Shifted Correlations of Truncated von Mangoldt Functions

This repository contains a complete, self-contained **Lean 4** formalization (zero `sorry`, zero custom axioms; relying strictly on `propext`, `Quot.sound`, and `Classical.choice`) together with the accompanying manuscript ([`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf)), **Quantitative Hölder regularity and rough localization for shifted correlations of truncated von Mangoldt functions**.

Zach Conn directed the research program, selected these results for standalone formalization, and maintains the repository and manuscript. AI research and coding systems developed the proof strategy, Lean 4 formalization, and manuscript text under the author's direction; see [`formalization.yaml`](formalization.yaml), [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md), and the Appendix of [`paper/main.pdf`](paper/main.pdf).

## Main Results

For $`R \ge 1`$, let $`\Lambda_R(n) := \sum_{d \mid n,\, d \le R} \mu(d)\log(R/d)`$ be the truncated von Mangoldt function, write $`\lambda_u(n) := \Lambda_{X^u}(n)`$, and set the critical exponents

```math
\gamma_0 := \frac{3}{2} - \sqrt{2} = 0.0857864\ldots, \qquad \kappa_0 := \frac{\gamma_0}{2} = \frac{3/2 - \sqrt{2}}{2}.
```

Fix any compact subinterval $`[c_1, c_2] \subset (1/2, 1)`$ and any fixed nonzero integer shift $`h \in \mathbb{Z} \setminus \{0\}`$, writing $`(n + h)_+ := \max(n + h, 0)`$.

### Theorem 1.1 ($`O_h(X)`$ Absolute Correlation and Quantitative Hölder Continuity)

For every exponent $`0 < \rho < \gamma_0`$, uniformly for all integers $`X \ge 2`$ and all cutoffs $`s, t, u, v \in [c_1, c_2]`$:

**(a) Sharp $`O_h(X)`$ absolute shifted correlation** (saving a full factor of $`\log X`$ over Cauchy–Schwarz):

```math
\sum_{n=1}^{X} \left|\lambda_t(n)\,\lambda_u\bigl((n+h)_+\bigr)\right| \le C\,X.
```

**(b) Single-shift quantitative Hölder continuity** (both left and right cutoffs):

```math
\sum_{n=1}^{X} \left|\lambda_t(n) - \lambda_s(n)\right|\,\left|\lambda_u\bigl((n+h)_+\bigr)\right| \le C\,X\,\left((\log X)^{-1} + |t - s|\right)^\rho,
```

```math
\sum_{n=1}^{X} \left|\lambda_t(n)\right|\,\left|\lambda_v\bigl((n+h)_+\bigr) - \lambda_u\bigl((n+h)_+\bigr)\right| \le C\,X\,\left((\log X)^{-1} + |v - u|\right)^\rho.
```

**(c) Simultaneous double-shift quantitative Hölder continuity:**

```math
\sum_{n=1}^{X} \left|\bigl(\lambda_t(n) - \lambda_s(n)\bigr)\,\bigl(\lambda_v\bigl((n+h)_+\bigr) - \lambda_u\bigl((n+h)_+\bigr)\bigr)\right| \le C\,X\,\left(\bigl((\log X)^{-1} + |t - s|\bigr)\bigl((\log X)^{-1} + |v - u|\bigr)\right)^\rho.
```

### Theorem 1.2 (Quantitative $`X^\varepsilon`$-Rough and Squarefree Localization)

For any anchor pair $`c_1 \le a < b \le c_2`$, let $`f_t`$ denote either $`\lambda_t`$ or the piecewise-affine three-cutoff divisor shell

```math
B_{a,b,t}(n) := \lambda_t(n) - \frac{t - a}{b - a}\,\lambda_b(n) + \frac{t - b}{b - a}\,\lambda_a(n),
```

and set $`\delta := \min(c_1 - 1/2,\, 1 - c_2) / 2000 > 0`$. Then:

1. **$`O_h(X)`$ absolute correlation:** $`\sum_{n=1}^{X} |f_t(n) f_u((n+h)_+)| \le C X`$ uniformly for $`X \ge 2`$ and $`t, u \in [c_1, c_2]`$.
2. **Quantitative $`X^\varepsilon`$-rough localization:** there exists $`C > 0`$ such that for every $`0 < \varepsilon \le \delta`$, eventually for all $`X`$ and uniformly over $`t, u \in [c_1, c_2]`$,

```math
\frac{1}{X} \sum_{\substack{1 \le n \le X \\ P^-(n) \le X^\varepsilon \text{ or } P^-((n+h)_+) \le X^\varepsilon}} \left|f_t(n)\,f_u\bigl((n+h)_+\bigr)\right| \le C\left(\frac{\varepsilon}{\delta}\right)^{\kappa_0}.
```

3. **Uniform vanishing on non-squarefree pairs:** for every $`\eta > 0`$, eventually for all $`X`$ and uniformly over $`t, u \in [c_1, c_2]`$,

```math
\frac{1}{X} \sum_{\substack{1 \le n \le X \\ n \text{ or } (n+h)_+ \text{ not squarefree}}} \left|f_t(n)\,f_u\bigl((n+h)_+\bigr)\right| \le \eta.
```

### Theorem 1.3 (Cutoff Regularity, Threshold Bridging From Either Side, and $`2\rho`$ Mixed-Rectangle Reduction)

Let $`M_X(t, u) := X^{-1} \sum_{n=1}^{X} \lambda_t(n)\lambda_u((n+h)_+)`$ and $`D_X(t) := M_X(t, t) - c`$ for any target constant $`c \in \mathbb{R}`$. For every $`0 < \rho < \gamma_0`$:

1. **Uniform Hölder regularity:** $`|D_X(t) - D_X(s)| \le C\bigl((\log X)^{-1} + |t - s|\bigr)^\rho`$ for all $`X \ge 2`$ and $`s, t \in [c_1, c_2]`$.
2. **Automatic threshold bridging from either side:** if $`t_0 \in (c_1, c_2)`$ and $`D_X(s) \to 0`$ for every fixed $`s \in [c_1, t_0)`$, then eventually $`\sup_{|t - t_0| \le d} |D_X(t)| \le C d^\rho`$ for every $`0 < d \le \min(t_0 - c_1, c_2 - t_0)`$. Consequently, if $`t_0 \in (1/2, 1)`$ and $`D_X(s) \to 0`$ for all fixed $`s \in (1/2, t_0)`$, then $`D_X(t_X) \to 0`$ for **every** sequence $`t_X \to t_0`$ (whether approaching $`t_0`$ from below, from above, or oscillating).
3. **Mixed-rectangle $`2\rho`$ cross-reduction:** for all $`X \ge 2`$ and $`s, t \in [c_1, c_2]`$,

```math
\left|D_X(t) - \bigl((M_X(t, s) - c) + (M_X(s, t) - c) - D_X(s)\bigr)\right| \le C\,\left((\log X)^{-1} + |t - s|\right)^{2\rho}.
```

See [Formal Challenge](#formal-challenge) for the Mathlib-only formal specification and verification commands.

## Dependencies

This project depends solely on public Lean 4 libraries:

- **Lean toolchain:** `leanprover/lean4:v4.35.0` ([`lean-toolchain`](lean-toolchain))
- **Mathlib revision:** [`56a005855ea1`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) (pinned in [`lake-manifest.json`](lake-manifest.json), with `autoImplicit = false` and `relaxedAutoImplicit = false`)
- **PrimeNumberTheoremAnd revision:** [`a4fb6989b07e`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/commit/a4fb6989b07e9c76b511807ae93e33e25b820e9b) (used solely for the classical de la Vallée Poussin strong Prime Number Theorem error term `StrongPNT`; **not** imported by `Challenge/Basic.lean`)

## Formal Challenge

A self-contained formal challenge file certifying that this repository formalizes all headline results above is located at [`Challenge/Basic.lean`](Challenge/Basic.lean). It imports **only Mathlib** (no `PrimeNumberTheoremAnd`, zero project-local definitions or custom structures) and states Theorems 1.1, 1.2, and 1.3 with intentional `sorry` placeholders.

[`Solution/Basic.lean`](Solution/Basic.lean) proves the exact theorem statements of [`Challenge/Basic.lean`](Challenge/Basic.lean) from [`TruncatedMangoldtHolder`](TruncatedMangoldtHolder.lean) with zero `sorry` and strictly Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

### Build and verify

```sh
lake exe cache get
lake build
lake build Challenge Solution
lake env lean VerifyAxioms.lean
```

Every theorem audited in [`VerifyAxioms.lean`](VerifyAxioms.lean) (all 3 comparator targets in `Solution.Basic` and all 35 core library theorems across all 9 modules — 38 declarations in total) reports strictly `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, and zero `native_decide`.

### Verify with `comparator`

This repository can also be verified externally against [`Challenge/Basic.lean`](Challenge/Basic.lean) using [`leanprover/comparator`](https://github.com/leanprover/comparator):

```sh
lake env comparator Comparator/comparator.json
```

## Manuscript (arXiv & Hexagon Math)

The complete 18-page AMS LaTeX manuscript is in [`paper/main.tex`](paper/main.tex) (compiled PDF: [`paper/main.pdf`](paper/main.pdf)), configured with [`paper/00README.json`](paper/00README.json) for direct arXiv / Hexagon Math TeX compilation. Every definition, theorem, proposition, lemma, and proof links directly to the exact corresponding source lines in this repository.

```sh
cd paper
make            # builds main.pdf
make submission # builds flat TeX-only arxiv-submission.tar.gz (main.tex + 00README.json)
```

## Paper-to-Lean Correspondence

| Paper Result (`paper/main.tex`) | Lean 4 Module | Key Declaration(s) |
|---|---|---|
| Mathlib-only certificate (Theorem 1.1) | [`Solution/Basic.lean`](Solution/Basic.lean) | `TruncatedMangoldtHolder.Challenge.abs_correlation_and_holder_continuity` |
| Mathlib-only certificate (Theorem 1.2) | [`Solution/Basic.lean`](Solution/Basic.lean) | `TruncatedMangoldtHolder.Challenge.rough_squarefree_localization` |
| Mathlib-only certificate (Theorem 1.3) | [`Solution/Basic.lean`](Solution/Basic.lean) | `TruncatedMangoldtHolder.Challenge.cutoff_regularity_and_threshold_bridging` |
| Core definitions ($`\Lambda_R, \lambda_u, B_{a,b,t}, \gamma_0, \kappa_0`$) | [`Defs.lean`](TruncatedMangoldtHolder/Defs.lean) | `truncLambda`, `lambdaExp`, `shellB`, `gammaZero`, `kappaZero`, `IsRough` |
| Theorem 1.1(a)–(c) ($`O_h(X)`$ & Hölder) | [`Main.lean`](TruncatedMangoldtHolder/Main.lean) | `abs_twin_correlation_bound`, `holder_single_shift_bound`, `holder_single_shift_right_bound`, `holder_double_shift_bound` |
| Theorem 1.2 (rough & squarefree, $`\lambda_t`$) | [`Main.lean`](TruncatedMangoldtHolder/Main.lean) | `lambdaExp_small_prime_bound`, `lambdaExp_nonsquarefree_vanishing`, `lambdaExp_rough_localization` |
| Theorem 1.2 (rough & squarefree, $`B_{a,b,t}`$) | [`Main.lean`](TruncatedMangoldtHolder/Main.lean) | `shell_abs_correlation_bound`, `shell_rough_localization`, `shell_nonsquarefree_vanishing` |
| Theorem 1.3(1)–(2) (cutoff regularity & bridging) | [`Main.lean`](TruncatedMangoldtHolder/Main.lean) | `discrepancy_holder_bound`, `threshold_bridge_uniform_bound`, `threshold_bridge_tendsto` |
| Theorem 1.3(3) ($`2\rho`$ mixed-rectangle reduction) | [`Main.lean`](TruncatedMangoldtHolder/Main.lean) | `mixed_rectangle_holder_bound`, `threshold_bridge_mixed_rectangle_bound` |
| Proposition 2.1 (prime cosine & Fourier Euler product) | [`PrimeCosineBound.lean`](TruncatedMangoldtHolder/PrimeCosineBound.lean) | `prime_cosine_lower_bound`, `euler_product_fourier_bound`, `dyadic_prime_sum_bound` |
| Lemma 2.2 (hinge kernels & Plancherel) | [`HingeKernel.lean`](TruncatedMangoldtHolder/HingeKernel.lean) | `fourier_hingeDeriv`, `fourier_hingeKernel`, `fourier_hingeDiff`, `fourier_hingeDiffDeriv`, `plancherel_l1_l2` |
| Theorem 2.3 (weighted Plancherel at $`\kappa = \sqrt{2}`$) | [`WeightedPlancherel.lean`](TruncatedMangoldtHolder/WeightedPlancherel.lean) | `weighted_plancherel_fixed`, `weighted_plancherel_diff` |
| Theorem 3.1 (Selberg upper sieve & rough counts) | [`SelbergSieve.lean`](TruncatedMangoldtHolder/SelbergSieve.lean) | `selberg_upper_bound`, `one_form_rough_count_bound`, `one_form_rough_s_sum_bin`, `two_form_rough_count_bound` |
| Definition 3.2 & Proposition 3.3(a) (bilinear labels) | [`SelbergSieve.lean`](TruncatedMangoldtHolder/SelbergSieve.lean) | `SieveLabel`, `labelMass`, `MajorizesOn`, `bilinear_label_bound` |
| Proposition 3.3(c) & unit-log-bin Sobolev | [`EndpointHelpers.lean`](TruncatedMangoldtHolder/EndpointHelpers.lean) | `lambdaExp_eq_sum_hingeKernel`, `sum_unitLogBin_rough_le`, `rankin_large_core_bound`, `sum_pq_prime_kernel_bound`, `tail_prefix_and_powerful_bound` |
| Proposition 4.1 & Proposition 3.3(b) (endpoint majorants) | [`EndpointMajorants.lean`](TruncatedMangoldtHolder/EndpointMajorants.lean) | `goodCoreBlock`, `badCoreBlock`, `exists_fixed_endpoint_majorant`, `exists_diff_endpoint_majorant`, `exists_small_powerful_rough_majorant`, `bilinear_endpoint_correlation` |
| Powerful-part & divisor-moment arithmetic tools | [`ArithTools.lean`](TruncatedMangoldtHolder/ArithTools.lean) | `card_powerfulPart_gt_le`, `summable_powerful_tau_sWeight`, `sum_tauK_le`, `log_two_mul_le_four_prod_inv_one_sub_prime` |

## Repository Layout

- [`TruncatedMangoldtHolder/`](TruncatedMangoldtHolder/) & [`TruncatedMangoldtHolder.lean`](TruncatedMangoldtHolder.lean) — Complete Lean 4 formalization (9 modules, 16,198 lines).
- [`Challenge/Basic.lean`](Challenge/Basic.lean), [`Solution/Basic.lean`](Solution/Basic.lean), [`Comparator/comparator.json`](Comparator/comparator.json) — Mathlib-only formal challenge, zero-sorry solution, and comparator verification config.
- [`VerifyAxioms.lean`](VerifyAxioms.lean) — Reproducible `#print axioms` audit script across all 38 headline declarations.
- [`paper/main.tex`](paper/main.tex), [`paper/main.pdf`](paper/main.pdf), [`paper/00README.json`](paper/00README.json), [`paper/Makefile`](paper/Makefile) — Publication-ready AMS LaTeX manuscript and arXiv / Hexagon submission config.
- [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) — Palomar v0.4 formalization metadata, citation metadata, and AI provenance disclosure.
- [`LICENSE`](LICENSE), [`NOTICE`](NOTICE) — Apache License 2.0.

## Citation & License

Citation metadata is provided in [`CITATION.cff`](CITATION.cff). This repository is released under the [Apache License 2.0](LICENSE).
