# Research Goal: Quantitative Hölder Regularity and Rough Localization for Shifted Correlations of Truncated von Mangoldt Functions

## 1. Objective

Produce a **100% machine-checked Lean 4 formalization** (zero `sorry`, zero custom axioms; `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`) together with a **self-contained natural-language LaTeX manuscript** (`paper/main.tex`) proving:

1. The sharp **$`O_h(X)`$ absolute shifted correlation bound** $`\sum_{n=1}^{X} |\Lambda_{X^t}(n)\Lambda_{X^u}((n+h)_+)| \ll_{h,c_1,c_2} X`$ (saving a full factor of $`\log X`$ over Cauchy–Schwarz),
2. **Uniform quantitative Hölder continuity in the cutoff exponent** for every exponent $`0 < \rho < \gamma_0 = \frac{3}{2} - \sqrt{2} = 0.0857864\ldots`$ (both single-shift and simultaneous double-shift),
3. **Quantitative localization to $`X^\varepsilon`$-rough squarefree pairs** with explicit power decay $`(\varepsilon/\delta)^{\kappa_0}`$ ($`\kappa_0 = \gamma_0/2`$, $`\delta = \min(c_1 - 1/2, 1 - c_2)/2000`$) for both $`\lambda_t`$ and piecewise-affine three-cutoff divisor shells $`B_{a,b,t}`$, and
4. **Automatic threshold bridging from either side** (plus mixed-rectangle $`2\rho`$ diagonal cross-reduction): any strict-interior asymptotic $`D_X(s) \to 0`$ ($`s < t_0`$) automatically extends to **every** sequence $`t_X \to t_0`$, including approach from *above*.

---

## 2. Exact Mathematical Statements

Let $`\Lambda_R(n) = \sum_{d \mid n,\, d \le R} \mu(d)\log(R/d)`$, $`\lambda_u(n) = \Lambda_{X^u}(n)`$, $`\gamma_0 := \frac{3}{2} - \sqrt{2}`$, and $`\kappa_0 := \gamma_0 / 2`$. Fix any compact interval $`[c_1, c_2] \subset (1/2, 1)`$ and any fixed nonzero integer shift $`h \neq 0`$.

### Theorem 1 ($`O_h(X)`$ Absolute Correlation & Quantitative Hölder Continuity)

Uniformly for $`X \ge 2`$, $`s, t, u, v \in [c_1, c_2]`$, and every fixed $`0 < \rho < \gamma_0`$:

```math
\sum_{n=1}^{X} \left|\lambda_t(n)\,\lambda_u\bigl((n+h)_+\bigr)\right| \ll_{h, c_1, c_2} X,
```

```math
\sum_{n=1}^{X} \left|\lambda_t(n) - \lambda_s(n)\right|\,\left|\lambda_u\bigl((n+h)_+\bigr)\right| \ll_{h, c_1, c_2, \rho} X\bigl((\log X)^{-1} + |t - s|\bigr)^\rho,
```

```math
\sum_{n=1}^{X} \left|\bigl(\lambda_t(n) - \lambda_s(n)\bigr)\,\bigl(\lambda_v\bigl((n+h)_+\bigr) - \lambda_u\bigl((n+h)_+\bigr)\bigr)\right| \ll_{h, c_1, c_2, \rho} X\Bigl(\bigl((\log X)^{-1} + |t - s|\bigr)\bigl((\log X)^{-1} + |v - u|\bigr)\Bigr)^\rho.
```

### Theorem 2 (Quantitative $`X^\varepsilon`$-Rough and Squarefree Localization)

For $`c_1 \le a < b \le c_2`$, $`\delta = \min(c_1 - 1/2, 1 - c_2)/2000`$, and both $`f_t = \lambda_t`$ and the piecewise-affine three-cutoff divisor shell $`B_{a,b,t}(n) = \lambda_t(n) - \frac{t-a}{b-a}\lambda_b(n) + \frac{t-b}{b-a}\lambda_a(n)`$:

1. $`\sum_{n=1}^{X} |f_t(n) f_u((n+h)_+)| \ll X`$;
2. For every $`0 < \varepsilon \le \delta`$, eventually uniformly over $`t, u \in [c_1, c_2]`$,

```math
\frac{1}{X} \sum_{\substack{1 \le n \le X \\ P^-(n) \le X^\varepsilon \text{ or } P^-((n+h)_+) \le X^\varepsilon}} \left|f_t(n)\,f_u\bigl((n+h)_+\bigr)\right| \ll \left(\frac{\varepsilon}{\delta}\right)^{\kappa_0};
```

3. For every $`\eta > 0`$, eventually uniformly over $`t, u \in [c_1, c_2]`$, the normalized correlation over pairs where $`n`$ or $`(n+h)_+`$ is not squarefree is at most $`\eta`$.

### Theorem 3 (Cutoff Regularity, Threshold Bridging From Either Side, and $`2\rho`$ Mixed-Rectangle Reduction)

Write $`M_X(t, u) = X^{-1}\sum_{n=1}^{X}\lambda_t(n)\lambda_u((n+h)_+)`$ and $`D_X(t) = M_X(t, t) - c`$.

1. **Hölder regularity:** $`|D_X(t) - D_X(s)| \ll_\rho ((\log X)^{-1} + |t - s|)^\rho`$ uniformly on $`[c_1, c_2]`$ for all $`X \ge 2`$ and $`0 < \rho < \gamma_0`$.
2. **Threshold bridging from either side:** If $`t_0 \in (1/2, 1)`$ and $`D_X(s) \to 0`$ for every fixed $`s \in (1/2, t_0)`$, then $`D_X(t_X) \to 0`$ for every sequence $`t_X \to t_0`$, with quantitative bound $`\sup_{|t - t_0| \le d} |D_X(t)| \ll_\rho d^\rho`$ eventually.
3. **Mixed-rectangle $`2\rho`$ diagonal reduction:** For all $`X \ge 2`$ and $`s, t \in [c_1, c_2]`$, $`|D_X(t) - ((M_X(t, s) - c) + (M_X(s, t) - c) - D_X(s))| \ll_\rho ((\log X)^{-1} + |t - s|)^{2\rho}`$.

---

## 3. Lean 4 Formalization Architecture

* **Toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `PrimeNumberTheoremAnd` `a4fb6989b07e9c76b511807ae93e33e25b820e9b` (`autoImplicit = false`, `relaxedAutoImplicit = false`).
* **Axiom audit & comparator:** Every headline theorem passes `#print axioms` with strictly `[propext, Classical.choice, Quot.sound]` (`VerifyAxioms.lean`), certified via the Mathlib-only specification `Challenge/Basic.lean`, zero-sorry proof `Solution/Basic.lean`, and `Comparator/comparator.json`.
* **Modules (`TruncatedMangoldtHolder/`):**
  1. `Defs.lean` — Core definitions ($`\Lambda_R`$, $`\lambda_u`$, $`B_{a,b,t}`$, $`\gamma_0`$, $`\kappa_0`$, $`s(k)`$, powerful/squarefree decomposition, roughness).
  2. `ArithTools.lean` — Arithmetic sieve weights, powerful-part tail bounds, summability of $`\tau(\mathrm{rad}(P)) s(P)/P`$, divisor-moment bounds $`\sum \tau_k(n)`$, and Mertens product lower bounds.
  3. `PrimeCosineBound.lean` — Quantitative Mertens estimates, uniform prime cosine lower bound, Fourier Euler-product bound, and dyadic outer prime summation from `PrimeNumberTheoremAnd.StrongPNT`.
  4. `HingeKernel.lean` — Compactly supported grouped-prime hinge kernels $`F_m`$, derivatives $`F_m'`$, translated differences $`F_{m,H}, F'_{m,H}`$, exact Fourier transform formulas, and $`L^1 \cap L^2`$ Plancherel identity.
  5. `WeightedPlancherel.lean` — Tilted Cauchy–Schwarz at $`\kappa = \sqrt{2}`$ giving $`(\log Z / \log q)^{1/2 + \sqrt{2}}`$ for both fixed and translated hinge kernels.
  6. `SelbergSieve.lean` — Self-contained Selberg upper-bound sieve, one-form and two-form rough-number counts, sieve labels, and bilinear label factorization.
  7. `EndpointHelpers.lean` — Hinge-kernel representations of $`\lambda_t`$ and $`\lambda_t - \lambda_s`$, marked divisors, Rankin large-core bounds, prime-pair kernel summation, unit-log-bin 1D Sobolev bounds, dyadic bulk cover, and non-bulk prefix/powerful tails.
  8. `EndpointMajorants.lean` — Scale-adapted core splitting at $`V_q = (\log q)^\alpha Z_{\mathrm{val}}^{1-\alpha}`$, good-core and bad-core blocks, the three endpoint majorants (fixed/small-prime/powerful, cutoff-difference, small-powerful rough), and the global bilinear endpoint correlation theorem.
  9. `Main.lean` — Assembly of Theorems 1.1, 1.2, and 1.3.

---

## 4. Published Literature

* E. Bombieri, J. B. Friedlander & H. Iwaniec, *Primes in arithmetic progressions to large moduli*, Acta Math. **156** (1986), no. 3–4, 203–251.
* J. Friedlander & H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications **57**, American Mathematical Society, 2010.
* D. A. Goldston, J. Pintz & C. Y. Yıldırım, *Primes in tuples. I*, Ann. of Math. (2) **170** (2009), no. 2, 819–862.
* D. R. Heath-Brown, *The divisor function $`d_3(n)`$ in arithmetic progressions*, Acta Arith. **47** (1986), no. 1, 29–56.
* J. Maynard, *Small gaps between primes*, Ann. of Math. (2) **181** (2015), no. 1, 383–413.
* A. Selberg, *On an elementary method in the theory of primes*, Norske Vid. Selsk. Forh. Trondhjem **19** (1946), no. 18, 64–67 (1947).
