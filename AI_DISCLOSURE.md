# AI Usage Disclosure

This repository and its accompanying manuscript were produced with extensive use of generative AI systems. This file records how AI tools were used so that the provenance can be disclosed accurately under journal and preprint-server policies.

## Roles

- **Investigator: Zach Conn.** Directed the research program, selected these results for standalone extraction and formalization, and is the responsible human party for this repository and manuscript.
- **AI systems.** Developed the mathematical proof strategy, wrote the Lean 4 formalization, and drafted the natural-language manuscript and repository documentation. AI systems are not listed as authors.

## What AI Did

1. **Mathematical proof development.**
   The core analytic and sieve architecture—combining grouped-prime hinge kernels, weighted Cauchy–Schwarz tilted at $`\kappa = \sqrt{2}`$ against a uniform prime cosine lower bound from the strong Prime Number Theorem, scale-adapted core splitting with Rankin's trick, a self-contained two-form Selberg upper sieve, and bilinear sieve-label majorants yielding the critical exponent $`\gamma_0 = \frac{3}{2} - \sqrt{2}`$—was developed with AI research agents under the investigator's direction.

2. **Lean 4 formalization and manuscript (28 November 2026).**
   Authored by **Antigravity** (Google DeepMind agentic coding assistant) at the investigator's request. This included:
   - writing all 9 Lean 4 modules in `TruncatedMangoldtHolder/` (16,198 lines total), the Mathlib-only comparator pair (`Challenge/Basic.lean`, `Solution/Basic.lean`, `Comparator/comparator.json`), `VerifyAxioms.lean`, and `formalization.yaml`, including self-contained zero-axiom formalizations of arithmetic/powerful/divisor tools (`ArithTools.lean`), the uniform prime cosine lower bound and Fourier Euler-product bound from `PrimeNumberTheoremAnd.StrongPNT` (`PrimeCosineBound.lean`), compactly supported hinge kernels and exact Fourier/Plancherel identities (`HingeKernel.lean`), the $`\kappa = \sqrt{2}`$ tilted Plancherel mean for fixed and translated hinges (`WeightedPlancherel.lean`), the general Selberg upper sieve, one- and two-form rough counts, and bilinear label factorization (`SelbergSieve.lean`), unit-log-bin Sobolev bounds, marked divisors, Rankin bounds, and non-bulk tails (`EndpointHelpers.lean`), the good-core/bad-core endpoint majorant machine (`EndpointMajorants.lean`), and all three headline theorem bundles (`Main.lean`);
   - verifying every theorem mechanically with the Lean 4 kernel (`leanprover/lean4:v4.35.0`, Mathlib `56a00585`, `PrimeNumberTheoremAnd` `a4fb6989`) with zero `sorry` in the library and `Solution.Basic` and strictly `[propext, Classical.choice, Quot.sound]` across all 38 audited declarations in `VerifyAxioms.lean`;
   - writing and compiling the self-contained AMS LaTeX manuscript (`paper/main.tex`, `paper/main.pdf`, `paper/00README.json`, and `paper/Makefile`), updating `README.md` and `research_goal.md`, and writing this disclosure.

## Verification Status

- **Formal proofs (Sections 1–5 of `paper/main.tex`):** 100% machine-checked by the Lean 4 kernel with zero `sorry` and zero custom axioms. Every theorem, proposition, lemma, and definition in Sections 1–5 maps directly to a verified declaration in `TruncatedMangoldtHolder/` and `Solution/Basic.lean` (see Table 1 of `paper/main.tex`, `formalization.yaml`, and `README.md`).
- **Prose, bibliography, and interpretive commentary:** Checked structurally and cross-checked against the Lean statements and published citation metadata, but not yet independently reviewed by a human mathematician.
