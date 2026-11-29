import TruncatedMangoldtHolder
import Solution.Basic

/-!
# Reproducible Axiom Audit

Run `lake env lean VerifyAxioms.lean` from the repository root to verify that every
headline theorem in `Solution.Basic` and `TruncatedMangoldtHolder` depends strictly on
Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- Mathlib-only comparator certificates (`Solution.Basic`)
#print axioms TruncatedMangoldtHolder.Challenge.abs_correlation_and_holder_continuity
#print axioms TruncatedMangoldtHolder.Challenge.rough_squarefree_localization
#print axioms TruncatedMangoldtHolder.Challenge.cutoff_regularity_and_threshold_bridging

-- Theorem 1 (`Main.lean`)
#print axioms TruncatedMangoldtHolder.abs_twin_correlation_bound
#print axioms TruncatedMangoldtHolder.holder_single_shift_bound
#print axioms TruncatedMangoldtHolder.holder_single_shift_right_bound
#print axioms TruncatedMangoldtHolder.holder_double_shift_bound

-- Theorem 2 (`Main.lean`)
#print axioms TruncatedMangoldtHolder.lambdaExp_small_prime_bound
#print axioms TruncatedMangoldtHolder.lambdaExp_nonsquarefree_vanishing
#print axioms TruncatedMangoldtHolder.lambdaExp_rough_localization
#print axioms TruncatedMangoldtHolder.shell_abs_correlation_bound
#print axioms TruncatedMangoldtHolder.shell_rough_localization
#print axioms TruncatedMangoldtHolder.shell_nonsquarefree_vanishing

-- Theorem 3 (`Main.lean`)
#print axioms TruncatedMangoldtHolder.discrepancy_holder_bound
#print axioms TruncatedMangoldtHolder.threshold_bridge_uniform_bound
#print axioms TruncatedMangoldtHolder.threshold_bridge_tendsto
#print axioms TruncatedMangoldtHolder.mixed_rectangle_holder_bound
#print axioms TruncatedMangoldtHolder.threshold_bridge_mixed_rectangle_bound

-- Supporting pillars across modules
#print axioms TruncatedMangoldtHolder.prime_cosine_lower_bound
#print axioms TruncatedMangoldtHolder.euler_product_fourier_bound
#print axioms TruncatedMangoldtHolder.dyadic_prime_sum_bound
#print axioms TruncatedMangoldtHolder.fourier_hingeKernel
#print axioms TruncatedMangoldtHolder.fourier_hingeDeriv
#print axioms TruncatedMangoldtHolder.fourier_hingeDiff
#print axioms TruncatedMangoldtHolder.fourier_hingeDiffDeriv
#print axioms TruncatedMangoldtHolder.plancherel_l1_l2
#print axioms TruncatedMangoldtHolder.weighted_plancherel_fixed
#print axioms TruncatedMangoldtHolder.weighted_plancherel_diff
#print axioms TruncatedMangoldtHolder.selberg_upper_bound
#print axioms TruncatedMangoldtHolder.one_form_rough_count_bound
#print axioms TruncatedMangoldtHolder.one_form_rough_s_sum_bin
#print axioms TruncatedMangoldtHolder.two_form_rough_count_bound
#print axioms TruncatedMangoldtHolder.bilinear_label_bound
#print axioms TruncatedMangoldtHolder.tail_prefix_and_powerful_bound
#print axioms TruncatedMangoldtHolder.exists_fixed_endpoint_majorant
#print axioms TruncatedMangoldtHolder.exists_diff_endpoint_majorant
#print axioms TruncatedMangoldtHolder.exists_small_powerful_rough_majorant
#print axioms TruncatedMangoldtHolder.bilinear_endpoint_correlation
