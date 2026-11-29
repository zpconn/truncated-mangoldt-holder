import TruncatedMangoldtHolder.ArithTools
import PrimeNumberTheoremAnd.StrongPNT

/-!
# Quantitative PNT, Mertens Estimates, and the Uniform Prime Cosine Bound

Built on `StrongPNT` from `PrimeNumberTheoremAnd` (`ψ(x) - x = O(x exp(-c √(log x)))`), this
module establishes:

1. **General Abel summation for `Chebyshev.psi`** against any `C¹` weight `f` on `[a, b]`.
2. **Prime-vs-von-Mangoldt comparison** (the prime-power tail `p^k`, `k ≥ 2`, costs `O(1)`).
3. **Mertens' first and second estimates:**
   `∑_{p ≤ x} (log p) / p ≤ log x + C₁` and `∑_{q < p ≤ Z} 1 / p ≤ log(log Z / log q) + C₂`,
   together with the Euler product upper bound `∏_{q < p ≤ Z} (1 + c s(p)/p) ≪_c (log Z / log q)^c`.
4. **Uniform cosine integral lower bound:** `∫_A^B cos(τ w) / w dw ≥ -2` for all `0 < A ≤ B`, `τ ∈ ℝ`.
5. **Uniform prime cosine lower bound:**
   `∑_{q < p ≤ Z} cos(τ log p) / p ≥ -C (1 + log(1 + log(2 + |τ|)))`.
6. **Uniform Fourier Euler product bound:**
   `∏_{q < p ≤ Z} (1 + s(p) ‖1 - p^(iτ)‖² / (η p)) ≤ C₁ (log Z / log q)^(2/η) (1 + log(2 + |τ|))^C₂`.
7. **Dyadic prime summation lemma** used in both Theorem 1 and Theorem 2.
-/

open scoped BigOperators
open ArithmeticFunction Finset Real MeasureTheory intervalIntegral Filter

namespace TruncatedMangoldtHolder

/-! ### Section 1: Explicit form of `StrongPNT` -/

lemma strongPNT_explicit :
    ∃ c > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ M * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hcpos, hO⟩ := StrongPNT
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₀, hC₀⟩ := hO
  rw [Filter.eventually_atTop] at hC₀
  obtain ⟨X₀, hX₀⟩ := hC₀
  let X₁ : ℝ := max X₀ 2
  -- On `[2, X₁]`, `|ψ(x) - x| ≤ ψ(X₁) + X₁` while `x * exp(-c √log x) ≥ 2 * exp(-c √log X₁)`.
  let M_low : ℝ := (Chebyshev.psi X₁ + X₁) / (2 * Real.exp (-c * Real.sqrt (Real.log X₁)))
  let M : ℝ := max (max C₀ 1) M_low
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right C₀ 1).trans (le_max_left _ _))
  refine ⟨c, hcpos, M, hMpos, fun x hx2 => ?_⟩
  have hxpos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  by_cases hxbig : X₀ ≤ x
  · have h := hX₀ x hxbig
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, ChebyshevPsi] at h
    have hexp_pos : 0 < Real.exp (-c * Real.sqrt (Real.log x)) := Real.exp_pos _
    have hrpow : (Real.log x) ^ ((1 : ℝ) / 2) = Real.sqrt (Real.log x) := (Real.sqrt_eq_rpow _).symm
    rw [hrpow, abs_of_pos (mul_pos hxpos hexp_pos)] at h
    have hCM : C₀ ≤ M := (le_max_left C₀ 1).trans (le_max_left _ _)
    calc |Chebyshev.psi x - x|
        ≤ C₀ * (x * Real.exp (-c * Real.sqrt (Real.log x))) := h
      _ ≤ M * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_right hCM (by positivity)
      _ = M * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  · push Not at hxbig
    have hxle : x ≤ X₁ := hxbig.le.trans (le_max_left _ _)
    have hpsi_le : Chebyshev.psi x ≤ Chebyshev.psi X₁ := Chebyshev.psi_mono hxle
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs : |Chebyshev.psi x - x| ≤ Chebyshev.psi X₁ + X₁ := by
      rw [abs_le]; constructor <;> linarith
    have hlog_le : Real.log x ≤ Real.log X₁ := Real.log_le_log hxpos hxle
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log X₁) := Real.sqrt_le_sqrt hlog_le
    have hexp_ge : Real.exp (-c * Real.sqrt (Real.log X₁)) ≤ Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hdenom_pos : 0 < 2 * Real.exp (-c * Real.sqrt (Real.log X₁)) := by positivity
    have hMlow : M_low ≤ M := le_max_right _ _
    have hprod : 2 * Real.exp (-c * Real.sqrt (Real.log X₁)) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
      mul_le_mul hx2 hexp_ge (Real.exp_pos _).le hxpos.le
    calc |Chebyshev.psi x - x|
        ≤ Chebyshev.psi X₁ + X₁ := habs
      _ = M_low * (2 * Real.exp (-c * Real.sqrt (Real.log X₁))) := by
          dsimp only [M_low]; field_simp
      _ ≤ M * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul hMlow hprod hdenom_pos.le hMpos.le
      _ = M * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-! ### Section 2: General Abel summation for `Chebyshev.psi` -/

lemma psi_step_diff {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n - 1 : ℕ) : ℝ) = vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

lemma integral_psi_mul_on_unit {a b : ℝ} {k : ℕ} (ha : (k : ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ (k : ℝ) + 1) {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'cont : ContinuousOn f' (Set.Icc a b)) :
    ∫ t in a..b, Chebyshev.psi t * f' t = Chebyshev.psi (k : ℝ) * (f b - f a) := by
  have hae : ∀ t ∈ Set.Ioo a b, Chebyshev.psi t * f' t = Chebyshev.psi (k : ℝ) * f' t := by
    intro t ht
    have hfl : ⌊t⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [ht.1] : 0 ≤ t)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Chebyshev.psi_eq_psi_coe_floor t, hfl]
  have heq : ∫ t in a..b, Chebyshev.psi t * f' t = ∫ t in a..b, Chebyshev.psi (k : ℝ) * f' t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hmem : ∀ᵐ t ∂volume, t ≠ b := by
      have : ({b} : Set ℝ) =ᵐ[volume] (∅ : Set ℝ) := by simp
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ b} = 0)] with t ht using ht
    filter_upwards [hmem] with t htb ht_ioc
    rw [Set.uIoc_of_le hab] at ht_ioc
    exact hae t ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htb⟩
  rw [heq, intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hab] at ht))
    (hf'cont.intervalIntegrable_of_Icc hab)

/-- Exact Abel summation for `Chebyshev.psi` on `[a, b]` (`1 ≤ a ≤ b`) against any `C¹` function `f`. -/
lemma psi_abel_summation {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'cont : ContinuousOn f' (Set.Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n * f (n : ℝ) =
      Chebyshev.psi b * f b - Chebyshev.psi a * f a - ∫ t in a..b, Chebyshev.psi t * f' t := by
  set Na := ⌊a⌋₊ with hNa
  set Nb := ⌊b⌋₊ with hNb
  have hleN : Na ≤ Nb := Nat.floor_le_floor hab
  have ha_ge : (Na : ℝ) ≤ a := Nat.floor_le (by linarith)
  have ha_lt : a < (Na : ℝ) + 1 := Nat.lt_floor_add_one a
  have hb_ge : (Nb : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hb_lt : b < (Nb : ℝ) + 1 := Nat.lt_floor_add_one b
  -- First prove the integer-endpoint version `∫_{Na}^{Nb} ψ(t) f'(t) dt` by induction on `Nb - Na`.
  -- Handle `Na = Nb` directly first.
  by_cases hEq : Na = Nb
  · have hIoc : Finset.Ioc Na Nb = ∅ := by rw [hEq]; simp
    rw [hIoc, Finset.sum_empty]
    have hb_le : b ≤ (Na : ℝ) + 1 := by rw [hEq]; exact hb_lt.le
    rw [integral_psi_mul_on_unit ha_ge hab hb_le hderiv hf'cont]
    rw [Chebyshev.psi_eq_psi_coe_floor b, Chebyshev.psi_eq_psi_coe_floor a, ← hNa, ← hNb, hEq]
    ring
  · have hltN : Na < Nb := lt_of_le_of_ne hleN hEq
    -- Break `[a, b]` into `[a, Na+1]`, `[Na+1, Nb]`, `[Nb, b]`.
    have hNa1_le_Nb : (Na : ℝ) + 1 ≤ (Nb : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hltN)
    have h_int_piece : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
        IntervalIntegrable (fun t => Chebyshev.psi t * f' t) volume u v := by
      intro u v hau huv hvb
      -- `ψ` is monotone and `f'` is continuous on `[u, v]`
      have hψ_int : IntervalIntegrable Chebyshev.psi volume u v :=
        Chebyshev.psi_mono.intervalIntegrable
      have hf'_bdd : ∀ t ∈ Set.uIcc u v, ‖f' t‖ ≤ ‖f' t‖ := fun _ _ => le_rfl
      have hsub : Set.uIcc u v ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le huv]
        exact Set.Icc_subset_Icc hau hvb
      have hcont : ContinuousOn f' (Set.uIcc u v) := hf'cont.mono hsub
      exact hψ_int.mul_continuousOn hcont
    -- Split `∫_a^b = ∫_a^{Na+1} + ∫_{Na+1}^{Nb} + ∫_{Nb}^b`.
    have hsplit1 :
        ∫ t in a..b, Chebyshev.psi t * f' t =
          (∫ t in a..((Na : ℝ) + 1), Chebyshev.psi t * f' t) +
          (∫ t in ((Na : ℝ) + 1)..(Nb : ℝ), Chebyshev.psi t * f' t) +
          (∫ t in (Nb : ℝ)..b, Chebyshev.psi t * f' t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (h_int_piece a ((Na : ℝ) + 1) le_rfl ha_lt.le (hNa1_le_Nb.trans hb_ge))
        (h_int_piece ((Na : ℝ) + 1) (Nb : ℝ) ha_lt.le hNa1_le_Nb hb_ge)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (h_int_piece a (Nb : ℝ) le_rfl (ha_lt.le.trans hNa1_le_Nb) hb_ge)
        (h_int_piece (Nb : ℝ) b (ha_lt.le.trans hNa1_le_Nb) hb_ge le_rfl)
      linarith
    have hleft : ∫ t in a..((Na : ℝ) + 1), Chebyshev.psi t * f' t =
        Chebyshev.psi (Na : ℝ) * (f ((Na : ℝ) + 1) - f a) :=
      integral_psi_mul_on_unit ha_ge ha_lt.le le_rfl
        (fun t ht => hderiv t ⟨ht.1, ht.2.trans (hNa1_le_Nb.trans hb_ge)⟩)
        (hf'cont.mono (Set.Icc_subset_Icc le_rfl (hNa1_le_Nb.trans hb_ge)))
    have hright : ∫ t in (Nb : ℝ)..b, Chebyshev.psi t * f' t =
        Chebyshev.psi (Nb : ℝ) * (f b - f (Nb : ℝ)) :=
      integral_psi_mul_on_unit le_rfl hb_ge hb_lt.le
        (fun t ht => hderiv t ⟨(ha_lt.le.trans hNa1_le_Nb).trans ht.1, ht.2⟩)
        (hf'cont.mono (Set.Icc_subset_Icc (ha_lt.le.trans hNa1_le_Nb) le_rfl))
    -- Compute middle integral `∫_{Na+1}^{Nb}` by induction on `m = Nb - (Na + 1)`.
    have hmid : ∀ M : ℕ, Na + 1 ≤ M → (M : ℝ) ≤ b →
        ∫ t in ((Na : ℝ) + 1)..(M : ℝ), Chebyshev.psi t * f' t =
          Chebyshev.psi (M : ℝ) * f (M : ℝ) - Chebyshev.psi (Na : ℝ) * f ((Na : ℝ) + 1) -
            ∑ n ∈ Finset.Ioc Na M, vonMangoldt n * f (n : ℝ) := by
      intro M hM hMb
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hm : Na + 1 ≤ m
        · have hm_le_b : (m : ℝ) ≤ b := le_trans (by exact_mod_cast Nat.le_succ m) hMb
          have hstep_int := intervalIntegral.integral_add_adjacent_intervals
            (h_int_piece ((Na : ℝ) + 1) (m : ℝ) ha_lt.le (by exact_mod_cast hm) hm_le_b)
            (h_int_piece (m : ℝ) ((m + 1 : ℕ) : ℝ)
              (ha_lt.le.trans (by exact_mod_cast hm)) (by exact_mod_cast Nat.le_succ m) hMb)
          have hunit : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Chebyshev.psi t * f' t =
              Chebyshev.psi (m : ℝ) * (f ((m + 1 : ℕ) : ℝ) - f (m : ℝ)) := by
            refine integral_psi_mul_on_unit le_rfl (by push_cast; linarith) (by push_cast; linarith)
              (fun t ht => hderiv t ⟨(ha_lt.le.trans (by exact_mod_cast hm)).trans ht.1, ht.2.trans hMb⟩)
              (hf'cont.mono (Set.Icc_subset_Icc (ha_lt.le.trans (by exact_mod_cast hm)) hMb))
          have hIoc : Finset.Ioc Na (m + 1) = insert (m + 1) (Finset.Ioc Na m) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
          have hdiff := psi_step_diff (n := m + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hdiff
          have hih := ih hm hm_le_b
          rw [← hstep_int, hih, hunit]
          linear_combination -f ((m + 1 : ℕ) : ℝ) * hdiff
        · have hmEq : m = Na := by omega
          subst hmEq
          have hsame : ((Na + 1 : ℕ) : ℝ) = (Na : ℝ) + 1 := by push_cast; rfl
          rw [hsame, intervalIntegral.integral_same]
          have hIoc : Finset.Ioc Na (Na + 1) = {Na + 1} := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          rw [hIoc, Finset.sum_singleton]
          have hdiff := psi_step_diff (n := Na + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hdiff
          rw [← hsame]
          linear_combination -f ((Na + 1 : ℕ) : ℝ) * hdiff
    have hmidNb := hmid Nb (Nat.succ_le_of_lt hltN) hb_ge
    rw [hsplit1, hleft, hmidNb, hright]
    rw [Chebyshev.psi_eq_psi_coe_floor b, Chebyshev.psi_eq_psi_coe_floor a, ← hNa, ← hNb]
    ring

/-- Subtracting the main term `∫_a^b f(t) dt` from `psi_abel_summation` expresses the error
solely in terms of `E(t) = Chebyshev.psi t - t`. -/
lemma psi_abel_summation_error {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'cont : ContinuousOn f' (Set.Icc a b)) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n * f (n : ℝ)) - ∫ t in a..b, f t =
      (Chebyshev.psi b - b) * f b - (Chebyshev.psi a - a) * f a -
        ∫ t in a..b, (Chebyshev.psi t - t) * f' t := by
  have h1 := psi_abel_summation ha hab hderiv hf'cont
  have hfcont : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  -- Integration by parts for `t * f(t)`: `∫_a^b (f(t) + t f'(t)) dt = b f(b) - a f(a)`.
  have hibp : ∫ t in a..b, (f t + t * f' t) = b * f b - a * f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * f t) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := (hasDerivAt_id t).mul (hderiv t ht)
      convert h using 1
      · ext x; rfl
      · simp only [id_eq]; ring
    · exact (hfcont.add (continuousOn_id.mul hf'cont)).intervalIntegrable_of_Icc hab
  have h_int_f : IntervalIntegrable f volume a b := hfcont.intervalIntegrable_of_Icc hab
  have h_int_tf' : IntervalIntegrable (fun t => t * f' t) volume a b :=
    (continuousOn_id.mul hf'cont).intervalIntegrable_of_Icc hab
  have h_int_psi : IntervalIntegrable (fun t => Chebyshev.psi t * f' t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (by rwa [Set.uIcc_of_le hab])
  rw [intervalIntegral.integral_add h_int_f h_int_tf'] at hibp
  have hsub_int : ∫ t in a..b, (Chebyshev.psi t - t) * f' t =
      (∫ t in a..b, Chebyshev.psi t * f' t) - ∫ t in a..b, t * f' t := by
    have heq : (fun t => (Chebyshev.psi t - t) * f' t) =
        fun t => Chebyshev.psi t * f' t - t * f' t := by ext t; ring
    rw [heq, intervalIntegral.integral_sub h_int_psi h_int_tf']
  rw [h1, hsub_int]
  linarith

/-! ### Section 3: Prime-vs-von-Mangoldt comparison (prime power tail is `O(1)`) -/

/-- Prime power tail: `∑_{n ∈ Icc 2 N, ¬ n.Prime} Λ(n) / (n log n) ≤ 2`. -/
lemma sum_vonMangoldt_nonprime_div_mul_log_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n.Prime),
      vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 := by
  -- Every non-prime `n ≥ 2` with `Λ(n) ≠ 0` is a prime power `p^k` with `k ≥ 2`,
  -- so `Λ(n) / (n log n) = 1 / (k p^k) ≤ 1 / (2 p^k) ≤ 1 / p^k`.
  -- Better: every such `n = p^k` (`k ≥ 2`) has `Λ(n) ≤ log n`, so `Λ(n) / (n log n) ≤ 1 / n`.
  -- Map `n = p^k` (`k ≥ 2`) injectively to `(p, k) ∈ primes × Icc 2 N`, and sum `1 / p^k`!
  let S := (Finset.Icc 2 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hfilt :
      ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n.Prime),
        vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) =
      ∑ n ∈ S, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro n hn; rcases Finset.mem_filter.mp hn with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · intro n hn hnot
      rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
      have hnp : ¬ IsPrimePow n := fun hp => hnot (Finset.mem_filter.mpr ⟨h1, h2, hp⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_div]
  rw [hfilt]
  have hterm : ∀ n ∈ S, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hle : vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    rw [div_le_div_iff₀ (mul_pos hnpos hlogpos) hnpos]
    nlinarith
  calc ∑ n ∈ S, vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))
      ≤ ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k) := by
        -- Embed `S` into `primes × Icc 2 N` via `n ↦ (n.minFac, n.factorization n.minFac)`
        let T := ((Finset.Icc 2 N).filter Nat.Prime) ×ˢ Finset.Icc 2 N
        rw [← Finset.sum_product']
        let emb : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
        have hprimepow_emb : ∀ p k : ℕ, p.Prime → 0 < k → emb (p ^ k) = (p, k) := by
          intro p k hp hk
          have hmf : (p ^ k).minFac = p := by
            have hlt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
            have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
            have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
            have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
            exact (Nat.dvd_prime hp).mp hdvd_p |>.resolve_left hmp.ne_one
          have hfac : (p ^ k).factorization p = k := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp, smul_eq_mul, mul_one]
          dsimp only [emb]
          rw [hmf, hfac]
        have hmem : ∀ n ∈ S, emb n ∈ T := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnp, hpp⟩
          rcases Finset.mem_Icc.mp hnIcc with ⟨hn2, hnN⟩
          obtain ⟨p, k, hp_nat, hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
          have hemb := hprimepow_emb p k hp_nat hkpos
          have hk2 : 2 ≤ k := by
            by_contra hklt
            have hk1 : k = 1 := by omega
            subst hk1; rw [pow_one] at hnp; exact hnp hp_nat
          have hpN : p ≤ N := (Nat.le_of_dvd (by omega) (dvd_pow_self p (by omega))).trans hnN
          have hkN : k ≤ N := by
            have h1 : k < 2 ^ k := Nat.lt_two_pow_self
            have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
            omega
          rw [hemb]
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_nat.two_le, hpN⟩,
            hp_nat⟩, Finset.mem_Icc.mpr ⟨hk2, hkN⟩⟩
        have hinj : Set.InjOn emb (S : Set ℕ) := by
          intro n₁ h₁ n₂ h₂ heq
          have heval : ∀ n ∈ S, (emb n).1 ^ (emb n).2 = n := by
            intro n hn
            obtain ⟨p, k, hp_nat, hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp (Finset.mem_filter.mp hn).2.2
            rw [hprimepow_emb p k hp_nat hkpos]
          rw [← heval n₁ h₁, ← heval n₂ h₂, heq]
        have hval : ∀ n ∈ S, (1 : ℝ) / (n : ℝ) = (fun x : ℕ × ℕ => (1 : ℝ) / ((x.1 : ℝ) ^ x.2)) (emb n) := by
          intro n hn
          obtain ⟨p, k, hp_nat, hkpos, rfl⟩ := (isPrimePow_nat_iff n).mp (Finset.mem_filter.mp hn).2.2
          rw [hprimepow_emb p k hp_nat hkpos]
          simp
        rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := fun x : ℕ × ℕ => (1 : ℝ) / ((x.1 : ℝ) ^ x.2)) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
          (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (2 : ℝ) / ((p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
        have hshift : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k) ≤
            (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          have hmap : Finset.Icc 2 N ⊆ (Finset.range (N + 1)).image (fun j => j + 2) := by
            intro k hk; rcases Finset.mem_Icc.mp hk with ⟨h2, hN⟩
            exact Finset.mem_image.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
          calc ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k)
              ≤ ∑ k ∈ (Finset.range (N + 1)).image (fun j => j + 2), (1 : ℝ) / ((p : ℝ) ^ k) :=
                Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
            _ = ∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ (j + 2)) := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
            _ ≤ ∑ j ∈ Finset.range (N + 1), 1 / (p : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hpow : (1 : ℝ) / (p : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j := by
                  rw [one_div, ← inv_pow]
                  exact pow_le_pow_left₀ (by positivity) hinv j
                calc (1 : ℝ) / ((p : ℝ) ^ (j + 2))
                    = (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ) ^ j) := by rw [pow_add]; ring
                  _ ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j := by gcongr
        have hgeom : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
          have hs := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
          have h := hs.summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)
          rw [hs.tsum_eq] at h; norm_num at h; exact h
        calc ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k)
            ≤ (1 / (p : ℝ) ^ 2) * 2 := hshift.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
          _ = 2 / (p : ℝ) ^ 2 := by ring
    _ ≤ 2 := by
        have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
        have hsum_Icc2 : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
          by_cases hN2 : N < 2
          · have hE : Finset.Icc 2 N = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hE, Finset.sum_empty]; norm_num
          · have h1 := sum_inv_sq_le_two N
            have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)] at h1
            simp only [Nat.cast_one, one_pow, div_one] at h1
            linarith
        calc ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (2 : ℝ) / ((p : ℝ) ^ 2)
            ≤ ∑ n ∈ Finset.Icc 2 N, (2 : ℝ) / ((n : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = 2 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hsum_Icc2 (by norm_num)
          _ = 2 := mul_one 2

/-- For any bounded function `|g(n)| ≤ 1` and `2 ≤ a ≤ b`, replacing the prime sum
`∑_{a < p ≤ b} g(p) / p` by `∑_{a < n ≤ b} Λ(n) g(n) / (n log n)` costs at most `2`. -/
lemma abs_sum_prime_sub_vonMangoldt_le {a b : ℝ} (ha : 1 ≤ a) (_hab : a ≤ b)
    {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1) :
    |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, g p / (p : ℝ)) -
     (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n * (g n / ((n : ℝ) * Real.log (n : ℝ))))| ≤ 2 := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) Nat.Prime
    (fun n => vonMangoldt n * (g n / ((n : ℝ) * Real.log (n : ℝ))))).symm
  have hprime_eq :
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        vonMangoldt p * (g p / ((p : ℝ) * Real.log (p : ℝ))) =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, g p / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
    field_simp
  rw [hsplit, hprime_eq]
  have hsub : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, g p / (p : ℝ)) -
      ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, g p / (p : ℝ)) +
       ∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ¬ n.Prime),
         vonMangoldt n * (g n / ((n : ℝ) * Real.log (n : ℝ)))) =
      -(∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ¬ n.Prime),
         vonMangoldt n * (g n / ((n : ℝ) * Real.log (n : ℝ)))) := by ring
  rw [hsub, abs_neg]
  have hsub_set : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ¬ n.Prime) ⊆
      (Finset.Icc 2 ⌊b⌋₊).filter (fun n => ¬ n.Prime) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIoc, hnp⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    have h1 : 1 ≤ ⌊a⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.lt_floor_add_one a; rw [h0] at this; norm_num at this; linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hnp⟩
  calc |∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ¬ n.Prime),
          vonMangoldt n * (g n / ((n : ℝ) * Real.log (n : ℝ)))|
      ≤ ∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ¬ n.Prime),
          |vonMangoldt n * (g n / ((n : ℝ) * Real.log (n : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ¬ n.Prime),
          vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn2 : 2 ≤ n := by
          have h1 : 1 ≤ ⌊a⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
            intro h0; have := Nat.lt_floor_add_one a; rw [h0] at this; norm_num at this; linarith)
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
        have hdenom_pos : 0 < (n : ℝ) * Real.log (n : ℝ) :=
          mul_pos (by exact_mod_cast (by omega : 0 < n)) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
        rw [abs_mul, abs_div, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hdenom_pos]
        calc vonMangoldt n * (|g n| / ((n : ℝ) * Real.log (n : ℝ)))
            ≤ vonMangoldt n * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
              gcongr; exact hg n
          _ = vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by ring
    _ ≤ ∑ n ∈ (Finset.Icc 2 ⌊b⌋₊).filter (fun n => ¬ n.Prime),
          vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_set (fun n hn _ => by
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))))
    _ ≤ 2 := sum_vonMangoldt_nonprime_div_mul_log_le ⌊b⌋₊

/-! ### Section 4: Decay integral `∫_{u₀}^∞ exp(-c √w) dw` -/

lemma integral_exp_neg_sqrt_le {c : ℝ} (hc : 0 < c) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∫ w in A..B, Real.exp (-c * Real.sqrt w) ≤
      (2 / c ^ 2) * (c * Real.sqrt A + 1) * Real.exp (-c * Real.sqrt A) := by
  -- Antiderivative of `exp(-c √w)` is `F(w) = -(2/c²)(c √w + 1) exp(-c √w)`.
  let F : ℝ → ℝ := fun w => -(2 / c ^ 2) * (c * Real.sqrt w + 1) * Real.exp (-c * Real.sqrt w)
  have hderiv : ∀ w ∈ Set.uIcc A B, HasDerivAt F (Real.exp (-c * Real.sqrt w)) w := by
    intro w hw
    rw [Set.uIcc_of_le hAB] at hw
    have hw_pos : 0 < w := lt_of_lt_of_le hA hw.1
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt w)) w := by
      simpa [one_div] using Real.hasDerivAt_sqrt hw_pos.ne'
    have h1 : HasDerivAt (fun w => c * Real.sqrt w + 1) (c * (1 / (2 * Real.sqrt w))) w := by
      simpa using (hsqrt.const_mul c).add_const 1
    have h2 : HasDerivAt (fun w => Real.exp (-c * Real.sqrt w))
        (Real.exp (-c * Real.sqrt w) * (-c * (1 / (2 * Real.sqrt w)))) w := by
      have := (hsqrt.const_mul (-c)).exp
      simpa [mul_assoc] using this
    have hmul := ((h1.const_mul (-(2 / c ^ 2))).mul h2)
    convert hmul using 1
    have hsq : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hcont : ContinuousOn (fun w => Real.exp (-c * Real.sqrt w)) (Set.uIcc A B) := by
    refine Continuous.continuousOn ?_
    exact Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hFB_le : F B ≤ 0 := by
    dsimp only [F]
    have hpos : 0 ≤ (2 / c ^ 2) * (c * Real.sqrt B + 1) * Real.exp (-c * Real.sqrt B) := by positivity
    linarith
  dsimp only [F] at hFB_le ⊢
  linarith

/-! ### Section 5: Mertens 1, Mertens 2, and Euler product upper bound -/

/-- Mertens' first upper bound: `∑_{p ≤ x} (log p) / p ≤ log x + C₁` for all `x ≥ 2`. -/
lemma mertens_first_upper :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log x + C₁ := by
  obtain ⟨c, hc, M, hM, hPNT⟩ := strongPNT_explicit
  -- Use `∑_{p ≤ x} (log p)/p ≤ ∑_{n ≤ x} Λ(n)/n = log x + O(1)` via `psi_abel_summation_error` on `[2, x]` with `f(t) = 1/t`.
  let C_int : ℝ := M * (2 / c ^ 2) * (c * Real.sqrt (Real.log 2) + 1) * Real.exp (-c * Real.sqrt (Real.log 2))
  let C₁ : ℝ := Real.log 2 / 2 + 2 * M + C_int + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₁ : 0 < C₁ := by dsimp only [C₁, C_int]; positivity
  refine ⟨C₁, hC₁, fun x hx => ?_⟩
  have hIcc_split : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      insert 2 ((Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc, Nat.floor_ofNat]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hgt, h2⟩, hp⟩
    · rintro (rfl | ⟨⟨hlo, hhi⟩, hp⟩)
      · exact ⟨⟨by decide, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hhi⟩, hp⟩
  rw [hIcc_split, Finset.sum_insert (by simp)]
  have hle_von :
      ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ n ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊, vonMangoldt n * ((1 : ℝ) / (n : ℝ)) := by
    have hprime_eq :
        ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, vonMangoldt p * ((1 : ℝ) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]; ring
    rw [hprime_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x, HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(1 : ℝ) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    simpa [one_div, neg_div] using hasDerivAt_inv ht0
  have hf'cont : ContinuousOn (fun t : ℝ => -(1 : ℝ) / t ^ 2) (Set.Icc (2 : ℝ) x) :=
    (continuousOn_const.div (continuousOn_pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.1])))
  have habel := psi_abel_summation_error (by norm_num : (1 : ℝ) ≤ 2) hx hderiv hf'cont
  have hint_main : ∫ t in (2 : ℝ)..x, (1 : ℝ) / t = Real.log x - Real.log 2 := by
    rw [integral_one_div_of_pos (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < x)]
    rw [Real.log_div (by linarith) (by norm_num)]
  have herr_b : |(Chebyshev.psi x - x) * (1 / x)| ≤ M := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / x)]
    have h1 := hPNT x hx
    have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    have hxpos : (0 : ℝ) < x := by linarith
    calc |Chebyshev.psi x - x| * (1 / x)
        ≤ (M * x * 1) * (1 / x) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = M := by field_simp
  have herr_a : |(Chebyshev.psi 2 - 2) * (1 / 2)| ≤ M := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have h1 := hPNT 2 le_rfl
    have hexp : Real.exp (-c * Real.sqrt (Real.log 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log 2)])
    calc |Chebyshev.psi 2 - 2| * (1 / 2)
        ≤ (M * 2 * 1) * (1 / 2) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = M := by ring
  have herr_int : |∫ t in (2 : ℝ)..x, (Chebyshev.psi t - t) * (-(1 : ℝ) / t ^ 2)| ≤ C_int := by
    have hbound : ∀ t ∈ Set.Icc (2 : ℝ) x,
        |(Chebyshev.psi t - t) * (-(1 : ℝ) / t ^ 2)| ≤
          M * Real.exp (-c * Real.sqrt (Real.log t)) / t := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1]
      rw [abs_mul, neg_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / t ^ 2)]
      calc |Chebyshev.psi t - t| * (1 / t ^ 2)
          ≤ (M * t * Real.exp (-c * Real.sqrt (Real.log t))) * (1 / t ^ 2) :=
            mul_le_mul_of_nonneg_right (hPNT t ht.1) (by positivity)
        _ = M * Real.exp (-c * Real.sqrt (Real.log t)) / t := by field_simp
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (2 : ℝ)) (b := x) hx
      (f := fun t => (Chebyshev.psi t - t) * (-(1 : ℝ) / t ^ 2))
      (g := fun t => M * Real.exp (-c * Real.sqrt (Real.log t)) / t)
      (by
        filter_upwards with t ht
        rw [Real.norm_eq_abs]
        exact hbound t ⟨ht.1.le, ht.2⟩)
      (by
        refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
        have hcont1 : ContinuousOn (fun t : ℝ => M * Real.exp (-c * Real.sqrt (Real.log t))) (Set.Icc 2 x) :=
          continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
              (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])))))
        exact hcont1.div continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1])))
    rw [Real.norm_eq_abs] at hnorm
    -- Change variables `w = log t` (`t = exp w`, `dt = exp w dw`)
    have hchg : ∫ t in (2 : ℝ)..x, M * Real.exp (-c * Real.sqrt (Real.log t)) / t =
        M * ∫ w in Real.log 2..Real.log x, Real.exp (-c * Real.sqrt w) := by
      have hsub := intervalIntegral.integral_comp_mul_deriv'
        (f := Real.exp) (f' := Real.exp) (g := fun t => M * Real.exp (-c * Real.sqrt (Real.log t)) / t)
        (a := Real.log 2) (b := Real.log x)
        (fun w _ => Real.hasDerivAt_exp w)
        Real.continuous_exp.continuousOn
        (by
          have h1 : Set.image Real.exp (Set.uIcc (Real.log 2) (Real.log x)) ⊆ Set.Ioi (0 : ℝ) := by
            rintro _ ⟨w, _, rfl⟩; exact Real.exp_pos w
          have hcont : ContinuousOn (fun t : ℝ => M * Real.exp (-c * Real.sqrt (Real.log t)) / t) (Set.Ioi 0) :=
            (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
                (Real.continuousOn_log.mono fun t ht => ne_of_gt ht))))).div
              continuousOn_id (fun t ht => ne_of_gt ht)
          exact hcont.mono h1)
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by linarith : (0 : ℝ) < x)] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp only [Function.comp_apply]
      have he : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
      rw [Real.log_exp]
      field_simp
    rw [hchg] at hnorm
    have hint_le := integral_exp_neg_sqrt_le hc hlog2 (Real.log_le_log (by norm_num) hx)
    calc |∫ t in (2 : ℝ)..x, (Chebyshev.psi t - t) * (-(1 : ℝ) / t ^ 2)|
        ≤ M * ∫ w in Real.log 2..Real.log x, Real.exp (-c * Real.sqrt w) := hnorm
      _ ≤ M * ((2 / c ^ 2) * (c * Real.sqrt (Real.log 2) + 1) * Real.exp (-c * Real.sqrt (Real.log 2))) :=
          mul_le_mul_of_nonneg_left hint_le hM.le
      _ = C_int := by dsimp only [C_int]; ring
  have hdiff_le :
      (∑ n ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊, vonMangoldt n * ((1 : ℝ) / (n : ℝ))) -
        (Real.log x - Real.log 2) ≤ 2 * M + C_int := by
    rw [← hint_main, habel]
    have h1 := le_abs_self ((Chebyshev.psi x - x) * (1 / x))
    have h2 := neg_le_abs ((Chebyshev.psi 2 - 2) * (1 / 2))
    have h3 := neg_le_abs (∫ t in (2 : ℝ)..x, (Chebyshev.psi t - t) * (-(1 : ℝ) / t ^ 2))
    linarith
  have h2_le : Real.log ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.log 2 / 2 := by norm_num
  rw [h2_le]
  dsimp only [C₁]
  linarith

/-- Mertens' second upper bound on `(q, Z]`: `∑_{q < p ≤ Z} 1 / p ≤ log(log Z / log q) + C₂`. -/
lemma mertens_second_interval :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ q Z : ℝ, 2 ≤ q → q ≤ Z →
      ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log Z / Real.log q) + C₂ := by
  obtain ⟨c, hc, M, hM, hPNT⟩ := strongPNT_explicit
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_int : ℝ := (M * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2)) *
    ((2 / c ^ 2) * (c * Real.sqrt (Real.log 2) + 1) * Real.exp (-c * Real.sqrt (Real.log 2)))
  let C₂ : ℝ := 2 + 2 * (M / Real.log 2) + C_int + 1
  refine ⟨C₂, by dsimp only [C₂, C_int]; positivity, fun q Z hq hqZ => ?_⟩
  have hcomp := abs_sum_prime_sub_vonMangoldt_le (a := q) (b := Z) (by linarith) hqZ
    (g := fun _ => 1) (fun _ => by norm_num)
  have hderiv : ∀ t ∈ Set.Icc q Z,
      HasDerivAt (fun t : ℝ => (1 : ℝ) / (t * Real.log t))
        (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hd : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log htpos.ne')
    have hinv := hd.inv (mul_pos htpos hlogpos).ne'
    convert hinv using 1
    · ext x; simp [one_div]
    · field_simp [htpos.ne', hlogpos.ne']
  have hf'cont : ContinuousOn (fun t : ℝ => -((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) (Set.Icc q Z) := by
    refine ContinuousOn.neg ?_
    have hlogc : ContinuousOn Real.log (Set.Icc q Z) :=
      Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])
    refine (hlogc.add continuousOn_const).div ((continuousOn_pow 2).mul (hlogc.pow 2)) ?_
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact (mul_pos (pow_pos htpos 2) (pow_pos hlogpos 2)).ne'
  have habel := psi_abel_summation_error (by linarith : 1 ≤ q) hqZ hderiv hf'cont
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hint_main : ∫ t in q..Z, (1 : ℝ) / (t * Real.log t) = Real.log (Real.log Z / Real.log q) := by
    rw [Real.log_div hlogZ_pos.ne' hlogq_pos.ne']
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t)) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hqZ] at ht
      have htpos : 0 < t := by linarith [ht.1]
      have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h := (Real.hasDerivAt_log hlogpos.ne').comp t (Real.hasDerivAt_log htpos.ne')
      convert h using 1
      · ext y; rfl
      · simp only [one_div, mul_inv, mul_comm]
    · refine ContinuousOn.intervalIntegrable_of_Icc hqZ ?_
      have hlogc : ContinuousOn Real.log (Set.Icc q Z) :=
        Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])
      exact continuousOn_const.div (continuousOn_id.mul hlogc) fun t ht =>
        (mul_pos (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1]))).ne'
  have herr_end : ∀ t : ℝ, 2 ≤ t → |(Chebyshev.psi t - t) * (1 / (t * Real.log t))| ≤ M / Real.log 2 := by
    intro t ht2
    have htpos : 0 < t := by linarith
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have hlogpos : 0 < Real.log t := lt_of_lt_of_le hlog2 hlogt
    have hexp : Real.exp (-c * Real.sqrt (Real.log t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t)])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (t * Real.log t))]
    calc |Chebyshev.psi t - t| * (1 / (t * Real.log t))
        ≤ (M * t * 1) * (1 / (t * Real.log t)) := by
          gcongr
          exact (hPNT t ht2).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = M / Real.log t := by field_simp
      _ ≤ M / Real.log 2 := div_le_div_of_nonneg_left hM.le hlog2 hlogt
  have herr_int :
      |∫ t in q..Z, (Chebyshev.psi t - t) * (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))| ≤ C_int := by
    let K := M * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2)
    have hbound : ∀ t ∈ Set.Icc q Z,
        |(Chebyshev.psi t - t) * (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))| ≤
          K * Real.exp (-c * Real.sqrt (Real.log t)) / t := by
      intro t ht
      have ht2 : 2 ≤ t := hq.trans ht.1
      have htpos : 0 < t := by linarith
      have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      have hlogpos : 0 < Real.log t := lt_of_lt_of_le hlog2 hlogt
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))]
      have hfrac : (Real.log t + 1) / (Real.log t) ^ 2 ≤ 1 / Real.log 2 + 1 / (Real.log 2) ^ 2 := by
        have h1 : (Real.log t + 1) / (Real.log t) ^ 2 = 1 / Real.log t + 1 / (Real.log t) ^ 2 := by
          field_simp
        rw [h1]
        have ha : 1 / Real.log t ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2 hlogt
        have hb : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hlog2 2) (pow_le_pow_left₀ hlog2.le hlogt 2)
        linarith
      calc |Chebyshev.psi t - t| * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
          ≤ (M * t * Real.exp (-c * Real.sqrt (Real.log t))) *
              ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) :=
            mul_le_mul_of_nonneg_right (hPNT t ht2) (by positivity)
        _ = M * ((Real.log t + 1) / (Real.log t) ^ 2) * Real.exp (-c * Real.sqrt (Real.log t)) / t := by
            field_simp
        _ ≤ K * Real.exp (-c * Real.sqrt (Real.log t)) / t := by
            dsimp only [K]; gcongr
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := q) (b := Z) hqZ
      (f := fun t => (Chebyshev.psi t - t) * (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))))
      (g := fun t => K * Real.exp (-c * Real.sqrt (Real.log t)) / t)
      (by
        filter_upwards with t ht
        rw [Real.norm_eq_abs]
        exact hbound t ⟨ht.1.le, ht.2⟩)
      (by
        refine ContinuousOn.intervalIntegrable_of_Icc hqZ ?_
        have hcont1 : ContinuousOn (fun t : ℝ => K * Real.exp (-c * Real.sqrt (Real.log t))) (Set.Icc q Z) :=
          continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
              (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])))))
        exact hcont1.div continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1])))
    rw [Real.norm_eq_abs] at hnorm
    have hchg : ∫ t in q..Z, K * Real.exp (-c * Real.sqrt (Real.log t)) / t =
        K * ∫ w in Real.log q..Real.log Z, Real.exp (-c * Real.sqrt w) := by
      have hsub := intervalIntegral.integral_comp_mul_deriv'
        (f := Real.exp) (f' := Real.exp) (g := fun t => K * Real.exp (-c * Real.sqrt (Real.log t)) / t)
        (a := Real.log q) (b := Real.log Z)
        (fun w _ => Real.hasDerivAt_exp w)
        Real.continuous_exp.continuousOn
        (by
          have h1 : Set.image Real.exp (Set.uIcc (Real.log q) (Real.log Z)) ⊆ Set.Ioi (0 : ℝ) := by
            rintro _ ⟨w, _, rfl⟩; exact Real.exp_pos w
          have hcont : ContinuousOn (fun t : ℝ => K * Real.exp (-c * Real.sqrt (Real.log t)) / t) (Set.Ioi 0) :=
            (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
                (Real.continuousOn_log.mono fun t ht => ne_of_gt ht))))).div
              continuousOn_id (fun t ht => ne_of_gt ht)
          exact hcont.mono h1)
      rw [Real.exp_log (by linarith : 0 < q), Real.exp_log (by linarith : 0 < Z)] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp only [Function.comp_apply]
      have he : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
      rw [Real.log_exp]; field_simp
    rw [hchg] at hnorm
    have hlog2q : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq
    have hint_le : ∫ w in Real.log q..Real.log Z, Real.exp (-c * Real.sqrt w) ≤
        ∫ w in Real.log 2..Real.log Z, Real.exp (-c * Real.sqrt w) := by
      have hcont : Continuous (fun w : ℝ => Real.exp (-c * Real.sqrt w)) := by fun_prop
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (a := Real.log 2) (b := Real.log q) (c := Real.log Z)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have hnn : 0 ≤ ∫ w in Real.log 2..Real.log q, Real.exp (-c * Real.sqrt w) :=
        intervalIntegral.integral_nonneg hlog2q (fun _ _ => (Real.exp_pos _).le)
      linarith
    have hint2 := integral_exp_neg_sqrt_le hc hlog2 (Real.log_le_log (by norm_num) (hq.trans hqZ))
    calc |∫ t in q..Z, (Chebyshev.psi t - t) * (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))|
        ≤ K * ∫ w in Real.log q..Real.log Z, Real.exp (-c * Real.sqrt w) := hnorm
      _ ≤ K * ∫ w in Real.log 2..Real.log Z, Real.exp (-c * Real.sqrt w) :=
          mul_le_mul_of_nonneg_left hint_le (by dsimp only [K]; positivity)
      _ ≤ K * ((2 / c ^ 2) * (c * Real.sqrt (Real.log 2) + 1) * Real.exp (-c * Real.sqrt (Real.log 2))) :=
          mul_le_mul_of_nonneg_left hint2 (by dsimp only [K]; positivity)
      _ = C_int := rfl
  have hmain_le :
      (∑ n ∈ Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊, vonMangoldt n * ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) -
        Real.log (Real.log Z / Real.log q) ≤ 2 * (M / Real.log 2) + C_int := by
    rw [← hint_main, habel]
    have h1 := (le_abs_self _).trans (herr_end Z (hq.trans hqZ))
    have h2 := (neg_le_abs _).trans (herr_end q hq)
    have h3 := (neg_le_abs _).trans herr_int
    linarith
  have hcomp_le := (le_abs_self _).trans hcomp
  dsimp only [C₂]
  linarith

/-- Mertens' Euler product upper bound: for `c ≥ 0`, `∏_{q < p ≤ Z} (1 + c s(p)/p) ≤ C (log Z / log q)^c`. -/
lemma mertens_prod_sWeight_upper (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ q Z : ℝ, 2 ≤ q → q ≤ Z →
      ∏ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (1 + c * sWeight p / (p : ℝ)) ≤
        C * (Real.log Z / Real.log q) ^ c := by
  obtain ⟨C₂, _, hM2⟩ := mertens_second_interval
  refine ⟨Real.exp (c * (C₂ + 12)), Real.exp_pos _, fun q Z hq hqZ => ?_⟩
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hsum_s :
      ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, c * sWeight p / (p : ℝ) ≤
        c * (Real.log (Real.log Z / Real.log q) + C₂ + 12) := by
    have hterm : ∀ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
        c * sWeight p / (p : ℝ) ≤ c * (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hs := sWeight_prime_le_one_add hpp
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      calc c * sWeight p / (p : ℝ)
          ≤ c * (1 + 6 / (p : ℝ)) / (p : ℝ) := by gcongr
        _ = c * (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) := by field_simp
    have hsq_le : ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (6 : ℝ) / ((p : ℝ) ^ 2) ≤ 12 := by
      have hsub : (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime ⊆ Finset.Icc 1 ⌊Z⌋₊ := by
        intro p hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
      calc ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (6 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (6 : ℝ) / ((n : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 6 * ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 6 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two ⌊Z⌋₊) (by norm_num)
        _ = 12 := by norm_num
    calc ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, c * sWeight p / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, c * (1 / (p : ℝ) + 6 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = c * ((∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
               (∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (6 : ℝ) / ((p : ℝ) ^ 2))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ c * (Real.log (Real.log Z / Real.log q) + C₂ + 12) := by
          gcongr; linarith [hM2 q Z hq hqZ, hsq_le]
  calc ∏ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (1 + c * sWeight p / (p : ℝ))
      ≤ Real.exp (∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, c * sWeight p / (p : ℝ)) :=
        prod_one_add_le_exp_sum _ (fun p _ => div_nonneg (mul_nonneg hc (sWeight_nonneg p)) (Nat.cast_nonneg p))
    _ ≤ Real.exp (c * (Real.log (Real.log Z / Real.log q) + C₂ + 12)) := Real.exp_le_exp.mpr hsum_s
    _ = Real.exp (c * (C₂ + 12)) * Real.exp (Real.log (Real.log Z / Real.log q) * c) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (c * (C₂ + 12)) * (Real.log Z / Real.log q) ^ c := by
        rw [Real.rpow_def_of_pos (div_pos hlogZ_pos hlogq_pos)]

/-! ### Section 6: Cosine integral lower bound `∫_A^B cos(τ w) / w dw ≥ -2` -/

lemma integral_cos_div_ge_neg_two_unit {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    -2 ≤ ∫ u in a..b, Real.cos u / u := by
  -- Integration by parts: `∫_a^b cos(u) / u du = sin(b)/b - sin(a)/a + ∫_a^b sin(u) / u² du`.
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => Real.sin u / u) (Real.cos u / u - Real.sin u / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have h := (Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu0
    convert h using 1
    · ext y; rfl
    · simp only [id_eq]; field_simp
  have hcont_cos : ContinuousOn (fun u : ℝ => Real.cos u / u) (Set.uIcc a b) :=
    Real.continuous_cos.continuousOn.div continuousOn_id (fun u hu => by rw [Set.uIcc_of_le hab] at hu; exact ne_of_gt (by linarith [hu.1]))
  have hcont_sin : ContinuousOn (fun u : ℝ => Real.sin u / u ^ 2) (Set.uIcc a b) :=
    Real.continuous_sin.continuousOn.div (continuousOn_pow 2)
      (fun u hu => pow_ne_zero 2 (by rw [Set.uIcc_of_le hab] at hu; exact ne_of_gt (by linarith [hu.1])))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_cos.sub hcont_sin).intervalIntegrable)
  rw [intervalIntegral.integral_sub hcont_cos.intervalIntegrable hcont_sin.intervalIntegrable] at hibp
  have hsin_int : |∫ u in a..b, Real.sin u / u ^ 2| ≤ 1 / a - 1 / b := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := a) (b := b) hab
      (f := fun u => Real.sin u / u ^ 2)
      (g := fun u => 1 / u ^ 2)
      (by
        filter_upwards with u hu
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (by linarith [hu.1] : 0 < u) 2)]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one u) (by positivity))
      (ContinuousOn.intervalIntegrable_of_Icc hab
        (continuousOn_const.div (continuousOn_pow 2) (fun u hu => pow_ne_zero 2 (ne_of_gt (by linarith [hu.1])))))
    rw [Real.norm_eq_abs] at hnorm
    have hval : ∫ u in a..b, (1 : ℝ) / u ^ 2 = 1 / a - 1 / b := by
      have hd : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ => -(1 : ℝ) / u) (1 / u ^ 2) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := by linarith [hu.1]
        convert (hasDerivAt_inv hu0).neg using 1
        · ext y; simp [neg_div, one_div]
        · simp [one_div]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (ContinuousOn.intervalIntegrable_of_Icc hab
          (continuousOn_const.div (continuousOn_pow 2) (fun u hu => pow_ne_zero 2 (ne_of_gt (by linarith [hu.1])))))]
      ring
    rwa [hval] at hnorm
  have h1 : |Real.sin b / b| ≤ 1 / b := by
    rw [abs_div, abs_of_pos (by linarith : 0 < b)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one b) (by linarith)
  have h2 : |Real.sin a / a| ≤ 1 / a := by
    rw [abs_div, abs_of_pos (by linarith : 0 < a)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one a) (by linarith)
  have h3 : 1 / a ≤ 1 := (div_le_one (by linarith)).mpr ha
  have h4 := neg_le_abs (Real.sin b / b)
  have h5 := le_abs_self (Real.sin a / a)
  have h6 := neg_le_abs (∫ u in a..b, Real.sin u / u ^ 2)
  linarith

/-- Uniform lower bound `∫_A^B cos(τ w) / w dw ≥ -2` for ALL `0 < A ≤ B` and `τ ∈ ℝ`. -/
lemma integral_cos_div_ge_neg_two {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (τ : ℝ) :
    -2 ≤ ∫ w in A..B, Real.cos (τ * w) / w := by
  -- Reduce to `τ ≥ 0` by evenness of `cos`.
  have heven : ∫ w in A..B, Real.cos (τ * w) / w = ∫ w in A..B, Real.cos (|τ| * w) / w := by
    refine intervalIntegral.integral_congr fun w _ => ?_
    rcases le_total 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
  rw [heven]
  rcases eq_or_lt_of_le (abs_nonneg τ) with h0 | hτpos
  · rw [← h0]
    have hnn : 0 ≤ ∫ w in A..B, Real.cos (0 * w) / w :=
      intervalIntegral.integral_nonneg hAB (fun w hw => by simp only [zero_mul, Real.cos_zero]; exact div_nonneg zero_le_one (by linarith [hw.1]))
    linarith
  · -- Change of variables `u = |τ| * w` gives `∫_{|τ|A}^{|τ|B} cos(u) / u du`.
    set t := |τ| with ht_def
    have hchg : ∫ w in A..B, Real.cos (t * w) / w = ∫ u in (t * A)..(t * B), Real.cos u / u := by
      have h := intervalIntegral.integral_comp_mul_left (fun u => Real.cos u / u) hτpos.ne' (a := A) (b := B)
      -- `∫ w in A..B, cos(t*w)/(t*w) = t⁻¹ * ∫ u in (t*A)..(t*B), cos u / u`
      have h2 : ∫ w in A..B, Real.cos (t * w) / w = t * ∫ w in A..B, Real.cos (t * w) / (t * w) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w _ => ?_
        field_simp [hτpos.ne']
      rw [h2, h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hτpos.ne', one_mul]
    rw [hchg]
    have htA_pos : 0 < t * A := mul_pos hτpos hA
    have htAB : t * A ≤ t * B := mul_le_mul_of_nonneg_left hAB hτpos.le
    by_cases hB1 : t * B ≤ 1
    · -- Entire interval in `(0, 1]`, where `cos u ≥ 0` since `1 < π / 2`.
      have hnn : 0 ≤ ∫ u in (t * A)..(t * B), Real.cos u / u := by
        refine intervalIntegral.integral_nonneg htAB fun u hu => ?_
        have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, htA_pos, hu.1], by linarith [Real.two_le_pi, hu.2, hB1]⟩
        exact div_nonneg hcos (by linarith [htA_pos, hu.1])
      linarith
    · push Not at hB1
      by_cases hA1 : 1 ≤ t * A
      · exact integral_cos_div_ge_neg_two_unit hA1 htAB
      · push Not at hA1
        have hcont : ∀ x y : ℝ, 0 < x → x ≤ y → IntervalIntegrable (fun u => Real.cos u / u) volume x y :=
          fun x y hx hxy => (Real.continuous_cos.continuousOn.div continuousOn_id
            (fun u hu => ne_of_gt (by dsimp only [id_eq]; linarith [hu.1]))).intervalIntegrable_of_Icc hxy
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont (t * A) 1 htA_pos hA1.le) (hcont 1 (t * B) zero_lt_one hB1.le)
        have hlow : 0 ≤ ∫ u in (t * A)..1, Real.cos u / u := by
          refine intervalIntegral.integral_nonneg hA1.le fun u hu => ?_
          have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos, htA_pos, hu.1], by linarith [Real.two_le_pi, hu.2]⟩
          exact div_nonneg hcos (by linarith [htA_pos, hu.1])
        have hhigh := integral_cos_div_ge_neg_two_unit le_rfl hB1.le
        linarith

/-! ### Section 7: Uniform prime cosine lower bound & Fourier Euler product bound -/

/-- **Uniform Prime Cosine Lower Bound:**
There exists an absolute constant `C > 0` such that for all `2 ≤ q ≤ Z` and all `τ ∈ ℝ`,
`∑_{q < p ≤ Z} cos(τ log p) / p ≥ -C * (1 + log(1 + log(2 + |τ|)))`. -/
theorem prime_cosine_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q Z : ℝ, 2 ≤ q → q ≤ Z → ∀ τ : ℝ,
      -(C * (1 + Real.log (1 + Real.log (2 + |τ|)))) ≤
        ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ) := by
  obtain ⟨c, hc, M, hM, hPNT⟩ := strongPNT_explicit
  obtain ⟨C₂, hC₂, hM2⟩ := mertens_second_interval
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Cutoff `v₀ = exp(C₀ * (log(3 + |τ|))²)` with `C₀ = max 4 (16 / c²)`.
  let C₀ : ℝ := max 4 (16 / c ^ 2)
  have hC₀_ge4 : 4 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₀_c : 4 ≤ c * Real.sqrt C₀ := by
    have h1 : 16 / c ^ 2 ≤ C₀ := le_max_right _ _
    have h2 : 16 ≤ c ^ 2 * C₀ := by
      have := (div_le_iff₀ (pow_pos hc 2)).mp h1; linarith
    have h3 : (4 : ℝ) ^ 2 ≤ (c * Real.sqrt C₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC₀_pos.le]; linarith
    nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg C₀)]
  -- Uniform upper bound on the error integral for all `τ`:
  -- `(3 + |τ|) * (c √(log v₀) + 1) * exp(-c √(log v₀)) ≤ 1 + c √C₀`.
  let C_high : ℝ := 4 + 2 * (M / Real.log 2) +
    M * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) * (2 / c ^ 2) * (1 + c * Real.sqrt C₀)
  let C_low : ℝ := 2 + C₂ + Real.log (C₀ / Real.log 2) + 4
  let C : ℝ := max C_high 0 + max C_low 0 + 10
  refine ⟨C, by positivity, fun q Z hq hqZ τ => ?_⟩
  set t := |τ| with ht_def
  have heven :
      ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ) =
      ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases le_total 0 τ with h | h
    · rw [ht_def, abs_of_nonneg h]
    · rw [ht_def, abs_of_nonpos h, neg_mul, Real.cos_neg]
  rw [heven]
  have ht_nn : 0 ≤ t := abs_nonneg τ
  have h3t : 3 ≤ 3 + t := by linarith
  have hlog3t_ge1 : 1 ≤ Real.log (3 + t) := by
    have h1 : Real.exp 1 ≤ 3 + t := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  let L₀ : ℝ := C₀ * (Real.log (3 + t)) ^ 2
  let v₀ : ℝ := Real.exp L₀
  have hL₀_ge4 : 4 ≤ L₀ := by
    dsimp only [L₀]; nlinarith [pow_le_pow_left₀ zero_le_one hlog3t_ge1 2]
  have hv₀_ge2 : 2 ≤ v₀ := by
    have : 2 ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    exact this.trans (Real.exp_le_exp.mpr hL₀_ge4)
  -- Split `Ioc ⌊q⌋₊ ⌊Z⌋₊` at `v₁ = min Z (max q v₀)`.
  let v₁ : ℝ := min Z (max q v₀)
  have hq_le_v₁ : q ≤ v₁ := le_min hqZ (le_max_left _ _)
  have hv₁_le_Z : v₁ ≤ Z := min_le_left _ _
  have hsplit_sum :
      ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ) =
        (∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc ⌊v₁⌋₊ ⌊Z⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)) := by
    have hdisj : Disjoint ((Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊v₁⌋₊ ⌊Z⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hunion : (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime =
        (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊v₁⌋₊ ⌊Z⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      have h1 : ⌊q⌋₊ ≤ ⌊v₁⌋₊ := Nat.floor_le_floor hq_le_v₁
      have h2 : ⌊v₁⌋₊ ≤ ⌊Z⌋₊ := Nat.floor_le_floor hv₁_le_Z
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hp⟩
        by_cases hle : p ≤ ⌊v₁⌋₊
        · exact Or.inl ⟨⟨hlo, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hhi⟩, hp⟩
      · rintro (⟨⟨hlo, hhi⟩, hp⟩ | ⟨⟨hlo, hhi⟩, hp⟩)
        · exact ⟨⟨hlo, hhi.trans h2⟩, hp⟩
        · exact ⟨⟨h1.trans_lt hlo, hhi⟩, hp⟩
    rw [hunion, Finset.sum_union hdisj]
  -- Bound low part: `|∑_{q < p ≤ v₁} cos(t log p)/p| ≤ C_low * (1 + log(1 + log(2 + t)))`.
  have hlow_bound :
      -(max C_low 0 * (1 + Real.log (1 + Real.log (2 + t)))) ≤
        ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ) := by
    by_cases hqv₀ : v₀ ≤ q
    · have hv₁_eq : v₁ = q := by
        dsimp only [v₁]; rw [max_eq_left hqv₀, min_eq_right hqZ]
      rw [hv₁_eq]
      have hE : (Finset.Ioc ⌊q⌋₊ ⌊q⌋₊).filter Nat.Prime = ∅ := by simp
      rw [hE, Finset.sum_empty]
      have hlog_nn : 0 ≤ Real.log (1 + Real.log (2 + t)) :=
        Real.log_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + t)])
      nlinarith [le_max_right C_low 0]
    · push Not at hqv₀
      have hv₁_le_v₀ : v₁ ≤ v₀ := (min_le_right _ _).trans (max_le hqv₀.le le_rfl)
      have hsub : (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime ⊆ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊v₀⌋₊).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hIoc, hpp⟩
        rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.floor_le_floor hq).trans_lt hlo, hhi.trans (Nat.floor_le_floor hv₁_le_v₀)⟩, hpp⟩
      have habs :
          |∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
            Real.log (L₀ / Real.log 2) + C₂ := by
        calc |∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)|
            ≤ ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime, |Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
              rw [abs_div, abs_of_pos hppos]
              exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hppos.le
          _ ≤ ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊v₀⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ Real.log (Real.log v₀ / Real.log 2) + C₂ := hM2 2 v₀ le_rfl hv₀_ge2
          _ = Real.log (L₀ / Real.log 2) + C₂ := by rw [Real.log_exp]
      -- Bound `log(L₀ / log 2) + C₂ ≤ C_low * (1 + log(1 + log(2 + t)))`.
      have hlog3t_le : Real.log (3 + t) ≤ 2 * (1 + Real.log (2 + t)) := by
        have h1 : 3 + t ≤ 2 * (2 + t) := by linarith
        have h2 := Real.log_le_log (by linarith) h1
        rw [Real.log_mul (by norm_num) (by linarith)] at h2
        have h3 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have h4 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
        linarith
      have hlogL₀ : Real.log (L₀ / Real.log 2) ≤ Real.log (C₀ / Real.log 2) + 2 * Real.log 2 + 2 * Real.log (1 + Real.log (2 + t)) := by
        have h1 : L₀ / Real.log 2 = (C₀ / Real.log 2) * (Real.log (3 + t)) ^ 2 := by dsimp only [L₀]; ring
        rw [h1, Real.log_mul (div_pos hC₀_pos hlog2).ne' (pow_pos (by linarith) 2).ne', Real.log_pow]
        push_cast
        have h2 := Real.log_le_log (by linarith : 0 < Real.log (3 + t)) hlog3t_le
        rw [Real.log_mul (by norm_num) (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + t)])] at h2
        linarith
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlog_nn : 0 ≤ Real.log (1 + Real.log (2 + t)) :=
        Real.log_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + t)])
      have hC_low_ge : Real.log (L₀ / Real.log 2) + C₂ ≤ C_low * (1 + Real.log (1 + Real.log (2 + t))) := by
        have hC_low_nn : 2 ≤ C_low := by
          dsimp only [C_low]
          have h1 : 1 ≤ C₀ / Real.log 2 := (one_le_div hlog2).mpr (by linarith)
          have h2 : 0 ≤ Real.log (C₀ / Real.log 2) := Real.log_nonneg h1
          linarith
        dsimp only [C_low] at hC_low_nn ⊢
        nlinarith [hlogL₀, hlog2_le1, hlog_nn, hC₂]
      have hneg := neg_le_abs (∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊v₁⌋₊).filter Nat.Prime,
        Real.cos (t * Real.log (p : ℝ)) / (p : ℝ))
      have hle_max : C_low * (1 + Real.log (1 + Real.log (2 + t))) ≤
          max C_low 0 * (1 + Real.log (1 + Real.log (2 + t))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      linarith
  -- Bound high part: `∑_{v₁ < p ≤ Z} cos(t log p)/p ≥ -C_high`.
  have hhigh_bound :
      -(max C_high 0) ≤
        ∑ p ∈ (Finset.Ioc ⌊v₁⌋₊ ⌊Z⌋₊).filter Nat.Prime, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ) := by
    by_cases hZ_le : Z ≤ max q v₀
    · have hv₁_eq : v₁ = Z := min_eq_left hZ_le
      rw [hv₁_eq]
      have hE : (Finset.Ioc ⌊Z⌋₊ ⌊Z⌋₊).filter Nat.Prime = ∅ := by simp
      rw [hE, Finset.sum_empty]
      linarith [le_max_right C_high 0]
    · push Not at hZ_le
      have hv₁_eq : v₁ = max q v₀ := min_eq_right hZ_le.le
      have hv₁_ge_v₀ : v₀ ≤ v₁ := by rw [hv₁_eq]; exact le_max_right _ _
      have hv₁_ge2 : 2 ≤ v₁ := hv₀_ge2.trans hv₁_ge_v₀
      have hcomp := abs_sum_prime_sub_vonMangoldt_le (a := v₁) (b := Z) (by linarith) hv₁_le_Z
        (g := fun n => Real.cos (t * Real.log (n : ℝ))) (fun n => Real.abs_cos_le_one _)
      -- Apply `psi_abel_summation_error` to `f(x) = cos(t log x) / (x log x)`.
      let f : ℝ → ℝ := fun x => Real.cos (t * Real.log x) / (x * Real.log x)
      let f' : ℝ → ℝ := fun x =>
        -(t * Real.sin (t * Real.log x) / (x ^ 2 * Real.log x)) -
          Real.cos (t * Real.log x) * (Real.log x + 1) / (x ^ 2 * (Real.log x) ^ 2)
      have hderiv : ∀ x ∈ Set.Icc v₁ Z, HasDerivAt f (f' x) x := by
        intro x hx
        have hxpos : 0 < x := by linarith [hx.1]
        have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
        have hd1 : HasDerivAt (fun x => Real.cos (t * Real.log x))
            (-Real.sin (t * Real.log x) * (t * x⁻¹)) x := by
          have := (Real.hasDerivAt_cos (t * Real.log x)).comp x ((Real.hasDerivAt_log hxpos.ne').const_mul t)
          convert this using 1
          ext y; rfl
        have hd2 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log hxpos.ne')
        have hd := hd1.div hd2 (mul_pos hxpos hlogpos).ne'
        convert hd using 1
        dsimp only [f']
        field_simp [hxpos.ne', hlogpos.ne']
      have hf'cont : ContinuousOn f' (Set.Icc v₁ Z) := by
        have hlogc : ContinuousOn Real.log (Set.Icc v₁ Z) :=
          Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])
        have h1 : ContinuousOn (fun x => t * Real.sin (t * Real.log x) / (x ^ 2 * Real.log x)) (Set.Icc v₁ Z) :=
          (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hlogc))).div
            ((continuousOn_pow 2).mul hlogc) fun x hx =>
              (mul_pos (pow_pos (by linarith [hx.1]) 2) (Real.log_pos (by linarith [hx.1]))).ne'
        have h2 : ContinuousOn (fun x => Real.cos (t * Real.log x) * (Real.log x + 1) / (x ^ 2 * (Real.log x) ^ 2)) (Set.Icc v₁ Z) :=
          ((Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlogc)).mul (hlogc.add continuousOn_const)).div
            ((continuousOn_pow 2).mul (hlogc.pow 2)) fun x hx =>
              (mul_pos (pow_pos (by linarith [hx.1]) 2) (pow_pos (Real.log_pos (by linarith [hx.1])) 2)).ne'
        exact h1.neg.sub h2
      have habel := psi_abel_summation_error (by linarith : 1 ≤ v₁) hv₁_le_Z hderiv hf'cont
      -- Main integral: `∫_{v₁}^Z cos(t log x) / (x log x) dx = ∫_{log v₁}^{log Z} cos(t w) / w dw ≥ -2`.
      have hmain_ge : -2 ≤ ∫ x in v₁..Z, f x := by
        have hchg : ∫ x in v₁..Z, f x = ∫ w in Real.log v₁..Real.log Z, Real.cos (t * w) / w := by
          have hsub := intervalIntegral.integral_comp_mul_deriv'
            (f := Real.exp) (f' := Real.exp) (g := f)
            (a := Real.log v₁) (b := Real.log Z)
            (fun w _ => Real.hasDerivAt_exp w)
            Real.continuous_exp.continuousOn
            (by
              have h1 : Set.image Real.exp (Set.uIcc (Real.log v₁) (Real.log Z)) ⊆ Set.Ioi (1 : ℝ) := by
                rintro _ ⟨w, hw, rfl⟩
                rw [Set.uIcc_of_le (Real.log_le_log (by linarith) hv₁_le_Z)] at hw
                have h2 : Real.log 2 ≤ w := (Real.log_le_log (by norm_num) hv₁_ge2).trans hw.1
                have := Real.exp_le_exp.mpr h2
                rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
                exact Set.mem_Ioi.mpr (by linarith)
              have hcont : ContinuousOn f (Set.Ioi 1) := by
                have hlogc : ContinuousOn Real.log (Set.Ioi 1) :=
                  Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
                exact (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlogc)).div
                  (continuousOn_id.mul hlogc) fun x hx =>
                    (mul_pos (by linarith [Set.mem_Ioi.mp hx]) (Real.log_pos hx)).ne'
              exact hcont.mono h1)
          rw [Real.exp_log (by linarith : 0 < v₁), Real.exp_log (by linarith : 0 < Z)] at hsub
          rw [← hsub]
          refine intervalIntegral.integral_congr fun w _ => ?_
          dsimp only [Function.comp_apply, f]
          have he : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
          rw [Real.log_exp]; field_simp
        rw [hchg]
        exact integral_cos_div_ge_neg_two (Real.log_pos (by linarith))
          (Real.log_le_log (by linarith) hv₁_le_Z) t
      -- Endpoint errors: `|(ψ(x) - x) f(x)| ≤ M / log 2`.
      have herr_end : ∀ x : ℝ, 2 ≤ x → |(Chebyshev.psi x - x) * f x| ≤ M / Real.log 2 := by
        intro x hx2
        have hxpos : 0 < x := by linarith
        have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
        have hlogpos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
        have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
        have hf_le : |f x| ≤ 1 / (x * Real.log x) := by
          dsimp only [f]
          rw [abs_div, abs_of_pos (mul_pos hxpos hlogpos)]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
        rw [abs_mul]
        calc |Chebyshev.psi x - x| * |f x|
            ≤ (M * x * 1) * (1 / (x * Real.log x)) :=
              mul_le_mul ((hPNT x hx2).trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
                hf_le (abs_nonneg _) (by positivity)
          _ = M / Real.log x := by field_simp
          _ ≤ M / Real.log 2 := div_le_div_of_nonneg_left hM.le hlog2 hlogx
      -- Error integral bound: `|f'(x)| ≤ (3 + t) * (1/log 2 + 1/(log 2)²) / x²`,
      -- and `∫_{log v₁}^{log Z} exp(-c √w) dw ≤ (2/c²)(c √L₀ + 1) exp(-c √L₀)`.
      let K_err : ℝ := M * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) * (3 + t)
      have herr_int : |∫ x in v₁..Z, (Chebyshev.psi x - x) * f' x| ≤
          M * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) * (2 / c ^ 2) * (1 + c * Real.sqrt C₀) := by
        have hbound : ∀ x ∈ Set.Icc v₁ Z,
            |(Chebyshev.psi x - x) * f' x| ≤ K_err * Real.exp (-c * Real.sqrt (Real.log x)) / x := by
          intro x hx
          have hx2 : 2 ≤ x := hv₁_ge2.trans hx.1
          have hxpos : 0 < x := by linarith
          have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
          have hlogpos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
          have hf'_le : |f' x| ≤ (3 + t) * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2 := by
            dsimp only [f']
            have h1 : |-(t * Real.sin (t * Real.log x) / (x ^ 2 * Real.log x))| ≤
                t / (x ^ 2 * Real.log 2) := by
              rw [abs_neg, abs_div, abs_mul, abs_of_nonneg ht_nn,
                abs_of_pos (mul_pos (pow_pos hxpos 2) hlogpos)]
              calc t * |Real.sin (t * Real.log x)| / (x ^ 2 * Real.log x)
                  ≤ t * 1 / (x ^ 2 * Real.log x) := by gcongr; exact Real.abs_sin_le_one _
                _ = t / (x ^ 2 * Real.log x) := by ring
                _ ≤ t / (x ^ 2 * Real.log 2) := by gcongr
            have h2 : |Real.cos (t * Real.log x) * (Real.log x + 1) / (x ^ 2 * (Real.log x) ^ 2)| ≤
                (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2 := by
              rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < Real.log x + 1),
                abs_of_pos (mul_pos (pow_pos hxpos 2) (pow_pos hlogpos 2))]
              have hfrac : (Real.log x + 1) / (Real.log x) ^ 2 ≤ 1 / Real.log 2 + 1 / (Real.log 2) ^ 2 := by
                have hsplit : (Real.log x + 1) / (Real.log x) ^ 2 = 1 / Real.log x + 1 / (Real.log x) ^ 2 := by
                  field_simp
                rw [hsplit]
                have ha : 1 / Real.log x ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2 hlogx
                have hb : 1 / (Real.log x) ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
                  one_div_le_one_div_of_le (pow_pos hlog2 2) (pow_le_pow_left₀ hlog2.le hlogx 2)
                linarith
              calc |Real.cos (t * Real.log x)| * (Real.log x + 1) / (x ^ 2 * (Real.log x) ^ 2)
                  ≤ 1 * (Real.log x + 1) / (x ^ 2 * (Real.log x) ^ 2) := by gcongr; exact Real.abs_cos_le_one _
                _ = ((Real.log x + 1) / (Real.log x) ^ 2) / x ^ 2 := by field_simp
                _ ≤ (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2 := by gcongr
            have htri : |-(t * Real.sin (t * Real.log x) / (x ^ 2 * Real.log x)) -
                Real.cos (t * Real.log x) * (Real.log x + 1) / (x ^ 2 * (Real.log x) ^ 2)| ≤
                t / (x ^ 2 * Real.log 2) + (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2 := by
              exact (abs_sub _ _).trans (add_le_add h1 h2)
            refine htri.trans ?_
            have hnn1 : 0 ≤ t / (x ^ 2 * (Real.log 2) ^ 2) := by positivity
            have hnn2 : 0 ≤ 2 * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2 := by positivity
            have heq : (3 + t) * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2 -
                (t / (x ^ 2 * Real.log 2) + (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2) =
                t / (x ^ 2 * (Real.log 2) ^ 2) + 2 * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2 := by
              field_simp; ring
            linarith
          rw [abs_mul]
          calc |Chebyshev.psi x - x| * |f' x|
              ≤ (M * x * Real.exp (-c * Real.sqrt (Real.log x))) *
                  ((3 + t) * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) / x ^ 2) :=
                mul_le_mul (hPNT x hx2) hf'_le (abs_nonneg _) (by positivity)
            _ = K_err * Real.exp (-c * Real.sqrt (Real.log x)) / x := by
                dsimp only [K_err]; field_simp
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := v₁) (b := Z) hv₁_le_Z
          (f := fun x => (Chebyshev.psi x - x) * f' x)
          (g := fun x => K_err * Real.exp (-c * Real.sqrt (Real.log x)) / x)
          (by
            filter_upwards with x hx
            rw [Real.norm_eq_abs]
            exact hbound x ⟨hx.1.le, hx.2⟩)
          (by
            refine ContinuousOn.intervalIntegrable_of_Icc hv₁_le_Z ?_
            exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
                (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])))))).div
              continuousOn_id (fun x hx => ne_of_gt (by linarith [hx.1])))
        rw [Real.norm_eq_abs] at hnorm
        have hchg : ∫ x in v₁..Z, K_err * Real.exp (-c * Real.sqrt (Real.log x)) / x =
            K_err * ∫ w in Real.log v₁..Real.log Z, Real.exp (-c * Real.sqrt w) := by
          have hsub := intervalIntegral.integral_comp_mul_deriv'
            (f := Real.exp) (f' := Real.exp) (g := fun x => K_err * Real.exp (-c * Real.sqrt (Real.log x)) / x)
            (a := Real.log v₁) (b := Real.log Z)
            (fun w _ => Real.hasDerivAt_exp w)
            Real.continuous_exp.continuousOn
            (by
              have h1 : Set.image Real.exp (Set.uIcc (Real.log v₁) (Real.log Z)) ⊆ Set.Ioi (0 : ℝ) := by
                rintro _ ⟨w, _, rfl⟩; exact Real.exp_pos w
              have hcont : ContinuousOn (fun x : ℝ => K_err * Real.exp (-c * Real.sqrt (Real.log x)) / x) (Set.Ioi 0) :=
                (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
                  (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
                    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx))))).div
                  continuousOn_id (fun x hx => ne_of_gt hx)
              exact hcont.mono h1)
          rw [Real.exp_log (by linarith : 0 < v₁), Real.exp_log (by linarith : 0 < Z)] at hsub
          rw [← hsub, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun w _ => ?_
          dsimp only [Function.comp_apply]
          have he : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
          rw [Real.log_exp]; field_simp
        rw [hchg] at hnorm
        have hL₀_le : L₀ ≤ Real.log v₁ := by
          have := Real.log_le_log (Real.exp_pos L₀) hv₁_ge_v₀
          rwa [Real.log_exp] at this
        have hint_le : ∫ w in Real.log v₁..Real.log Z, Real.exp (-c * Real.sqrt w) ≤
            (2 / c ^ 2) * (c * Real.sqrt L₀ + 1) * Real.exp (-c * Real.sqrt L₀) := by
          have hmon : ∫ w in Real.log v₁..Real.log Z, Real.exp (-c * Real.sqrt w) ≤
              ∫ w in L₀..Real.log Z, Real.exp (-c * Real.sqrt w) := by
            have hcont : Continuous (fun w : ℝ => Real.exp (-c * Real.sqrt w)) := by fun_prop
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (μ := volume) (a := L₀) (b := Real.log v₁) (c := Real.log Z)
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
            have hnn : 0 ≤ ∫ w in L₀..Real.log v₁, Real.exp (-c * Real.sqrt w) :=
              intervalIntegral.integral_nonneg hL₀_le (fun _ _ => (Real.exp_pos _).le)
            linarith
          exact hmon.trans (integral_exp_neg_sqrt_le hc (by linarith) (hL₀_le.trans (Real.log_le_log (by linarith) hv₁_le_Z)))
        -- Now `(3 + t) * (c √L₀ + 1) * exp(-c √L₀) ≤ 1 + c √C₀`!
        have hsqrtL₀ : Real.sqrt L₀ = Real.sqrt C₀ * Real.log (3 + t) := by
          dsimp only [L₀]
          rw [Real.sqrt_mul hC₀_pos.le, Real.sqrt_sq (by linarith)]
        have hexp_decay : (3 + t) * (c * Real.sqrt L₀ + 1) * Real.exp (-c * Real.sqrt L₀) ≤ 1 + c * Real.sqrt C₀ := by
          rw [hsqrtL₀]
          have h4log : 4 * Real.log (3 + t) ≤ c * (Real.sqrt C₀ * Real.log (3 + t)) := by
            calc 4 * Real.log (3 + t)
                ≤ (c * Real.sqrt C₀) * Real.log (3 + t) :=
                  mul_le_mul_of_nonneg_right hC₀_c (by linarith [hlog3t_ge1])
              _ = c * (Real.sqrt C₀ * Real.log (3 + t)) := by ring
          have hexp_le : Real.exp (-(c * (Real.sqrt C₀ * Real.log (3 + t)))) ≤ (3 + t)⁻¹ ^ 4 := by
            have h1 : Real.exp (-(c * (Real.sqrt C₀ * Real.log (3 + t)))) ≤ Real.exp (-(4 * Real.log (3 + t))) :=
              Real.exp_le_exp.mpr (by linarith)
            have h2 : Real.exp (-(4 * Real.log (3 + t))) = (3 + t)⁻¹ ^ 4 := by
              rw [show -(4 * Real.log (3 + t)) = ((4 : ℕ) : ℝ) * (-Real.log (3 + t)) by push_cast; ring]
              rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by linarith)]
            exact h1.trans_eq h2
          have hlog_le_self : Real.log (3 + t) ≤ 3 + t :=
            (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have hlin : c * (Real.sqrt C₀ * Real.log (3 + t)) + 1 ≤ (1 + c * Real.sqrt C₀) * (3 + t) := by
            have h1 : c * (Real.sqrt C₀ * Real.log (3 + t)) ≤ (c * Real.sqrt C₀) * (3 + t) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left hlog_le_self (mul_nonneg hc.le (Real.sqrt_nonneg C₀))
            have h2 : (1 : ℝ) ≤ 1 * (3 + t) := by linarith [h3t]
            linarith
          have hinv4 : (3 + t) ^ 2 * ((3 + t)⁻¹ ^ 4) ≤ 1 := by
            have h3pos : (0 : ℝ) < 3 + t := by linarith
            have h1 : (3 + t) ^ 2 * ((3 + t)⁻¹ ^ 4) = 1 / (3 + t) ^ 2 := by field_simp
            rw [h1]
            exact (div_le_one (pow_pos h3pos 2)).mpr (by
              have : (1 : ℝ) ≤ 3 + t := by linarith [h3t]
              exact one_le_pow₀ this)
          calc (3 + t) * (c * (Real.sqrt C₀ * Real.log (3 + t)) + 1) *
                  Real.exp (-c * (Real.sqrt C₀ * Real.log (3 + t)))
              = (3 + t) * (c * (Real.sqrt C₀ * Real.log (3 + t)) + 1) *
                  Real.exp (-(c * (Real.sqrt C₀ * Real.log (3 + t)))) := by ring_nf
            _ ≤ (3 + t) * ((1 + c * Real.sqrt C₀) * (3 + t)) * ((3 + t)⁻¹ ^ 4) := by
                gcongr
            _ = (1 + c * Real.sqrt C₀) * ((3 + t) ^ 2 * ((3 + t)⁻¹ ^ 4)) := by ring
            _ ≤ (1 + c * Real.sqrt C₀) * 1 := by gcongr
            _ = 1 + c * Real.sqrt C₀ := mul_one _
        calc |∫ x in v₁..Z, (Chebyshev.psi x - x) * f' x|
            ≤ K_err * ((2 / c ^ 2) * (c * Real.sqrt L₀ + 1) * Real.exp (-c * Real.sqrt L₀)) :=
              hnorm.trans (mul_le_mul_of_nonneg_left hint_le (by dsimp only [K_err]; positivity))
          _ = M * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) * (2 / c ^ 2) *
                ((3 + t) * (c * Real.sqrt L₀ + 1) * Real.exp (-c * Real.sqrt L₀)) := by
              dsimp only [K_err]; ring
          _ ≤ M * (1 / Real.log 2 + 1 / (Real.log 2) ^ 2) * (2 / c ^ 2) * (1 + c * Real.sqrt C₀) := by
              gcongr
      -- Assemble all pieces of the high part!
      have h1 := (neg_le_abs _).trans hcomp
      have h2 := (neg_le_abs _).trans (herr_end Z (hv₁_ge2.trans hv₁_le_Z))
      have h3 := (le_abs_self _).trans (herr_end v₁ hv₁_ge2)
      have h4 := (le_abs_self _).trans herr_int
      have hC_high_le : C_high ≤ max C_high 0 := le_max_left _ _
      dsimp only [C_high] at hC_high_le
      dsimp only [f] at habel hmain_ge herr_end h2 h3
      linarith
  have hlog_nn : 0 ≤ Real.log (1 + Real.log (2 + t)) :=
    Real.log_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + t)])
  rw [hsplit_sum]
  dsimp only [C]
  nlinarith [hlow_bound, hhigh_bound, le_max_right C_high 0, le_max_right C_low 0]

/-- **Uniform Fourier Euler Product Bound:**
For any fixed `η > 0`, there exist `C₁ > 0` and `C₂ > 0` such that for all `2 ≤ q ≤ Z` and all `τ ∈ ℝ`,
`∏_{q < p ≤ Z} (1 + s(p) ‖1 - p^(i τ)‖² / (η p)) ≤ C₁ * (log Z / log q)^(2 / η) * (1 + log(2 + |τ|))^C₂`. -/
theorem euler_product_fourier_bound {η : ℝ} (hη : 0 < η) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ q Z : ℝ, 2 ≤ q → q ≤ Z → ∀ τ : ℝ,
      ∏ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
        (1 + sWeight p * ‖(1 : ℂ) - ((p : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ^ 2 / (η * (p : ℝ))) ≤
        C₁ * (Real.log Z / Real.log q) ^ (2 / η) * (1 + Real.log (2 + |τ|)) ^ C₂ := by
  obtain ⟨C₂m, hC₂m, hM2⟩ := mertens_second_interval
  obtain ⟨Ccos, hCcos, hCos⟩ := prime_cosine_lower_bound
  let C₁ : ℝ := Real.exp ((2 / η) * (C₂m + Ccos + 24))
  let C₂ : ℝ := (2 / η) * Ccos
  refine ⟨C₁, Real.exp_pos _, C₂, by dsimp only [C₂]; positivity, fun q Z hq hqZ τ => ?_⟩
  have hnorm_sq : ∀ p : ℕ, 1 ≤ p →
      ‖(1 : ℂ) - ((p : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ^ 2 = 2 - 2 * Real.cos (τ * Real.log (p : ℝ)) := by
    intro p hp
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    set θ : ℝ := τ * Real.log (p : ℝ)
    have hcpow : (p : ℂ) ^ (Complex.I * (τ : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hppos.ne')]
      congr 1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hppos.le]
      dsimp only [θ]; push_cast; ring
    rw [hcpow, Complex.exp_mul_I]
    have hre : ((1 : ℂ) - (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).re =
        1 - Real.cos θ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : ((1 : ℂ) - (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).im =
        -Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hterm_le : ∀ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
      sWeight p * ‖(1 : ℂ) - ((p : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ^ 2 / (η * (p : ℝ)) ≤
        (2 / η) * (1 / (p : ℝ) - Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ) + 12 / (p : ℝ) ^ 2) := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    rw [hnorm_sq p hpp.one_le]
    have hs := sWeight_prime_le_one_add hpp
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hnn_cos : 0 ≤ 2 - 2 * Real.cos (τ * Real.log (p : ℝ)) := by linarith [Real.cos_le_one (τ * Real.log (p : ℝ))]
    have hle_cos : 2 - 2 * Real.cos (τ * Real.log (p : ℝ)) ≤ 4 := by linarith [Real.neg_one_le_cos (τ * Real.log (p : ℝ))]
    calc sWeight p * (2 - 2 * Real.cos (τ * Real.log (p : ℝ))) / (η * (p : ℝ))
        ≤ (1 + 6 / (p : ℝ)) * (2 - 2 * Real.cos (τ * Real.log (p : ℝ))) / (η * (p : ℝ)) := by gcongr
      _ = (2 / η) * (1 / (p : ℝ) - Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ)) +
            (6 / (η * (p : ℝ) ^ 2)) * (2 - 2 * Real.cos (τ * Real.log (p : ℝ))) := by field_simp
      _ ≤ (2 / η) * (1 / (p : ℝ) - Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ)) +
            (6 / (η * (p : ℝ) ^ 2)) * 4 := by gcongr
      _ = (2 / η) * (1 / (p : ℝ) - Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ) + 12 / (p : ℝ) ^ 2) := by
          field_simp; ring
  have hsq_le : ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (12 : ℝ) / ((p : ℝ) ^ 2) ≤ 24 := by
    have hsub : (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime ⊆ Finset.Icc 1 ⌊Z⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
    calc ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (12 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (12 : ℝ) / ((n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 12 * ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 12 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two ⌊Z⌋₊) (by norm_num)
      _ = 24 := by norm_num
  have hsum_bound :
      ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
        sWeight p * ‖(1 : ℂ) - ((p : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ^ 2 / (η * (p : ℝ)) ≤
        (2 / η) * (C₂m + Ccos + 24) + (2 / η) * Real.log (Real.log Z / Real.log q) +
          C₂ * Real.log (1 + Real.log (2 + |τ|)) := by
    calc ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
            sWeight p * ‖(1 : ℂ) - ((p : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ^ 2 / (η * (p : ℝ))
        ≤ ∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
            (2 / η) * (1 / (p : ℝ) - Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ) + 12 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_le
      _ = (2 / η) * ((∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
            (∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, Real.cos (τ * Real.log (p : ℝ)) / (p : ℝ)) +
            (∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime, (12 : ℝ) / ((p : ℝ) ^ 2))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ ≤ (2 / η) * ((Real.log (Real.log Z / Real.log q) + C₂m) +
            Ccos * (1 + Real.log (1 + Real.log (2 + |τ|))) + 24) := by
          have h1 := hM2 q Z hq hqZ
          have h2 := hCos q Z hq hqZ τ
          gcongr; linarith
      _ = (2 / η) * (C₂m + Ccos + 24) + (2 / η) * Real.log (Real.log Z / Real.log q) +
            C₂ * Real.log (1 + Real.log (2 + |τ|)) := by dsimp only [C₂]; ring
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hlog2t_pos : 0 < 1 + Real.log (2 + |τ|) := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg τ] : (1 : ℝ) ≤ 2 + |τ|)]
  calc ∏ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
          (1 + sWeight p * ‖(1 : ℂ) - ((p : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ^ 2 / (η * (p : ℝ)))
      ≤ Real.exp (∑ p ∈ (Finset.Ioc ⌊q⌋₊ ⌊Z⌋₊).filter Nat.Prime,
          sWeight p * ‖(1 : ℂ) - ((p : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ^ 2 / (η * (p : ℝ))) :=
        prod_one_add_le_exp_sum _ (fun p _ => div_nonneg (mul_nonneg (sWeight_nonneg p) (sq_nonneg _)) (by positivity))
    _ ≤ Real.exp ((2 / η) * (C₂m + Ccos + 24) + (2 / η) * Real.log (Real.log Z / Real.log q) +
          C₂ * Real.log (1 + Real.log (2 + |τ|))) := Real.exp_le_exp.mpr hsum_bound
    _ = C₁ * Real.exp (Real.log (Real.log Z / Real.log q) * (2 / η)) *
          Real.exp (Real.log (1 + Real.log (2 + |τ|)) * C₂) := by
        dsimp only [C₁]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = C₁ * (Real.log Z / Real.log q) ^ (2 / η) * (1 + Real.log (2 + |τ|)) ^ C₂ := by
        rw [Real.rpow_def_of_pos (div_pos hlogZ_pos hlogq_pos), Real.rpow_def_of_pos hlog2t_pos]

/-! ### Section 8: Inner prime sum & dyadic outer prime summation lemma -/

/-- Inner prime sum with capped log weight:
`∑_{p < q} min(log p, H) / p ≤ C * min(log q, H * (1 + max(log(log q / H), 0)))`. -/
lemma sum_prime_min_log_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∀ H : ℝ, 1 ≤ H →
      ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ) ≤
        C * min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) := by
  obtain ⟨C₁, hC₁, hM1⟩ := mertens_first_upper
  obtain ⟨C₂, hC₂, hM2⟩ := mertens_second_interval
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 2 * (1 + C₁ / Real.log 2 + C₂ + 2)
  refine ⟨C, by positivity, fun q hq H hH => ?_⟩
  have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlog2 hlogq_ge
  -- Bound 1: always `≤ (1 + C₁ / log 2) * log q`.
  have hb1 : ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ) ≤
      (1 + C₁ / Real.log 2) * Real.log (q : ℝ) := by
    have hsub : (Finset.range q).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊(q : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.one_le, by rw [Nat.floor_natCast]; omega⟩, h2⟩
    calc ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range q).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg p)
      _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊(q : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p))
      _ ≤ Real.log (q : ℝ) + C₁ := hM1 (q : ℝ) (by exact_mod_cast hq)
      _ ≤ (1 + C₁ / Real.log 2) * Real.log (q : ℝ) := by
          have : C₁ ≤ (C₁ / Real.log 2) * Real.log (q : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
          linarith
  -- Bound 2: split at `e^H`!
  have hb2 : ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ) ≤
      (1 + C₁ / Real.log 2 + C₂ + 2) * (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) := by
    by_cases hqH : Real.log (q : ℝ) ≤ H
    · have hmax_nn : 0 ≤ max (Real.log (Real.log (q : ℝ) / H)) 0 := le_max_right _ _
      calc ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)
          ≤ (1 + C₁ / Real.log 2) * Real.log (q : ℝ) := hb1
        _ ≤ (1 + C₁ / Real.log 2 + C₂ + 2) * (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) := by
            have h1 : 1 + C₁ / Real.log 2 ≤ 1 + C₁ / Real.log 2 + C₂ + 2 := by linarith
            have h2 : Real.log (q : ℝ) ≤ H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0) := by nlinarith
            exact mul_le_mul h1 h2 hlogq_pos.le (by positivity)
    · push Not at hqH
      let eH : ℝ := Real.exp H
      have heH_ge2 : 2 ≤ eH := by
        have := Real.add_one_le_exp H; linarith
      have heH_lt_q : eH < (q : ℝ) := by
        have := Real.exp_lt_exp.mpr hqH
        rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < q))] at this
      have hsplit : (Finset.range q).filter Nat.Prime ⊆
          (Finset.Icc 1 ⌊eH⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊eH⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_range] at h1
        rw [Finset.mem_union]
        by_cases hle : p ≤ ⌊eH⌋₊
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.one_le, hle⟩, h2⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by rw [Nat.floor_natCast]; omega⟩, h2⟩)
      have hlow : ∑ p ∈ (Finset.Icc 1 ⌊eH⌋₊).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ) ≤
          H + C₁ := by
        calc ∑ p ∈ (Finset.Icc 1 ⌊eH⌋₊).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)
            ≤ ∑ p ∈ (Finset.Icc 1 ⌊eH⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg p)
          _ ≤ Real.log eH + C₁ := hM1 eH heH_ge2
          _ = H + C₁ := by rw [Real.log_exp]
      have hhi : ∑ p ∈ (Finset.Ioc ⌊eH⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ) ≤
          H * (Real.log (Real.log (q : ℝ) / H) + C₂) := by
        calc ∑ p ∈ (Finset.Ioc ⌊eH⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)
            ≤ ∑ p ∈ (Finset.Ioc ⌊eH⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime, H * (1 / (p : ℝ)) :=
              Finset.sum_le_sum fun p _ => by
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg p)
          _ = H * ∑ p ∈ (Finset.Ioc ⌊eH⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ H * (Real.log (Real.log (q : ℝ) / Real.log eH) + C₂) :=
              mul_le_mul_of_nonneg_left (hM2 eH (q : ℝ) heH_ge2 heH_lt_q.le) (by linarith)
          _ = H * (Real.log (Real.log (q : ℝ) / H) + C₂) := by rw [Real.log_exp]
      have htot :
          ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ) ≤
            (H + C₁) + H * (Real.log (Real.log (q : ℝ) / H) + C₂) := by
        calc ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)
            ≤ ∑ p ∈ (Finset.Icc 1 ⌊eH⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊eH⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime,
                min (Real.log (p : ℝ)) H / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun p hp _ => by
                have hpp : p.Prime := by
                  rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2
                exact div_nonneg (le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by linarith))
                  (Nat.cast_nonneg p))
          _ = (∑ p ∈ (Finset.Icc 1 ⌊eH⌋₊).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)) +
              (∑ p ∈ (Finset.Ioc ⌊eH⌋₊ ⌊(q : ℝ)⌋₊).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)) := by
              refine Finset.sum_union ?_
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
              have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
              omega
          _ ≤ (H + C₁) + H * (Real.log (Real.log (q : ℝ) / H) + C₂) := add_le_add hlow hhi
      have hlog_pos : 0 ≤ Real.log (Real.log (q : ℝ) / H) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr hqH.le)
      have hmax_eq : max (Real.log (Real.log (q : ℝ) / H)) 0 = Real.log (Real.log (q : ℝ) / H) :=
        max_eq_left hlog_pos
      rw [hmax_eq]
      have hC₁_le : C₁ ≤ (C₁ / Real.log 2) * H := by
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have : 1 ≤ H / Real.log 2 := (one_le_div hlog2).mpr (by linarith)
        nlinarith [div_mul_eq_mul_div C₁ (Real.log 2) H, mul_div_assoc C₁ H (Real.log 2)]
      have hC₁_div_nn : 0 ≤ C₁ / Real.log 2 := by positivity
      calc ∑ p ∈ (Finset.range q).filter Nat.Prime, min (Real.log (p : ℝ)) H / (p : ℝ)
          ≤ (H + C₁) + H * (Real.log (Real.log (q : ℝ) / H) + C₂) := htot
        _ ≤ (H + (C₁ / Real.log 2) * H) + H * (Real.log (Real.log (q : ℝ) / H) + C₂) := by linarith
        _ = (1 + C₁ / Real.log 2 + C₂) * H + H * Real.log (Real.log (q : ℝ) / H) := by ring
        _ ≤ (1 + C₁ / Real.log 2 + C₂ + 2) * (H * (1 + Real.log (Real.log (q : ℝ) / H))) := by
            nlinarith [mul_nonneg (by linarith : 0 ≤ H) hlog_pos]
  have hC₁_div_nn : 0 ≤ C₁ / Real.log 2 := by positivity
  rw [mul_min_of_nonneg _ _ (by dsimp only [C]; positivity)]
  refine le_min ?_ ?_
  · have : 1 + C₁ / Real.log 2 ≤ C := by dsimp only [C]; linarith
    exact hb1.trans (mul_le_mul_of_nonneg_right this hlogq_pos.le)
  · have : 1 + C₁ / Real.log 2 + C₂ + 2 ≤ C := by dsimp only [C]; linarith
    exact hb2.trans (mul_le_mul_of_nonneg_right this
      (mul_nonneg (by linarith) (by linarith [le_max_right (Real.log (Real.log (q : ℝ) / H)) 0])))

/-- **Dyadic Outer Prime Summation Lemma:**
For any fixed `0 < β < 1`, there exists `C_β > 0` such that for all `Z ≥ 2` and `0 < H ≤ Z`,
`∑_{2 ≤ q ≤ exp Z, q prime} (1 / (q log q)) (log q / Z)^β min(log q, H (1 + max(log(log q / H), 0))) ≤ C_β (H / Z)^β`. -/
theorem dyadic_prime_sum_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z H : ℝ, 2 ≤ Z → 0 < H → H ≤ Z →
      ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime,
        (1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z) ^ β *
          min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) ≤
        C * (H / Z) ^ β := by
  obtain ⟨C₂, hC₂, hM2⟩ := mertens_second_interval
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Geometric series constants: `∑_{m ≥ 0} 2^(-m β) = (1 - 2^(-β))⁻¹` and
  -- `∑_{m ≥ 0} (1 + m log 2) * 2^(-m (1 - β)) < ∞`.
  let r₁ : ℝ := (2 : ℝ) ^ (-β)
  let r₂ : ℝ := (2 : ℝ) ^ (-(1 - β))
  have hr₁_lt : r₁ < 1 := by
    dsimp only [r₁]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr₂_lt : r₂ < 1 := by
    dsimp only [r₂]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos two_pos _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos two_pos _
  have hS1 : Summable (fun m : ℕ => r₁ ^ m) := summable_geometric_of_lt_one hr₁_pos.le hr₁_lt
  have hS2 : Summable (fun m : ℕ => (1 + (m : ℝ) * Real.log 2) * r₂ ^ m) := by
    have ha := summable_geometric_of_lt_one hr₂_pos.le hr₂_lt
    have hb := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg hr₂_pos.le]; exact hr₂_lt)).summable.mul_left (Real.log 2)
    have hab := ha.add hb
    refine hab.congr fun m => by ring
  let M_band : ℝ := Real.log 2 + C₂ + 2
  let S_tot : ℝ := (∑' m : ℕ, r₁ ^ m) + (∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m)
  let C : ℝ := 8 * M_band * (S_tot + 1)
  have hS_nn : 0 ≤ S_tot := add_nonneg (tsum_nonneg fun _ => pow_nonneg hr₁_pos.le _)
    (tsum_nonneg fun _ => mul_nonneg (by positivity) (pow_nonneg hr₂_pos.le _))
  refine ⟨C, by dsimp only [C, M_band]; positivity, fun Z H hZ hH hHZ => ?_⟩
  -- Number of dyadic bands needed to cover `[log 2, Z]`: `K = ⌈log(Z / log 2) / log 2⌉₊ + 2`.
  let K : ℕ := Nat.ceil (Real.log (Z / Real.log 2) / Real.log 2) + 2
  let band (i : ℕ) : Finset ℕ :=
    ((Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime).filter
      (fun q => Z * (2 : ℝ) ^ (-(i + 1 : ℤ)) < Real.log (q : ℝ) ∧
                Real.log (q : ℝ) ≤ Z * (2 : ℝ) ^ (-(i : ℤ)))
  -- Every prime `q ∈ Icc 2 ⌊exp Z⌋₊` lies in some `band i` with `i < K`.
  have hcover : (Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime ⊆ (Finset.range K).biUnion band := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqp⟩
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hqIcc).1
    have hqZ : (q : ℝ) ≤ Real.exp Z :=
      ((by exact_mod_cast (Finset.mem_Icc.mp hqIcc).2 : (q : ℝ) ≤ (⌊Real.exp Z⌋₊ : ℝ))).trans
        (Nat.floor_le (Real.exp_pos Z).le)
    have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hq2)
    have hlogq_le : Real.log (q : ℝ) ≤ Z := by
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) hqZ
      rwa [Real.log_exp] at this
    have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlog2 hlogq_ge
    let i : ℕ := ⌊Real.log (Z / Real.log (q : ℝ)) / Real.log 2⌋₊
    have hrat_ge1 : 1 ≤ Z / Real.log (q : ℝ) := (one_le_div hlogq_pos).mpr hlogq_le
    have hdiv_nn : 0 ≤ Real.log (Z / Real.log (q : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hrat_ge1) hlog2.le
    have hi_le : (i : ℝ) ≤ Real.log (Z / Real.log (q : ℝ)) / Real.log 2 := Nat.floor_le hdiv_nn
    have hi_gt : Real.log (Z / Real.log (q : ℝ)) / Real.log 2 < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hi_lt_K : i < K := by
      have h1 : Real.log (Z / Real.log (q : ℝ)) / Real.log 2 ≤ Real.log (Z / Real.log 2) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hlogq_pos)
          (div_le_div_of_nonneg_left (by linarith) hlog2 hlogq_ge)) hlog2.le
      have h2 : (i : ℝ) ≤ (Nat.ceil (Real.log (Z / Real.log 2) / Real.log 2) : ℝ) :=
        (hi_le.trans h1).trans (Nat.le_ceil _)
      have h3 : i ≤ Nat.ceil (Real.log (Z / Real.log 2) / Real.log 2) := by exact_mod_cast h2
      dsimp only [K]; omega
    have hupper : Real.log (q : ℝ) ≤ Z * (2 : ℝ) ^ (-(i : ℤ)) := by
      have h1 : (i : ℝ) * Real.log 2 ≤ Real.log (Z / Real.log (q : ℝ)) := (le_div_iff₀ hlog2).mp hi_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos (by linarith) hlogq_pos), Real.exp_nat_mul, Real.exp_log two_pos] at h2
      rw [zpow_neg, zpow_natCast]
      have h3 := (le_div_iff₀ hlogq_pos).mp h2
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos two_pos i)]
      linarith
    have hlower : Z * (2 : ℝ) ^ (-(i + 1 : ℤ)) < Real.log (q : ℝ) := by
      have h1 : Real.log (Z / Real.log (q : ℝ)) < ((i + 1 : ℕ) : ℝ) * Real.log 2 := by
        have := (div_lt_iff₀ hlog2).mp hi_gt; push_cast; linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (div_pos (by linarith) hlogq_pos), Real.exp_nat_mul, Real.exp_log two_pos] at h2
      rw [show -(i + 1 : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos two_pos (i + 1))]
      have h3 := (div_lt_iff₀ hlogq_pos).mp h2
      linarith
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt_K,
      Finset.mem_filter.mpr ⟨hq, hlower, hupper⟩⟩
  -- Harmonic mass of each band `band i` is `≤ M_band = log 2 + C₂ + 2`.
  have hband_mass : ∀ i : ℕ, ∑ q ∈ band i, (1 : ℝ) / (q : ℝ) ≤ M_band := by
    intro i
    let hi_w : ℝ := Z * (2 : ℝ) ^ (-(i : ℤ))
    let lo_w : ℝ := Z * (2 : ℝ) ^ (-(i + 1 : ℤ))
    have hlo_eq : hi_w = 2 * lo_w := by
      dsimp only [hi_w, lo_w]
      rw [show -(i + 1 : ℤ) = -(i : ℤ) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
      ring
    by_cases hlo_ge : Real.log 2 ≤ lo_w
    · have hexp_lo : 2 ≤ Real.exp lo_w := by
        have := Real.exp_le_exp.mpr hlo_ge
        rwa [Real.exp_log two_pos] at this
      have hexp_le : Real.exp lo_w ≤ Real.exp hi_w := Real.exp_le_exp.mpr (by linarith [hlo_ge])
      have hsub : band i ⊆ (Finset.Ioc ⌊Real.exp lo_w⌋₊ ⌊Real.exp hi_w⌋₊).filter Nat.Prime := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq1, hlo_q, hhi_q⟩
        have hqp := (Finset.mem_filter.mp hq1).2
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have h1 : Real.exp lo_w < (q : ℝ) := by
          have := Real.exp_lt_exp.mpr hlo_q; rwa [Real.exp_log hqpos] at this
        have h2 : (q : ℝ) ≤ Real.exp hi_w := by
          have := Real.exp_le_exp.mpr hhi_q; rwa [Real.exp_log hqpos] at this
        have hfl1 : ⌊Real.exp lo_w⌋₊ < q := by
          have := (Nat.floor_le (Real.exp_pos _).le).trans_lt h1
          exact_mod_cast this
        have hfl2 : q ≤ ⌊Real.exp hi_w⌋₊ := Nat.le_floor h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hfl1, hfl2⟩, hqp⟩
      calc ∑ q ∈ band i, (1 : ℝ) / (q : ℝ)
          ≤ ∑ q ∈ (Finset.Ioc ⌊Real.exp lo_w⌋₊ ⌊Real.exp hi_w⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ Real.log (Real.log (Real.exp hi_w) / Real.log (Real.exp lo_w)) + C₂ :=
            hM2 (Real.exp lo_w) (Real.exp hi_w) hexp_lo hexp_le
        _ = Real.log 2 + C₂ := by
            rw [Real.log_exp, Real.log_exp, hlo_eq, mul_div_cancel_right₀ 2 (by linarith)]
        _ ≤ M_band := by dsimp only [M_band]; linarith
    · push Not at hlo_ge
      -- `lo_w < log 2`, so `hi_w = 2 lo_w < 2 log 2 = log 4`, hence `q ≤ 4` (`q ∈ {2, 3}`)!
      have hsub : band i ⊆ {2, 3} := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq1, _, hhi_q⟩
        have hqp := (Finset.mem_filter.mp hq1).2
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have hlt4 : (q : ℝ) < 4 := by
          have h1 : Real.log (q : ℝ) < Real.log 4 := by
            have : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
            linarith
          have := Real.exp_lt_exp.mpr h1
          rwa [Real.exp_log hqpos, Real.exp_log (by norm_num)] at this
        have hq4 : q < 4 := by exact_mod_cast hlt4
        have hq2 := hqp.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc ∑ q ∈ band i, (1 : ℝ) / (q : ℝ)
          ≤ ∑ q ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 2 := by norm_num
        _ ≤ M_band := by dsimp only [M_band]; linarith
  -- Index `i₀ = ⌊log(Z / H) / log 2⌋₊` separates bands with `hi_w > H` (`i ≤ i₀`) from `hi_w ≤ H` (`i > i₀`).
  let i₀ : ℕ := ⌊Real.log (Z / H) / Real.log 2⌋₊
  have hZH_ge1 : 1 ≤ Z / H := (one_le_div hH).mpr hHZ
  have hi₀_le : (i₀ : ℝ) ≤ Real.log (Z / H) / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hZH_ge1) hlog2.le)
  have hi₀_gt : Real.log (Z / H) / Real.log 2 < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2i₀_le : (2 : ℝ) ^ i₀ ≤ Z / H := by
    have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hi₀_le)
    rwa [Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (div_pos (by linarith) hH)] at h1
  have hZH_lt_2i₀ : Z / H < (2 : ℝ) ^ (i₀ + 1) := by
    have h1 : Real.log (Z / H) < ((i₀ + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := (div_lt_iff₀ hlog2).mp hi₀_gt; push_cast; linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (div_pos (by linarith) hH)] at h2
  -- Bound the contribution of each band `i`.
  let term (q : ℕ) : ℝ :=
    (1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z) ^ β *
      min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0))
  have hterm_nn : ∀ q ∈ (Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime, 0 ≤ term q := by
    intro q hq
    have hqp := (Finset.mem_filter.mp hq).2
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
    dsimp only [term]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      (le_min hlogq.le (mul_nonneg hH.le (by linarith [le_max_right (Real.log (Real.log (q : ℝ) / H)) 0])))
  -- Band bound for `i > i₀` (so `w_i = Z * 2^(-i) < H`, hence `min ≤ log q`).
  have hband_small : ∀ i : ℕ, i₀ < i →
      ∑ q ∈ band i, term q ≤ 2 * M_band * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) := by
    intro i hi
    have hpt : ∀ q ∈ band i, term q ≤ 2 * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) * (1 / (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq1, hlo_q, hhi_q⟩
      have hqp := (Finset.mem_filter.mp hq1).2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
      have hrat_le : Real.log (q : ℝ) / Z ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hrpow_le : (Real.log (q : ℝ) / Z) ^ β ≤ (2 : ℝ) ^ (-(i : ℝ) * β) := by
        have h1 : (Real.log (q : ℝ) / Z) ^ β ≤ ((2 : ℝ) ^ (-(i : ℤ))) ^ β :=
          Real.rpow_le_rpow (by positivity) hrat_le hβ0.le
        have h2 : ((2 : ℝ) ^ (-(i : ℤ))) ^ β = (2 : ℝ) ^ (-(i : ℝ) * β) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]; push_cast; rfl
        rwa [h2] at h1
      have h2_bound : (2 : ℝ) ^ (-(i : ℝ) * β) ≤ 2 * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) := by
        have hpow_HZ : (2 : ℝ) ^ (-((i₀ + 1 : ℕ) : ℝ) * β) ≤ (H / Z) ^ β := by
          have hinv : ((2 : ℝ) ^ (i₀ + 1))⁻¹ ≤ H / Z := by
            rw [inv_le_comm₀ (pow_pos two_pos _) (div_pos hH (by linarith)), inv_div]
            exact hZH_lt_2i₀.le
          have h1 := Real.rpow_le_rpow (by positivity) hinv hβ0.le
          have h2 : (((2 : ℝ) ^ (i₀ + 1))⁻¹) ^ β = (2 : ℝ) ^ (-((i₀ + 1 : ℕ) : ℝ) * β) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le]
          rwa [h2] at h1
        have hsplit : (2 : ℝ) ^ (-(i : ℝ) * β) = (2 : ℝ) ^ (-((i₀ + 1 : ℕ) : ℝ) * β) * r₁ ^ (i - (i₀ + 1)) := by
          dsimp only [r₁]
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
          congr 1
          have hsub : ((i - (i₀ + 1) : ℕ) : ℝ) = (i : ℝ) - ((i₀ + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hsub]; ring
        rw [hsplit]
        have hnn : 0 ≤ (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) := by positivity
        calc (2 : ℝ) ^ (-((i₀ + 1 : ℕ) : ℝ) * β) * r₁ ^ (i - (i₀ + 1))
            ≤ (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) := by gcongr
          _ ≤ 2 * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) := by linarith
      dsimp only [term]
      calc (1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z) ^ β *
              min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0))
          ≤ (1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z) ^ β * Real.log (q : ℝ) := by
            gcongr; exact min_le_left _ _
        _ = (Real.log (q : ℝ) / Z) ^ β * (1 / (q : ℝ)) := by field_simp
        _ ≤ (2 * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1))) * (1 / (q : ℝ)) := by
            gcongr; exact hrpow_le.trans h2_bound
    calc ∑ q ∈ band i, term q
        ≤ ∑ q ∈ band i, 2 * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) * (1 / (q : ℝ)) := Finset.sum_le_sum hpt
      _ = 2 * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) * ∑ q ∈ band i, (1 : ℝ) / (q : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) * M_band := by gcongr; exact hband_mass i
      _ = 2 * M_band * (H / Z) ^ β * r₁ ^ (i - (i₀ + 1)) := by ring
  -- Band bound for `i ≤ i₀` (`m = i₀ - i ≥ 0`, so `w_i = Z * 2^(-i) ≥ H`).
  have hband_large : ∀ i : ℕ, i ≤ i₀ →
      ∑ q ∈ band i, term q ≤
        4 * M_band * (H / Z) ^ β * ((1 + ((i₀ - i + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ (i₀ - i)) := by
    intro i hi
    set m := i₀ - i with hm_def
    have hpt : ∀ q ∈ band i,
        term q ≤ 4 * (H / Z) ^ β * ((1 + ((m + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ m) * (1 / (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq1, hlo_q, hhi_q⟩
      have hqp := (Finset.mem_filter.mp hq1).2
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
      -- `log q / H ≤ (Z * 2^(-i)) / H = (Z / H) * 2^(-i) < 2^(i₀ + 1 - i) = 2^(m + 1)`.
      have hlog_rat : max (Real.log (Real.log (q : ℝ) / H)) 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        refine max_le ?_ (by positivity)
        have h1 : Real.log (q : ℝ) / H ≤ (2 : ℝ) ^ (m + 1) := by
          have hi_eq : (i₀ + 1 : ℕ) = i + (m + 1) := by omega
          have h2 : Z * (2 : ℝ) ^ (-(i : ℤ)) / H = (Z / H) * ((2 : ℝ) ^ i)⁻¹ := by
            rw [zpow_neg, zpow_natCast]; ring
          calc Real.log (q : ℝ) / H
              ≤ Z * (2 : ℝ) ^ (-(i : ℤ)) / H := div_le_div_of_nonneg_right hhi_q hH.le
            _ = (Z / H) * ((2 : ℝ) ^ i)⁻¹ := h2
            _ ≤ (2 : ℝ) ^ (i₀ + 1) * ((2 : ℝ) ^ i)⁻¹ := by gcongr
            _ = (2 : ℝ) ^ (m + 1) := by rw [hi_eq, pow_add]; field_simp
        have h2 := Real.log_le_log (div_pos hlogq_pos hH) h1
        rwa [Real.log_pow] at h2
      -- `(log q / Z)^β * (H / log q) = (H / Z)^β * (H / log q)^(1 - β)`.
      -- And `H / log q < H / (Z * 2^(-(i+1))) = (H / Z) * 2^(i+1) ≤ 2^(-i₀) * 2^(i+1) = 2 * 2^(-m)`.
      have hH_div_log : H / Real.log (q : ℝ) ≤ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
        have hHZ_le : H / Z ≤ ((2 : ℝ) ^ i₀)⁻¹ := by
          rw [le_inv_comm₀ (div_pos hH (by linarith)) (pow_pos two_pos _), inv_div]
          exact h2i₀_le
        have hlo_pos : 0 < Z * (2 : ℝ) ^ (-(i + 1 : ℤ)) := by positivity
        have hi0_eq : i₀ = i + m := by omega
        calc H / Real.log (q : ℝ)
            ≤ H / (Z * (2 : ℝ) ^ (-(i + 1 : ℤ))) := div_le_div_of_nonneg_left hH.le hlo_pos hlo_q.le
          _ = (H / Z) * (2 : ℝ) ^ (i + 1) := by
              rw [show -(i + 1 : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
              field_simp
          _ ≤ ((2 : ℝ) ^ i₀)⁻¹ * (2 : ℝ) ^ (i + 1) := by gcongr
          _ = 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
              rw [hi0_eq, pow_add, pow_succ, Real.rpow_neg two_pos.le, Real.rpow_natCast]
              field_simp
      have hmain_fac : (Real.log (q : ℝ) / Z) ^ β * (H / Real.log (q : ℝ)) ≤ 4 * (H / Z) ^ β * r₂ ^ m := by
        have hrew : (Real.log (q : ℝ) / Z) ^ β * (H / Real.log (q : ℝ)) =
            (H / Z) ^ β * (H / Real.log (q : ℝ)) ^ (1 - β) := by
          have h1 : (Real.log (q : ℝ) / Z) ^ β = (Real.log (q : ℝ)) ^ β / Z ^ β :=
            Real.div_rpow hlogq_pos.le (by linarith) β
          have h2 : (H / Z) ^ β = H ^ β / Z ^ β := Real.div_rpow hH.le (by linarith) β
          have h3 : (H / Real.log (q : ℝ)) ^ (1 - β) = H ^ (1 - β) / (Real.log (q : ℝ)) ^ (1 - β) :=
            Real.div_rpow hH.le hlogq_pos.le (1 - β)
          rw [h1, h2, h3]
          have hH1 : H ^ β * H ^ (1 - β) = H := by
            rw [← Real.rpow_add hH]; norm_num
          have hL1 : (Real.log (q : ℝ)) ^ β * (Real.log (q : ℝ)) ^ (1 - β) = Real.log (q : ℝ) := by
            rw [← Real.rpow_add hlogq_pos]; norm_num
          have hLpos1 : (Real.log (q : ℝ)) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hlogq_pos _).ne'
          have hZpos1 : Z ^ β ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
          field_simp
          calc (Real.log (q : ℝ)) ^ β * H * (Real.log (q : ℝ)) ^ (1 - β)
              = ((Real.log (q : ℝ)) ^ β * (Real.log (q : ℝ)) ^ (1 - β)) * H := by ring
            _ = Real.log (q : ℝ) * H := by rw [hL1]
            _ = H * Real.log (q : ℝ) := by ring
            _ = (H ^ β * H ^ (1 - β)) * Real.log (q : ℝ) := by rw [hH1]
            _ = Real.log (q : ℝ) * H ^ β * H ^ (1 - β) := by ring
        rw [hrew]
        have hrpow2 : (H / Real.log (q : ℝ)) ^ (1 - β) ≤ 2 * r₂ ^ m := by
          have h1 := Real.rpow_le_rpow (by positivity) hH_div_log (by linarith : 0 ≤ 1 - β)
          rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg two_pos.le _)] at h1
          have h2le : (2 : ℝ) ^ (1 - β) ≤ 2 := by
            have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - β ≤ 1)
            simpa using this
          have hr2m : ((2 : ℝ) ^ (-(m : ℝ))) ^ (1 - β) = r₂ ^ m := by
            dsimp only [r₂]
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
            congr 1; ring
          rw [hr2m] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h2le (pow_nonneg hr₂_pos.le m))
        calc (H / Z) ^ β * (H / Real.log (q : ℝ)) ^ (1 - β)
            ≤ (H / Z) ^ β * (2 * r₂ ^ m) := by gcongr
          _ ≤ 4 * (H / Z) ^ β * r₂ ^ m := by
              have : 0 ≤ (H / Z) ^ β * r₂ ^ m := by positivity
              linarith
      dsimp only [term]
      calc (1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z) ^ β *
              min (Real.log (q : ℝ)) (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0))
          ≤ (1 / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z) ^ β *
              (H * (1 + max (Real.log (Real.log (q : ℝ) / H)) 0)) := by
            gcongr; exact min_le_right _ _
        _ = ((Real.log (q : ℝ) / Z) ^ β * (H / Real.log (q : ℝ))) *
              (1 + max (Real.log (Real.log (q : ℝ) / H)) 0) * (1 / (q : ℝ)) := by field_simp
        _ ≤ (4 * (H / Z) ^ β * r₂ ^ m) * (1 + ((m + 1 : ℕ) : ℝ) * Real.log 2) * (1 / (q : ℝ)) := by
            gcongr
        _ = 4 * (H / Z) ^ β * ((1 + ((m + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ m) * (1 / (q : ℝ)) := by ring
    calc ∑ q ∈ band i, term q
        ≤ ∑ q ∈ band i, 4 * (H / Z) ^ β * ((1 + ((m + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ m) * (1 / (q : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = 4 * (H / Z) ^ β * ((1 + ((m + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ m) * ∑ q ∈ band i, (1 : ℝ) / (q : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (H / Z) ^ β * ((1 + ((m + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ m) * M_band := by
          gcongr; exact hband_mass i
      _ = 4 * M_band * (H / Z) ^ β * ((1 + ((m + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ m) := by ring
  -- Sum over all bands `i ∈ range K`, splitting at `i ≤ i₀` and `i > i₀`!
  have hsum_all :
      ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime, term q ≤
        ∑ i ∈ Finset.range K, ∑ q ∈ band i, term q := by
    calc ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime, term q
        ≤ ∑ q ∈ (Finset.range K).biUnion band, term q :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun q hq _ => by
            rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqb⟩
            exact hterm_nn q (Finset.mem_filter.mp hqb).1)
      _ ≤ ∑ i ∈ Finset.range K, ∑ q ∈ band i, term q := by
          have haux : ∀ s : Finset ℕ, (∀ i ∈ s, ∀ q ∈ band i, 0 ≤ term q) →
              ∑ q ∈ s.biUnion band, term q ≤ ∑ i ∈ s, ∑ q ∈ band i, term q := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
              intro hnn
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have h1 : ∑ q ∈ band a ∪ s.biUnion band, term q ≤
                  (∑ q ∈ band a, term q) + ∑ q ∈ s.biUnion band, term q := by
                have hu := Finset.sum_union_inter (s₁ := band a) (s₂ := s.biUnion band) (f := term)
                have hinter : 0 ≤ ∑ q ∈ band a ∩ s.biUnion band, term q :=
                  Finset.sum_nonneg fun q hq => hnn a (Finset.mem_insert_self a s) q (Finset.mem_inter.mp hq).1
                linarith
              have h2 := ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
              linarith
          exact haux (Finset.range K) (fun i _ q hqb => hterm_nn q (Finset.mem_filter.mp hqb).1)
  have hsplit_K := (Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun i => i ≤ i₀)
    (fun i => ∑ q ∈ band i, term q)).symm
  have hsum_large :
      ∑ i ∈ (Finset.range K).filter (fun i => i ≤ i₀), ∑ q ∈ band i, term q ≤
        4 * M_band * (H / Z) ^ β * ((∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m) +
          Real.log 2 * (∑' m : ℕ, r₂ ^ m)) := by
    have h1 : ∑ i ∈ (Finset.range K).filter (fun i => i ≤ i₀), ∑ q ∈ band i, term q ≤
        4 * M_band * (H / Z) ^ β *
          ∑ i ∈ (Finset.range K).filter (fun i => i ≤ i₀),
            (1 + ((i₀ - i + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ (i₀ - i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hband_large i (Finset.mem_filter.mp hi).2
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp only [M_band]; positivity))
    -- Reindex `m = i₀ - i` (injective on `{i ≤ i₀}`)
    have hinj : Set.InjOn (fun i : ℕ => i₀ - i) (((Finset.range K).filter (fun i => i ≤ i₀)) : Set ℕ) := by
      intro a ha b hb hab
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      omega
    let img := ((Finset.range K).filter (fun i => i ≤ i₀)).image (fun i => i₀ - i)
    have hrew : ∑ i ∈ (Finset.range K).filter (fun i => i ≤ i₀),
          (1 + ((i₀ - i + 1 : ℕ) : ℝ) * Real.log 2) * r₂ ^ (i₀ - i) =
        ∑ m ∈ img, ((1 + (m : ℝ) * Real.log 2) * r₂ ^ m + Real.log 2 * r₂ ^ m) := by
      dsimp only [img]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hS2_base : Summable (fun m : ℕ => r₂ ^ m) := summable_geometric_of_lt_one hr₂_pos.le hr₂_lt
    exact add_le_add
      (hS2.sum_le_tsum img (fun m _ => mul_nonneg (by positivity) (pow_nonneg hr₂_pos.le m)))
      (mul_le_mul_of_nonneg_left (hS2_base.sum_le_tsum img (fun m _ => pow_nonneg hr₂_pos.le m)) hlog2.le)
  have hsum_small :
      ∑ i ∈ (Finset.range K).filter (fun i => ¬ i ≤ i₀), ∑ q ∈ band i, term q ≤
        2 * M_band * (H / Z) ^ β * (∑' m : ℕ, r₁ ^ m) := by
    have h1 : ∑ i ∈ (Finset.range K).filter (fun i => ¬ i ≤ i₀), ∑ q ∈ band i, term q ≤
        2 * M_band * (H / Z) ^ β *
          ∑ i ∈ (Finset.range K).filter (fun i => ¬ i ≤ i₀), r₁ ^ (i - (i₀ + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hband_small i (by have := (Finset.mem_filter.mp hi).2; omega)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp only [M_band]; positivity))
    have hinj : Set.InjOn (fun i : ℕ => i - (i₀ + 1)) (((Finset.range K).filter (fun i => ¬ i ≤ i₀)) : Set ℕ) := by
      intro a ha b hb hab
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      omega
    let img := ((Finset.range K).filter (fun i => ¬ i ≤ i₀)).image (fun i => i - (i₀ + 1))
    rw [← Finset.sum_image hinj]
    exact hS1.sum_le_tsum img (fun m _ => pow_nonneg hr₁_pos.le m)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hS2_le : ∑' m : ℕ, r₂ ^ m ≤ ∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m := by
    have hS2_base : Summable (fun m : ℕ => r₂ ^ m) := summable_geometric_of_lt_one hr₂_pos.le hr₂_lt
    refine hS2_base.tsum_le_tsum (fun m => ?_) hS2
    have h1 : 1 ≤ 1 + (m : ℝ) * Real.log 2 := by linarith [mul_nonneg (Nat.cast_nonneg m) hlog2.le]
    nlinarith [pow_nonneg hr₂_pos.le m]
  have hS1_nn : 0 ≤ ∑' m : ℕ, r₁ ^ m := tsum_nonneg fun _ => pow_nonneg hr₁_pos.le _
  have hS2_nn : 0 ≤ ∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m :=
    tsum_nonneg fun _ => mul_nonneg (by positivity) (pow_nonneg hr₂_pos.le _)
  have hcomb :
      ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime, term q ≤
        4 * M_band * (H / Z) ^ β * (S_tot + (∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m)) := by
    have h := hsum_all.trans_eq hsplit_K
    have hMpos : 0 < M_band * (H / Z) ^ β := by dsimp only [M_band]; positivity
    have hr2_bound : Real.log 2 * (∑' m : ℕ, r₂ ^ m) ≤ ∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m := by
      calc Real.log 2 * (∑' m : ℕ, r₂ ^ m)
          ≤ 1 * (∑' m : ℕ, r₂ ^ m) := mul_le_mul_of_nonneg_right hlog2_le1 (tsum_nonneg fun _ => pow_nonneg hr₂_pos.le _)
        _ = ∑' m : ℕ, r₂ ^ m := one_mul _
        _ ≤ ∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m := hS2_le
    dsimp only [S_tot]
    nlinarith [h, hsum_large, hsum_small, hr2_bound, hMpos, hS1_nn, hS2_nn]
  have hMpos : 0 < M_band * (H / Z) ^ β := by dsimp only [M_band]; positivity
  have hS2_le_tot : ∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m ≤ S_tot := by
    dsimp only [S_tot]; linarith
  calc ∑ q ∈ (Finset.Icc 2 ⌊Real.exp Z⌋₊).filter Nat.Prime, term q
      ≤ 4 * M_band * (H / Z) ^ β * (S_tot + (∑' m : ℕ, (1 + (m : ℝ) * Real.log 2) * r₂ ^ m)) := hcomb
    _ ≤ 4 * M_band * (H / Z) ^ β * (2 * S_tot) := by nlinarith
    _ = 8 * M_band * S_tot * (H / Z) ^ β := by ring
    _ ≤ C * (H / Z) ^ β := by
        dsimp only [C]
        nlinarith [hMpos, hS_nn]

end TruncatedMangoldtHolder
