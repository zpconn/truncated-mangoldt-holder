import Mathlib
import TruncatedMangoldtHolder.Defs
import TruncatedMangoldtHolder.ArithTools
import TruncatedMangoldtHolder.PrimeCosineBound
import TruncatedMangoldtHolder.HingeKernel
import TruncatedMangoldtHolder.WeightedPlancherel
import TruncatedMangoldtHolder.SelbergSieve
import TruncatedMangoldtHolder.EndpointHelpers

/-!
# Five One-Endpoint Sieve Majorants and Bilinear Dyadic Correlation Bound

This file constructs the `SieveLabel` majorants on dyadic bulk intervals `[a, b]` and
combines them with `bilinear_label_bound` (`SelbergSieve.lean`) and
`tail_prefix_and_powerful_bound` (`EndpointHelpers.lean`):

* `exists_fixed_endpoint_majorant` — unified fixed-cutoff majorant parameterized by a set
  `P_set` of powerful parts, a small-prime cutoff `Y ≤ X^δ`, and a boolean `reqSmall`:
  - `reqSmall = false`, all `P ≤ L^100` gives the **O(1) Full-Hinge Majorant**;
  - `reqSmall = true`, `Y = X^ε` gives the **`(ε / δ)^κ₀` Small-Prime Majorant**;
  - `reqSmall = false`, `M < P ≤ L^100` gives the **Large-Powerful Tail Majorant**.
* `exists_diff_endpoint_majorant` — the **Cutoff-Difference Hölder Majorant** with mass
  `≤ C_ρ * (L⁻¹ + |t - s|)^ρ` for every `0 < ρ < γ₀ = 3/2 - √2`.
* `exists_small_powerful_rough_majorant` — the **Small Nontrivial Powerful + Rough Majorant**
  with mass `≤ C_{M, ε} / L`.
* `bilinear_endpoint_correlation` — dyadic partition + two-form bilinear sieve + tail bound.
-/

open scoped BigOperators
open Classical MeasureTheory

namespace TruncatedMangoldtHolder

/-! ### Section 1: `Finset`-to-`List SieveLabel` builders -/

/-- Evaluation of a label list `L` at `n`: `∑_{ℓ ∈ L} w_ℓ * 1_{k_ℓ ∣ n ∧ IsRough u_ℓ (n / k_ℓ)}`. -/
noncomputable def evalLabels (L : List SieveLabel) (n : ℕ) : ℝ :=
  (L.map fun ℓ => if ℓ.k ∣ n ∧ IsRough ℓ.u (n / ℓ.k) then ℓ.w else 0).sum

lemma evalLabels_nonneg (L : List SieveLabel) (n : ℕ) : 0 ≤ evalLabels L n := by
  unfold evalLabels
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨ℓ, _, rfl⟩
  split_ifs
  · exact ℓ.hw
  · exact le_rfl

lemma evalLabels_append (L₁ L₂ : List SieveLabel) (n : ℕ) :
    evalLabels (L₁ ++ L₂) n = evalLabels L₁ n + evalLabels L₂ n := by
  simp [evalLabels, List.map_append, List.sum_append]

lemma majorizesOn_iff_evalLabels (L : List SieveLabel) (W : ℕ → ℝ) (S : Finset ℕ) :
    MajorizesOn L W S ↔ ∀ n ∈ S, W n ≤ evalLabels L n := Iff.rfl

/-- Convert a `Finset` into a `List SieveLabel`. -/
noncomputable def labelsOfFinset {α : Type} (S : Finset α) (f : α → SieveLabel) : List SieveLabel :=
  S.toList.map f

lemma mem_labelsOfFinset {α : Type} {S : Finset α} {f : α → SieveLabel} {ℓ : SieveLabel} :
    ℓ ∈ labelsOfFinset S f ↔ ∃ x ∈ S, f x = ℓ := by
  simp [labelsOfFinset]

private lemma list_sum_map_toList {α : Type} (S : Finset α) (g : α → ℝ) :
    (S.toList.map g).sum = ∑ x ∈ S, g x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]

lemma labelMass_labelsOfFinset {α : Type} (S : Finset α) (f : α → SieveLabel) :
    labelMass (labelsOfFinset S f) =
      ∑ x ∈ S, (f x).w * sWeight (f x).k / (((f x).k : ℝ) * Real.log (2 * (f x).u)) := by
  unfold labelMass labelsOfFinset
  rw [List.map_map]
  exact list_sum_map_toList S _

lemma evalLabels_labelsOfFinset {α : Type} (S : Finset α) (f : α → SieveLabel) (n : ℕ) :
    evalLabels (labelsOfFinset S f) n =
      ∑ x ∈ S, if (f x).k ∣ n ∧ IsRough (f x).u (n / (f x).k) then (f x).w else 0 := by
  unfold evalLabels labelsOfFinset
  rw [List.map_map]
  exact list_sum_map_toList S _

/-- Concatenate label lists indexed by a `Finset`. -/
noncomputable def flatMapFinset {α : Type} (S : Finset α) (f : α → List SieveLabel) : List SieveLabel :=
  S.toList.flatMap f

lemma mem_flatMapFinset {α : Type} {S : Finset α} {f : α → List SieveLabel} {ℓ : SieveLabel} :
    ℓ ∈ flatMapFinset S f ↔ ∃ x ∈ S, ℓ ∈ f x := by
  simp [flatMapFinset]

private lemma list_sum_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma labelMass_flatMapFinset {α : Type} (S : Finset α) (f : α → List SieveLabel) :
    labelMass (flatMapFinset S f) = ∑ x ∈ S, labelMass (f x) := by
  unfold labelMass flatMapFinset
  rw [list_sum_flatMap]
  exact list_sum_map_toList S _

lemma evalLabels_flatMapFinset {α : Type} (S : Finset α) (f : α → List SieveLabel) (n : ℕ) :
    evalLabels (flatMapFinset S f) n = ∑ x ∈ S, evalLabels (f x) n := by
  unfold evalLabels flatMapFinset
  rw [list_sum_flatMap]
  exact list_sum_map_toList S _

/-! ### Section 2: Compact-interval asymptotic parameter threshold -/

/-- Bundles all asymptotic inequalities on `X` needed for the endpoint sieve majorants
on a compact interval `[c₁, c₂] ⊂ (1/2, 1)`. -/
structure BulkSetup (c₁ c₂ C_bin_thr : ℝ) (X : ℕ) : Prop where
  hc1 : (1 : ℝ) / 2 < c₁
  hc12 : c₁ ≤ c₂
  hc2 : c₂ < 1
  hCthr : 2 ≤ C_bin_thr
  hX_exp200 : Real.exp 200 ≤ (X : ℝ)
  hZ_ge4 : 4 ≤ (min (c₁ - 1 / 2) (1 - c₂) / 2000) * Real.log (X : ℝ)
  hL100 : Real.log (X : ℝ) ^ 100 ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 100)
  hL110 : Real.log (X : ℝ) ^ 110 ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 50)
  hCbin : 100 * C_bin_thr ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 100)

lemma exists_bulkSetup_threshold {c₁ c₂ C_bin_thr : ℝ}
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) (hCthr : 2 ≤ C_bin_thr) :
    ∃ X₀ : ℝ, Real.exp 200 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ (X : ℝ) → BulkSetup c₁ c₂ C_bin_thr X := by
  set σ : ℝ := min (c₁ - 1 / 2) (1 - c₂)
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  set δ : ℝ := σ / 2000
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Choose `L₀` so large that `L ≥ L₀` implies `4 ≤ δ L`, `L^110 ≤ X^(σ/100)`, and `100 C_bin_thr ≤ X^(σ/100)`!
  set K : ℝ := 22000 / σ
  have hK_pos : 0 < K := div_pos (by norm_num) hσ_pos
  set L₀ : ℝ := max (max 200 (4 / δ)) (max (K * (Real.log K + 2)) ((100 / σ) * Real.log (100 * C_bin_thr) + 1))
  have hL₀_ge200 : 200 ≤ L₀ := (le_max_left 200 _).trans (le_max_left _ _)
  refine ⟨Real.exp L₀, Real.exp_le_exp.mpr hL₀_ge200, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos L₀) hX
  have hL_ge : L₀ ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos L₀) hX
    rwa [Real.log_exp] at this
  have hL_ge200 : 200 ≤ Real.log (X : ℝ) := hL₀_ge200.trans hL_ge
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith
  have hZ_ge4 : 4 ≤ δ * Real.log (X : ℝ) := by
    have h1 : 4 / δ ≤ Real.log (X : ℝ) := ((le_max_right 200 (4 / δ)).trans (le_max_left _ _)).trans hL_ge
    exact (div_le_iff₀ hδ_pos).mp h1 |>.trans_eq (mul_comm _ _)
  -- Prove `110 * log L ≤ (σ / 100) * L`, giving BOTH `L^100 ≤ X^(σ/100)` and `L^110 ≤ X^(σ/50)`!
  have hL110_small : Real.log (X : ℝ) ^ 110 ≤ (X : ℝ) ^ (σ / 100) := by
    set L := Real.log (X : ℝ)
    have hL_geK : K * (Real.log K + 2) ≤ L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
    have hlogL : Real.log L ≤ (σ / 11000) * L := by
      have h1 : Real.log (L / K) ≤ L / K :=
        (Real.log_le_sub_one_of_pos (div_pos hL_pos hK_pos)).trans (by linarith)
      rw [Real.log_div hL_pos.ne' hK_pos.ne'] at h1
      have h2 : Real.log K ≤ L / K := by
        rw [le_div_iff₀ hK_pos]; linarith [mul_pos hK_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 : Real.log L ≤ 2 * (L / K) := by linarith
      calc Real.log L ≤ 2 * (L / K) := h3
        _ = (σ / 11000) * L := by dsimp only [K]; field_simp [hσ_pos.ne']; ring
    have h110 : ((110 : ℕ) : ℝ) * Real.log L ≤ (σ / 100) * L := by
      push_cast; linarith
    have hexp := Real.exp_le_exp.mpr h110
    rw [Real.exp_nat_mul, Real.exp_log hL_pos] at hexp
    refine hexp.trans_eq ?_
    rw [Real.rpow_def_of_pos hX_pos]; congr 1; dsimp only [L]; ring
  have hL100 : Real.log (X : ℝ) ^ 100 ≤ (X : ℝ) ^ (σ / 100) := by
    have h1 : Real.log (X : ℝ) ^ 100 ≤ Real.log (X : ℝ) ^ 110 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans hL110_small
  have hL110 : Real.log (X : ℝ) ^ 110 ≤ (X : ℝ) ^ (σ / 50) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
      have := Real.add_one_le_exp (200 : ℝ)
      linarith [(Real.exp_le_exp.mpr hL₀_ge200).trans hX]
    exact hL110_small.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hCbin : 100 * C_bin_thr ≤ (X : ℝ) ^ (σ / 100) := by
    have h1 : (100 / σ) * Real.log (100 * C_bin_thr) ≤ Real.log (X : ℝ) := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
      linarith
    have h2 : Real.log (100 * C_bin_thr) ≤ (σ / 100) * Real.log (X : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ σ / 100)
      have h4 : (σ / 100) * ((100 / σ) * Real.log (100 * C_bin_thr)) = Real.log (100 * C_bin_thr) := by
        field_simp [hσ_pos.ne']
      linarith
    have hexp := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by positivity)] at hexp
    refine hexp.trans_eq ?_
    rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring
  exact ⟨hc1, hc12, hc2, hCthr, (Real.exp_le_exp.mpr hL₀_ge200).trans hX, hZ_ge4, hL100, hL110, hCbin⟩

lemma BulkSetup.σ_pos {c₁ c₂ C_bin_thr : ℝ} {X : ℕ} (hs : BulkSetup c₁ c₂ C_bin_thr X) :
    0 < min (c₁ - 1 / 2) (1 - c₂) :=
  lt_min (by linarith [hs.hc1]) (by linarith [hs.hc2])

lemma BulkSetup.σ_le_quarter {c₁ c₂ C_bin_thr : ℝ} {X : ℕ} (hs : BulkSetup c₁ c₂ C_bin_thr X) :
    min (c₁ - 1 / 2) (1 - c₂) ≤ 1 / 4 := by
  have h1 : min (c₁ - 1 / 2) (1 - c₂) ≤ c₁ - 1 / 2 := min_le_left _ _
  have h2 : min (c₁ - 1 / 2) (1 - c₂) ≤ 1 - c₂ := min_le_right _ _
  linarith [hs.hc12]

lemma BulkSetup.X_pos {c₁ c₂ C_bin_thr : ℝ} {X : ℕ} (hs : BulkSetup c₁ c₂ C_bin_thr X) :
    (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hs.hX_exp200

lemma BulkSetup.X_ge1 {c₁ c₂ C_bin_thr : ℝ} {X : ℕ} (hs : BulkSetup c₁ c₂ C_bin_thr X) :
    1 ≤ X := by
  have h1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (200 : ℝ), hs.hX_exp200]
  exact_mod_cast h1

lemma BulkSetup.L_ge200 {c₁ c₂ C_bin_thr : ℝ} {X : ℕ} (hs : BulkSetup c₁ c₂ C_bin_thr X) :
    200 ≤ Real.log (X : ℝ) := by
  have := Real.log_le_log (Real.exp_pos 200) hs.hX_exp200
  rwa [Real.log_exp] at this

lemma BulkSetup.z_ge16 {c₁ c₂ C_bin_thr : ℝ} {X : ℕ} (hs : BulkSetup c₁ c₂ C_bin_thr X) :
    16 ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 2000) := by
  rw [Real.rpow_def_of_pos hs.X_pos]
  have h1 : Real.exp 4 ≤ Real.exp (Real.log (X : ℝ) * (min (c₁ - 1 / 2) (1 - c₂) / 2000)) :=
    Real.exp_le_exp.mpr (by linarith [hs.hZ_ge4])
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  exact he4.trans h1

/-! ### Section 3: Generic Branch 2A (Good-Core Plancherel) & Branch 2B (Bad-Core Marked-Divisor) blocks -/

/-- Auxiliary: `Icc a b` is a valid endpoint bulk interval for `X`. -/
def IsBulkInterval (X a b : ℕ) : Prop :=
  (X : ℝ) / (8 * Real.log (X : ℝ) ^ 10) ≤ (a : ℝ) ∧
  a ≤ b ∧ (b : ℝ) ≤ 8 * (a : ℝ) ∧ (b : ℝ) ≤ 2 * (X : ℝ)

/-- Auxiliary: upper bound on the `log`-range of `m` in Branch 2A and 2B when `u ∈ [-H, log M]`. -/
private lemma m_bounds_of_u_mem {X a b P e k_a n m : ℕ} {s_lo t_hi : ℝ}
    (hX : 1 ≤ X) (hnI : n ∈ Finset.Icc a b) (ha : 1 ≤ a) (hP : 1 ≤ P) (he : 1 ≤ e)
    (_heP : e ≤ P) (hka : 1 ≤ k_a) (hm : 1 ≤ m)
    (hn_eq : n = P * k_a * m * (n / (P * k_a * m))) (hd0 : n / (P * k_a * m) ≠ 0)
    (hu_lo : -((t_hi - s_lo) * Real.log (X : ℝ)) ≤ s_lo * Real.log (X : ℝ) - Real.log ((e * (n / (P * k_a * m)) : ℕ) : ℝ))
    (hu_hi : s_lo * Real.log (X : ℝ) - Real.log ((e * (n / (P * k_a * m)) : ℕ) : ℝ) ≤ Real.log (k_a : ℝ)) :
    (e : ℝ) * (a : ℝ) / ((P : ℝ) * (k_a : ℝ) * (X : ℝ) ^ t_hi) ≤ (m : ℝ) ∧
    (m : ℝ) ≤ (e : ℝ) * (b : ℝ) / ((P : ℝ) * (X : ℝ) ^ s_lo) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set d := n / (P * k_a * m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hka_pos : (0 : ℝ) < (k_a : ℝ) := by exact_mod_cast hka
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := (Finset.mem_Icc.mp hnI).1; exact_mod_cast (by omega : 0 < n)
  have han : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
  have hnb : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).2
  have hnR : (n : ℝ) = (P : ℝ) * (k_a : ℝ) * (m : ℝ) * (d : ℝ) := by exact_mod_cast hn_eq
  have hlog_ed : Real.log ((e * d : ℕ) : ℝ) = Real.log (e : ℝ) + Real.log (d : ℝ) := by
    push_cast; exact Real.log_mul he_pos.ne' hd_pos.ne'
  constructor
  · -- Lower bound: `log(e * d) ≤ t_hi * log X`, so `e * d ≤ X^t_hi`, hence `m = n / (P * k_a * d) ≥ e * a / (P * k_a * X^t_hi)`!
    have hlog_le : Real.log ((e * d : ℕ) : ℝ) ≤ t_hi * Real.log (X : ℝ) := by linarith
    have hed_le : (e : ℝ) * (d : ℝ) ≤ (X : ℝ) ^ t_hi := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity)] at h1
      have h2 : Real.exp (t_hi * Real.log (X : ℝ)) = (X : ℝ) ^ t_hi := by
        rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
      rw [h2] at h1; exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    calc (e : ℝ) * (a : ℝ)
        ≤ (e : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left han he_pos.le
      _ = (m : ℝ) * ((P : ℝ) * (k_a : ℝ)) * ((e : ℝ) * (d : ℝ)) := by rw [hnR]; ring
      _ ≤ (m : ℝ) * ((P : ℝ) * (k_a : ℝ)) * (X : ℝ) ^ t_hi :=
          mul_le_mul_of_nonneg_left hed_le (by positivity)
      _ = (m : ℝ) * ((P : ℝ) * (k_a : ℝ) * (X : ℝ) ^ t_hi) := by ring
  · -- Upper bound: `s_lo * log X - log(e * d) ≤ log k_a`, so `X^s_lo ≤ k_a * e * d`, hence `m ≤ e * b / (P * X^s_lo)`!
    have hlog_ge : s_lo * Real.log (X : ℝ) ≤ Real.log ((k_a * e * d : ℕ) : ℝ) := by
      have h1 : Real.log ((k_a * e * d : ℕ) : ℝ) = Real.log (k_a : ℝ) + Real.log ((e * d : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_mul (by positivity) hd_pos.ne', Real.log_mul hka_pos.ne' he_pos.ne',
          Real.log_mul he_pos.ne' hd_pos.ne']
        ring
      linarith
    have hX_le : (X : ℝ) ^ s_lo ≤ (k_a : ℝ) * (e : ℝ) * (d : ℝ) := by
      have h1 := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log (by positivity)] at h1
      have h2 : Real.exp (s_lo * Real.log (X : ℝ)) = (X : ℝ) ^ s_lo := by
        rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
      rw [h2] at h1; exact_mod_cast h1
    rw [le_div_iff₀ (by positivity)]
    calc (m : ℝ) * ((P : ℝ) * (X : ℝ) ^ s_lo)
        ≤ (m : ℝ) * ((P : ℝ) * ((k_a : ℝ) * (e : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX_le hP_pos.le) hm_pos.le
      _ = (e : ℝ) * (n : ℝ) := by rw [hnR]; ring
      _ ≤ (e : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hnb he_pos.le

/-- **Generic Branch 2A (Good-Core Plancherel Block):**
For fixed `(P, e, p, q)`, interval `[a, b]`, cutoffs `s_lo ≤ t_hi` in `[c₁, c₂]` with
`(t_hi - s_lo) * L ≤ log p`, intermediate cutoff `Z_q = exp V_q ∈ [q, z]`, and any family of
continuous kernels `(F A, F' A)` supported on `[-(t_hi - s_lo) L, log (p q A)]`:
constructs a `List SieveLabel` with moduli `≤ X^(1/2 - σ/2)`, roughness `≤ z`, majorizing
`∑_{d ∣ B} |F A (s_lo L - log(e d))|` for all `n = P p q A B ∈ [a, b]` (`A ≤ X^(σ/5)`, `IsRough Z_q B`),
with `labelMass` bounded by the Plancherel weighted sum! -/
lemma goodCoreBlock {c₁ c₂ C_bin_thr C_bin : ℝ} {X a b P e p q : ℕ} {s_lo t_hi V_q : ℝ}
    (hs : BulkSetup c₁ c₂ C_bin_thr X)
    (hBin : ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → 1 ≤ A → A ≤ B → B ≤ 4 * A →
      C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) →
      ∑ m ∈ (Finset.Icc A B).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
        C_bin / Real.log (2 * u))
    (hCbin_pos : 0 < C_bin)
    (hab : IsBulkInterval X a b)
    (hP1 : 1 ≤ P) (hP_le : (P : ℝ) ≤ Real.log (X : ℝ) ^ 100)
    (he1 : 1 ≤ e) (heP : e ≤ P)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqz : (q : ℝ) ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 2000))
    (hs_lo : c₁ ≤ s_lo) (_hst : s_lo ≤ t_hi) (ht_hi : t_hi ≤ c₂)
    (_hH_le : (t_hi - s_lo) * Real.log (X : ℝ) ≤ Real.log (p : ℝ))
    (hVq_lo : Real.log (q : ℝ) ≤ V_q)
    (hVq_hi : V_q ≤ (min (c₁ - 1 / 2) (1 - c₂) / 2000) * Real.log (X : ℝ))
    (F F' : ℕ → ℝ → ℝ)
    (hF_cont : ∀ A ∈ squarefreeOn ((Finset.Ioc q ⌊Real.exp V_q⌋₊).filter Nat.Prime), Continuous (F A))
    (hF_FTC : ∀ A ∈ squarefreeOn ((Finset.Ioc q ⌊Real.exp V_q⌋₊).filter Nat.Prime),
      ∀ x y : ℝ, x ≤ y → F A y - F A x = ∫ t in x..y, F' A t)
    (hF_int : ∀ A ∈ squarefreeOn ((Finset.Ioc q ⌊Real.exp V_q⌋₊).filter Nat.Prime), Integrable (F A) volume)
    (hF'_int : ∀ A ∈ squarefreeOn ((Finset.Ioc q ⌊Real.exp V_q⌋₊).filter Nat.Prime), Integrable (F' A) volume)
    (hF_supp : ∀ A ∈ squarefreeOn ((Finset.Ioc q ⌊Real.exp V_q⌋₊).filter Nat.Prime), ∀ u : ℝ,
      u < -((t_hi - s_lo) * Real.log (X : ℝ)) ∨ Real.log ((p * q * A : ℕ) : ℝ) < u → F A u = 0) :
    let σ := min (c₁ - 1 / 2) (1 - c₂)
    let δ := σ / 2000
    let z := (X : ℝ) ^ δ
    let Z_q := Real.exp V_q
    let S_q := (Finset.Ioc q ⌊Z_q⌋₊).filter Nat.Prime
    ∃ L_blk : List SieveLabel,
      (∀ ℓ ∈ L_blk, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
      (∀ n ∈ Finset.Icc a b, ∀ A B : ℕ,
        A ∈ squarefreeOn S_q →
        (A : ℝ) ≤ (X : ℝ) ^ (σ / 5) →
        IsRough Z_q B → 1 ≤ B →
        n = P * (p * q * A) * B →
        ∑ d ∈ B.divisors, |F A (s_lo * Real.log (X : ℝ) - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels L_blk n) ∧
      labelMass L_blk ≤
        (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (6 * C_bin / V_q ^ 2) *
          ∑ A ∈ squarefreeOn S_q,
            (sWeight A / (A : ℝ)) * ((∫ u, |F A u|) + (∫ t, |F' A t|)) := by
  intro σ δ z Z_q S_q
  set L := Real.log (X : ℝ)
  have hσ_pos : 0 < σ := hs.σ_pos
  have hσ_le : σ ≤ 1 / 4 := hs.σ_le_quarter
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hL_ge200 : 200 ≤ L := hs.L_ge200
  have hL_pos : 0 < L := by linarith
  have hZq_ge_q : (q : ℝ) ≤ Z_q := by
    have := Real.exp_le_exp.mpr hVq_lo; rwa [Real.exp_log (by exact_mod_cast hq.pos)] at this
  have hZq_ge2 : 2 ≤ Z_q := (by exact_mod_cast hq.two_le : (2 : ℝ) ≤ (q : ℝ)).trans hZq_ge_q
  have hZq_le_z : Z_q ≤ z := by
    dsimp only [Z_q, z]; rw [Real.rpow_def_of_pos hXpos]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hVq_hi)
  have hSq_prime : ∀ r ∈ S_q, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) hab.1
  have ha1 : 1 ≤ a := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by
      have hX_big : 8 * L ^ 10 ≤ (X : ℝ) := by
        have h10 : L ^ 10 ≤ (X : ℝ) ^ (σ / 100) :=
          (pow_le_pow_right₀ (by linarith) (by norm_num : 10 ≤ 100)).trans hs.hL100
        have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (σ / 100) := (by linarith [hs.hCthr] : (8 : ℝ) ≤ 100 * C_bin_thr).trans hs.hCbin
        calc 8 * L ^ 10 ≤ (X : ℝ) ^ (σ / 100) * (X : ℝ) ^ (σ / 100) := mul_le_mul h8 h10 (by positivity) (by positivity)
          _ = (X : ℝ) ^ (σ / 50) := by rw [← Real.rpow_add hXpos]; congr 1; ring
          _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          _ = (X : ℝ) := Real.rpow_one _
      exact ((one_le_div (by positivity)).mpr hX_big).trans hab.1
    exact_mod_cast h1
  -- Build the label list over `A ∈ goodA`, `l ∈ Icc l_lo l_hi`, `m ∈ goodM A l`!
  let goodA : Finset ℕ := (squarefreeOn S_q).filter (fun A : ℕ => (A : ℝ) ≤ (X : ℝ) ^ (σ / 5))
  let mLo (A : ℕ) : ℝ := (e : ℝ) * (a : ℝ) / ((P : ℝ) * ((p * q * A : ℕ) : ℝ) * (X : ℝ) ^ t_hi)
  let mHi (A : ℕ) : ℝ := (e : ℝ) * (b : ℝ) / ((P : ℝ) * (X : ℝ) ^ s_lo)
  let lLo (A : ℕ) : ℕ := ⌊Real.log (mLo A)⌋₊
  let lHi (A : ℕ) : ℕ := ⌊Real.log (mHi A)⌋₊
  let θ_val (A : ℕ) : ℝ := s_lo * L - Real.log (a : ℝ) + Real.log ((((P * (p * q * A) : ℕ) : ℝ)) / (e : ℝ))
  let goodM (l : ℕ) : Finset ℕ :=
    (unitLogBin l).filter (fun m : ℕ => IsRough Z_q m ∧ 1 ≤ m ∧ (m : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ))
  let mkLab (A l m : ℕ) : SieveLabel :=
    { k := max 1 (P * (p * q * A) * m)
      u := Z_q
      w := max 0 (binSup (F A) ((⌊θ_val A⌋ + (l : ℤ) - 3 : ℤ) : ℝ) ((⌊θ_val A⌋ + (l : ℤ) + 3 : ℤ) : ℝ))
      hk := le_max_left _ _
      hu := by linarith
      hw := le_max_left _ _ }
  let L_blk : List SieveLabel :=
    flatMapFinset goodA fun A =>
      flatMapFinset (Finset.Icc (lLo A) (lHi A)) fun l =>
        labelsOfFinset (goodM l) fun m => mkLab A l m
  refine ⟨L_blk, ?_, ?_, ?_⟩
  · -- Part 1: Modulus `≤ X^(1/2 - σ/2)` and roughness `≤ z`!
    intro ℓ hℓ
    rw [mem_flatMapFinset] at hℓ; rcases hℓ with ⟨A, hA, hℓ⟩
    rw [mem_flatMapFinset] at hℓ; rcases hℓ with ⟨l, _, hℓ⟩
    rw [mem_labelsOfFinset] at hℓ; rcases hℓ with ⟨m, hm, rfl⟩
    have hA_sq : A ∈ squarefreeOn S_q := (Finset.mem_filter.mp hA).1
    have hA_le : (A : ℝ) ≤ (X : ℝ) ^ (σ / 5) := (Finset.mem_filter.mp hA).2
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp hA_sq).1
    have hm1 : 1 ≤ m := (Finset.mem_filter.mp hm).2.2.1
    have hm_le : (m : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := (Finset.mem_filter.mp hm).2.2.2
    have hprod_ge1 : 1 ≤ P * (p * q * A) * m := by
      have hpq1 : 1 ≤ p * q := Nat.mul_le_mul hp.one_le hq.one_le
      have : 1 ≤ p * q * A := Nat.mul_le_mul hpq1 hA1
      exact Nat.mul_le_mul (Nat.mul_le_mul hP1 this) hm1
    refine ⟨?_, hZq_le_z⟩
    dsimp only [mkLab]
    rw [max_eq_right hprod_ge1]
    have hpz : (p : ℝ) ≤ z := (by exact_mod_cast hpq.le : (p : ℝ) ≤ (q : ℝ)).trans hqz
    have h4 : (4 : ℝ) ≤ (X : ℝ) ^ (σ / 100) := (by linarith [hs.hCthr] : (4 : ℝ) ≤ 100 * C_bin_thr).trans hs.hCbin
    calc ((P * (p * q * A) * m : ℕ) : ℝ)
        = (P : ℝ) * (p : ℝ) * (q : ℝ) * (A : ℝ) * (m : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) ^ (σ / 100) * z * z * (X : ℝ) ^ (σ / 5) * (4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by
          have hP' : (P : ℝ) ≤ (X : ℝ) ^ (σ / 100) := hP_le.trans hs.hL100
          gcongr
      _ = 4 * ((X : ℝ) ^ (σ / 100) * (X : ℝ) ^ δ * (X : ℝ) ^ δ * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by ring
      _ ≤ (X : ℝ) ^ (σ / 100) * ((X : ℝ) ^ (σ / 100) * (X : ℝ) ^ δ * (X : ℝ) ^ δ * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (X : ℝ) ^ (σ / 100 + σ / 100 + δ + δ + σ / 5 + ((1 : ℝ) / 2 - σ)) := by
          simp only [← Real.rpow_add hXpos]; congr 1; ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
  · -- Part 2: Majorization on `n ∈ Icc a b`!
    intro n hnI A B hA_pow hA_le hB_rough hB1 hn_eq
    have hA_sq : A ∈ squarefreeOn S_q := hA_pow
    have hA_mem : A ∈ goodA := Finset.mem_filter.mpr ⟨hA_sq, hA_le⟩
    have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp hA_sq).1
    have hpqA1 : 1 ≤ p * q * A := Nat.mul_le_mul (Nat.mul_le_mul hp.one_le hq.one_le) hA1
    -- Restrict `evalLabels L_blk n` to the single term `A ∈ goodA`!
    rw [evalLabels_flatMapFinset]
    refine le_trans ?_ (Finset.single_le_sum (fun A' _ => evalLabels_nonneg _ n) hA_mem)
    rw [evalLabels_flatMapFinset]
    -- Reindex `∑ d ∈ B.divisors` by `m = B / d`!
    have hB0 : B ≠ 0 := by omega
    have hinv_sum : ∑ d ∈ B.divisors, |F A (s_lo * L - Real.log ((e * d : ℕ) : ℝ))| =
        ∑ m ∈ B.divisors, |F A (s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ))| := by
      refine Finset.sum_bij (fun d _ => B / d) ?_ ?_ ?_ ?_
      · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hB0⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
        have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
        have hd1_pos : 0 < B / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
        have : d₁ * (B / d₁) = d₂ * (B / d₁) := by
          calc d₁ * (B / d₁) = B := h1
            _ = d₂ * (B / d₂) := h2.symm
            _ = d₂ * (B / d₁) := by rw [heq]
        exact mul_right_cancel₀ hd1_pos.ne' this
      · intro m hm
        refine ⟨B / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), hB0⟩, ?_⟩
        exact Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hB0
      · intro d hd
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hB0]
    rw [hinv_sum]
    -- Every `m ∈ B.divisors` with nonzero kernel value lies in `goodM (⌊log m⌋₊)` with `⌊log m⌋₊ ∈ Icc (lLo A) (lHi A)`!
    let predM (m : ℕ) : Prop :=
      -((t_hi - s_lo) * L) ≤ s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ) ∧
      s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ) ≤ Real.log ((p * q * A : ℕ) : ℝ)
    let activeM : Finset ℕ := B.divisors.filter predM
    have hact_eq : ∑ m ∈ B.divisors, |F A (s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ))| =
        ∑ m ∈ activeM, |F A (s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ))| := by
      rw [← Finset.sum_filter_add_sum_filter_not B.divisors predM]
      have hzero : ∑ m ∈ B.divisors.filter (fun m : ℕ => ¬ predM m),
          |F A (s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ))| = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hnot : ¬ predM m := (Finset.mem_filter.mp hm).2
        dsimp only [predM] at hnot
        rw [not_and_or, not_le, not_le] at hnot
        rw [hF_supp A hA_sq _ hnot, abs_zero]
      rw [hzero, add_zero]
    rw [hact_eq]
    -- Group `activeM` by `l = ⌊log m⌋₊ ∈ Icc (lLo A) (lHi A)`!
    have hmaps : ∀ m ∈ activeM, ⌊Real.log (m : ℝ)⌋₊ ∈ Finset.Icc (lLo A) (lHi A) ∧ m ∈ goodM ⌊Real.log (m : ℝ)⌋₊ := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmB, hu_lo, hu_hi⟩
      have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hmB
      have hm_dvd : m ∣ B := Nat.dvd_of_mem_divisors hmB
      have hBm : m * (B / m) = B := Nat.mul_div_cancel' hm_dvd
      have hBm0 : B / m ≠ 0 := by intro h; rw [h, mul_zero] at hBm; exact hB0 hBm.symm
      have hn_mul : n = P * (p * q * A) * m * (B / m) := by
        calc n = P * (p * q * A) * B := hn_eq
          _ = P * (p * q * A) * (m * (B / m)) := by rw [hBm]
          _ = P * (p * q * A) * m * (B / m) := by ring
      have hn_div : n / (P * (p * q * A) * m) = B / m := by
        rw [hn_mul, Nat.mul_div_right _ (by positivity)]
      have hn_eq' : n = P * (p * q * A) * m * (n / (P * (p * q * A) * m)) := by
        rw [hn_div]; exact hn_mul
      rw [← hn_div] at hu_lo hu_hi hBm0
      obtain ⟨hm_lo, hm_hi⟩ := m_bounds_of_u_mem hs.X_ge1 hnI ha1 hP1 he1 heP hpqA1 hm1 hn_eq' hBm0 hu_lo hu_hi
      have hmLo_pos : 0 < mLo A := by dsimp only [mLo]; positivity
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hlog_lo : Real.log (mLo A) ≤ Real.log (m : ℝ) := Real.log_le_log hmLo_pos hm_lo
      have hlog_hi : Real.log (m : ℝ) ≤ Real.log (mHi A) := Real.log_le_log hm_pos hm_hi
      have hl_mem : ⌊Real.log (m : ℝ)⌋₊ ∈ Finset.Icc (lLo A) (lHi A) :=
        Finset.mem_Icc.mpr ⟨Nat.floor_le_floor hlog_lo, Nat.floor_le_floor hlog_hi⟩
      have hm_le_4X : (m : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
        have heP_le : (e : ℝ) / (P : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hP1)).mpr (by exact_mod_cast heP)
        have hXs : (X : ℝ) ^ ((1 : ℝ) / 2 + σ) ≤ (X : ℝ) ^ s_lo :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left (c₁ - 1 / 2) (1 - c₂)])
        have hdiv_le : (b : ℝ) / (X : ℝ) ^ s_lo ≤ (2 * (X : ℝ)) / (X : ℝ) ^ ((1 : ℝ) / 2 + σ) :=
          div_le_div₀ (by linarith) hab.2.2.2 (Real.rpow_pos_of_pos hXpos _) hXs
        calc (m : ℝ) ≤ (e : ℝ) * (b : ℝ) / ((P : ℝ) * (X : ℝ) ^ s_lo) := hm_hi
          _ = ((e : ℝ) / (P : ℝ)) * ((b : ℝ) / (X : ℝ) ^ s_lo) := by ring
          _ ≤ 1 * ((2 * (X : ℝ)) / (X : ℝ) ^ ((1 : ℝ) / 2 + σ)) :=
              mul_le_mul heP_le hdiv_le (div_nonneg (Nat.cast_nonneg b) (Real.rpow_pos_of_pos hXpos _).le) zero_le_one
          _ = 2 * ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 2 + σ)) := by rw [one_mul, Real.rpow_one]; ring
          _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := by rw [← Real.rpow_sub hXpos]; congr 2; ring
          _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hXpos _).le
      exact ⟨hl_mem, Finset.mem_filter.mpr ⟨mem_unitLogBin_floor_log hm1, isRough_of_dvd hm_dvd hB_rough, hm1, hm_le_4X⟩⟩
    -- Partition `activeM` by `l = ⌊log m⌋₊` and match each `m` to its label `mkLab A l m`!
    have hpart : ∑ m ∈ activeM, |F A (s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ))| =
        ∑ l ∈ Finset.Icc (lLo A) (lHi A),
          ∑ m ∈ activeM.filter (fun m : ℕ => ⌊Real.log (m : ℝ)⌋₊ = l),
            |F A (s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ))| := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun m hm => (hmaps m hm).1)]
    rw [hpart]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [evalLabels_labelsOfFinset]
    have hsub_m : activeM.filter (fun m : ℕ => ⌊Real.log (m : ℝ)⌋₊ = l) ⊆ goodM l := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmA, hfl⟩
      rw [← hfl]; exact (hmaps m hmA).2
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun m _ _ => by
      split_ifs
      · exact (mkLab A l m).hw
      · exact le_rfl)
    refine Finset.sum_le_sum fun m hm => ?_
    rcases Finset.mem_filter.mp hm with ⟨hmA, hfl⟩
    have hmB : m ∈ B.divisors := (Finset.mem_filter.mp hmA).1
    have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hmB
    have hm_dvd : m ∣ B := Nat.dvd_of_mem_divisors hmB
    have hBm : m * (B / m) = B := Nat.mul_div_cancel' hm_dvd
    have hprod_ge1 : 1 ≤ P * (p * q * A) * m := Nat.mul_le_mul (Nat.mul_le_mul hP1 hpqA1) hm1
    have hn_mul : n = P * (p * q * A) * m * (B / m) := by
      calc n = P * (p * q * A) * B := hn_eq
        _ = P * (p * q * A) * (m * (B / m)) := by rw [hBm]
        _ = P * (p * q * A) * m * (B / m) := by ring
    have hkdvd : (mkLab A l m).k ∣ n := by
      dsimp only [mkLab]; rw [max_eq_right hprod_ge1]
      exact ⟨B / m, hn_mul⟩
    have hdiv_eq : n / (mkLab A l m).k = B / m := by
      dsimp only [mkLab]; rw [max_eq_right hprod_ge1]
      rw [hn_mul, Nat.mul_div_right _ (by omega)]
    have hrough_q : IsRough (mkLab A l m).u (n / (mkLab A l m).k) := by
      rw [hdiv_eq]; exact isRough_of_dvd (Nat.div_dvd_of_dvd hm_dvd) hB_rough
    rw [ite_eq_left ⟨hkdvd, hrough_q⟩]
    dsimp only [mkLab]
    refine le_trans ?_ (le_max_right 0 _)
    refine abs_le_binSup (hF_cont A hA_sq) ?_
    -- Show `u_arg = s_lo * L - log(e * (B / m)) ∈ [⌊θ_val A⌋ + l - 3, ⌊θ_val A⌋ + l + 3]`!
    have hlogm := log_mem_Icc_of_mem_unitLogBin (hfl ▸ mem_unitLogBin_floor_log hm1)
    have hBm0 : B / m ≠ 0 := by intro h; rw [h, mul_zero] at hBm; exact hB0 hBm.symm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hnI).1; exact_mod_cast (by omega : 0 < n)
    have hu_eq : s_lo * L - Real.log ((e * (B / m) : ℕ) : ℝ) =
        θ_val A + Real.log (m : ℝ) - (Real.log (n : ℝ) - Real.log (a : ℝ)) := by
      have hn_mulR : (n : ℝ) = ((P * (p * q * A) : ℕ) : ℝ) * (m : ℝ) * ((B / m : ℕ) : ℝ) := by
        exact_mod_cast hn_mul
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hBm_pos : (0 : ℝ) < ((B / m : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hBm0
      have hPpqA_pos : (0 : ℝ) < ((P * (p * q * A) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < P) (by omega : 0 < p * q * A)
      have h1 : Real.log (n : ℝ) = Real.log ((P * (p * q * A) : ℕ) : ℝ) + Real.log (m : ℝ) + Real.log ((B / m : ℕ) : ℝ) := by
        rw [hn_mulR, Real.log_mul (mul_pos hPpqA_pos hm_pos).ne' hBm_pos.ne',
          Real.log_mul hPpqA_pos.ne' hm_pos.ne']
      have h2 : Real.log ((e * (B / m) : ℕ) : ℝ) = Real.log (e : ℝ) + Real.log ((B / m : ℕ) : ℝ) := by
        push_cast; exact Real.log_mul he_pos.ne' hBm_pos.ne'
      have h3 : Real.log (((P * (p * q * A) : ℕ) : ℝ) / (e : ℝ)) =
          Real.log ((P * (p * q * A) : ℕ) : ℝ) - Real.log (e : ℝ) :=
        Real.log_div hPpqA_pos.ne' he_pos.ne'
      dsimp only [θ_val]; rw [h1, h2, h3]; ring
    have hlogna_lo : 0 ≤ Real.log (n : ℝ) - Real.log (a : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log ha_pos (show (a : ℝ) ≤ (n : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hnI).1))
    have hlogna_hi : Real.log (n : ℝ) - Real.log (a : ℝ) ≤ 3 := by
      have hnb : (n : ℝ) ≤ 8 * (a : ℝ) := (show (n : ℝ) ≤ (b : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hnI).2).trans hab.2.2.1
      have h1 : Real.log (n : ℝ) ≤ Real.log (8 * (a : ℝ)) := Real.log_le_log hn_pos hnb
      rw [Real.log_mul (by norm_num) ha_pos.ne'] at h1
      have hlog8 : Real.log 8 ≤ 3 := by
        have h8 : (8 : ℝ) ≤ Real.exp 3 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have := Real.log_le_log (by norm_num) h8; rwa [Real.log_exp] at this
      linarith
    have hfl_lo : (⌊θ_val A⌋ : ℝ) ≤ θ_val A := Int.floor_le _
    have hfl_hi : θ_val A < (⌊θ_val A⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hu_eq]
    constructor <;> push_cast <;> linarith
  · -- Part 3: Label mass bound!
    rw [labelMass_flatMapFinset]
    have hA_bound : ∀ A ∈ goodA,
        labelMass (flatMapFinset (Finset.Icc (lLo A) (lHi A)) fun l =>
          labelsOfFinset (goodM l) fun m => mkLab A l m) ≤
        (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (6 * C_bin / V_q ^ 2) *
          ((sWeight A / (A : ℝ)) * ((∫ u, |F A u|) + (∫ t, |F' A t|))) := by
      intro A hA
      have hA_sq : A ∈ squarefreeOn S_q := (Finset.mem_filter.mp hA).1
      have hA_le : (A : ℝ) ≤ (X : ℝ) ^ (σ / 5) := (Finset.mem_filter.mp hA).2
      have hA1 : 1 ≤ A := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp hA_sq).1
      have hpqA1 : 1 ≤ p * q * A := Nat.mul_le_mul (Nat.mul_le_mul hp.one_le hq.one_le) hA1
      -- Show `C_bin_thr * (max Z_q 2)^200 ≤ exp (lLo A)` so `sum_unitLogBin_rough_le` applies!
      have hlo_bin : C_bin_thr * (max Z_q 2) ^ 200 ≤ Real.exp (lLo A : ℝ) := by
        have hmax_eq : max Z_q 2 = Z_q := max_eq_left hZq_ge2
        rw [hmax_eq]
        have hpz : (p : ℝ) ≤ z := (by exact_mod_cast hpq.le : (p : ℝ) ≤ (q : ℝ)).trans hqz
        have hmLo_ge : 3 * C_bin_thr * z ^ 200 ≤ mLo A := by
          have ha_ge : (X : ℝ) / (8 * L ^ 10) ≤ (a : ℝ) := hab.1
          have hP_le' : (P : ℝ) ≤ L ^ 100 := hP_le
          have hXt_le : (X : ℝ) ^ t_hi ≤ (X : ℝ) ^ (1 - σ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right (c₁ - 1 / 2) (1 - c₂)])
          have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
          have hden_le : (P : ℝ) * ((p * q * A : ℕ) : ℝ) * (X : ℝ) ^ t_hi ≤
              L ^ 100 * z ^ 2 * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ) := by
            push_cast
            calc (P : ℝ) * ((p : ℝ) * (q : ℝ) * (A : ℝ)) * (X : ℝ) ^ t_hi
                ≤ L ^ 100 * (z * z * (X : ℝ) ^ (σ / 5)) * (X : ℝ) ^ (1 - σ) := by gcongr
              _ = L ^ 100 * z ^ 2 * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ) := by ring
          have hmLo_ge1 : (X : ℝ) / (8 * L ^ 110 * z ^ 2 * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ)) ≤ mLo A := by
            dsimp only [mLo]
            calc (X : ℝ) / (8 * L ^ 110 * z ^ 2 * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ))
                = (1 * ((X : ℝ) / (8 * L ^ 10))) / (L ^ 100 * z ^ 2 * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ)) := by
                    field_simp [hL_pos.ne']
              _ ≤ ((e : ℝ) * (a : ℝ)) / ((P : ℝ) * ((p * q * A : ℕ) : ℝ) * (X : ℝ) ^ t_hi) :=
                    div_le_div₀ (by positivity) (mul_le_mul he1R ha_ge (by positivity) (by positivity)) (by positivity) hden_le
          refine le_trans ?_ hmLo_ge1
          rw [le_div_iff₀ (by positivity)]
          have h24C : 24 * C_bin_thr ≤ (X : ℝ) ^ (σ / 100) := (by linarith [hs.hCthr] : 24 * C_bin_thr ≤ 100 * C_bin_thr).trans hs.hCbin
          have hz_pow : z ^ 200 * z ^ 2 = (X : ℝ) ^ (202 * δ) := by
            dsimp only [z]
            rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
          calc 3 * C_bin_thr * z ^ 200 * (8 * L ^ 110 * z ^ 2 * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ))
              = (24 * C_bin_thr) * L ^ 110 * (z ^ 200 * z ^ 2) * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ) := by ring
            _ ≤ (X : ℝ) ^ (σ / 100) * (X : ℝ) ^ (σ / 50) * (X : ℝ) ^ (202 * δ) * (X : ℝ) ^ (σ / 5) * (X : ℝ) ^ (1 - σ) := by
                rw [hz_pow]; have := hs.hL110; gcongr
            _ = (X : ℝ) ^ (σ / 100 + σ / 50 + 202 * δ + σ / 5 + (1 - σ)) := by
                simp only [← Real.rpow_add hXpos]
            _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
            _ = (X : ℝ) := Real.rpow_one _
        have hmLo_gt1 : 1 ≤ mLo A := by
          have hz1 : (1 : ℝ) ≤ z ^ 200 := one_le_pow₀ (by linarith [hs.z_ge16])
          have : (3 : ℝ) * C_bin_thr ≥ 6 := by linarith [hs.hCthr]
          nlinarith
        have hlog_nn : 0 ≤ Real.log (mLo A) := Real.log_nonneg hmLo_gt1
        have hfl_gt : Real.log (mLo A) - 1 < (lLo A : ℝ) := by
          dsimp only [lLo]; linarith [Nat.lt_floor_add_one (Real.log (mLo A))]
        have hexp_ge : mLo A / 3 ≤ Real.exp (lLo A : ℝ) := by
          have h1 := Real.exp_le_exp.mpr hfl_gt.le
          rw [Real.exp_sub, Real.exp_log (by linarith)] at h1
          exact (div_le_div_of_nonneg_left (by linarith) (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))).trans h1
        have hz_mono : Z_q ^ 200 ≤ z ^ 200 := pow_le_pow_left₀ (by linarith) hZq_le_z 200
        have : C_bin_thr * Z_q ^ 200 ≤ mLo A / 3 := by
          have : C_bin_thr * Z_q ^ 200 ≤ C_bin_thr * z ^ 200 := mul_le_mul_of_nonneg_left hz_mono (by linarith [hs.hCthr])
          linarith
        exact this.trans hexp_ge
      rw [labelMass_flatMapFinset]
      have hlogZq : V_q ≤ Real.log (2 * Z_q) := by
        have h1 : Real.log Z_q ≤ Real.log (2 * Z_q) := Real.log_le_log (Real.exp_pos _) (by linarith)
        rwa [Real.log_exp] at h1
      have hVq_pos : 0 < V_q := lt_of_lt_of_le (Real.log_pos (by exact_mod_cast hq.one_lt)) hVq_lo
      set wA : ℕ → ℝ := fun l =>
        max 0 (binSup (F A) ((⌊θ_val A⌋ + (l : ℤ) - 3 : ℤ) : ℝ) ((⌊θ_val A⌋ + (l : ℤ) + 3 : ℤ) : ℝ))
      have hstep1 :
          ∑ l ∈ Finset.Icc (lLo A) (lHi A), labelMass (labelsOfFinset (goodM l) fun m => mkLab A l m) ≤
          ((sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (sWeight A / (A : ℝ)) / V_q) *
            ∑ l ∈ Finset.Icc (lLo A) (lHi A), wA l *
              ∑ m ∈ (unitLogBin l).filter (fun m : ℕ => IsRough Z_q m), sWeight m / (m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [labelMass_labelsOfFinset, Finset.mul_sum, Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum fun m hm => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩)
            (fun m _ _ => by
              have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q; have := sWeight_nonneg A
              exact mul_nonneg (by positivity) (mul_nonneg (le_max_left 0 _)
                (div_nonneg (sWeight_nonneg m) (Nat.cast_nonneg m)))))
        have hm1 : 1 ≤ m := (Finset.mem_filter.mp hm).2.2.1
        have hprod_ge1 : 1 ≤ P * (p * q * A) * m := Nat.mul_le_mul (Nat.mul_le_mul hP1 hpqA1) hm1
        dsimp only [mkLab]
        rw [max_eq_right hprod_ge1]
        have hs_mul : sWeight (P * (p * q * A) * m) ≤ sWeight P * sWeight p * sWeight q * sWeight A * sWeight m := by
          calc sWeight (P * (p * q * A) * m)
              ≤ sWeight (P * (p * q * A)) * sWeight m := sWeight_mul_le _ _
            _ ≤ (sWeight P * sWeight (p * q * A)) * sWeight m :=
                mul_le_mul_of_nonneg_right (sWeight_mul_le _ _) (sWeight_nonneg m)
            _ ≤ (sWeight P * (sWeight (p * q) * sWeight A)) * sWeight m :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sWeight_mul_le _ _) (sWeight_nonneg P)) (sWeight_nonneg m)
            _ ≤ (sWeight P * ((sWeight p * sWeight q) * sWeight A)) * sWeight m :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (sWeight_mul_le _ _) (sWeight_nonneg A)) (sWeight_nonneg P)) (sWeight_nonneg m)
            _ = sWeight P * sWeight p * sWeight q * sWeight A * sWeight m := by ring
        have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
        have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hden_pos : 0 < ((P * (p * q * A) * m : ℕ) : ℝ) * V_q := by
          have : (0 : ℝ) < ((P * (p * q * A) * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P * (p * q * A) * m)
          exact mul_pos this hVq_pos
        calc wA l * sWeight (P * (p * q * A) * m) / (((P * (p * q * A) * m : ℕ) : ℝ) * Real.log (2 * Z_q))
            ≤ wA l * (sWeight P * sWeight p * sWeight q * sWeight A * sWeight m) /
                (((P * (p * q * A) * m : ℕ) : ℝ) * V_q) :=
              div_le_div₀ (by have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q
                              have := sWeight_nonneg A; have := sWeight_nonneg m; positivity)
                (mul_le_mul_of_nonneg_left hs_mul (le_max_left 0 _)) hden_pos
                (mul_le_mul_of_nonneg_left hlogZq (Nat.cast_nonneg _))
          _ = ((sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (sWeight A / (A : ℝ)) / V_q) *
                (wA l * (sWeight m / (m : ℝ))) := by
              push_cast
              field_simp [hP_pos.ne', hp_pos.ne', hq_pos.ne', hA_pos.ne', hm_pos.ne', hVq_pos.ne']
      -- Apply `sum_unitLogBin_rough_le` and `sum_binSup_width_le` (with `R = 3`)!
      have hstep2 := sum_unitLogBin_rough_le hBin (by linarith : 1 ≤ Z_q) (l_hi := lHi A) hlo_bin wA (fun _ => le_max_left 0 _)
      have hstep3 : ∑ l ∈ Finset.Icc (lLo A) (lHi A), wA l ≤ 6 * ((∫ u, |F A u|) + (∫ t, |F' A t|)) := by
        have hw_eq : ∀ l : ℕ, wA l =
            binSup (F A) (((⌊θ_val A⌋ + (l : ℤ)) - 3 : ℤ) : ℝ) (((⌊θ_val A⌋ + (l : ℤ)) + 3 : ℤ) : ℝ) := by
          intro l
          dsimp only [wA]
          refine max_eq_right (binSup_nonneg (hF_cont A hA_sq) ?_)
          exact_mod_cast (by omega : ⌊θ_val A⌋ + (l : ℤ) - 3 ≤ ⌊θ_val A⌋ + (l : ℤ) + 3)
        simp only [hw_eq]
        let S_J : Finset ℤ := (Finset.Icc (lLo A) (lHi A)).image (fun l : ℕ => ⌊θ_val A⌋ + (l : ℤ))
        have hinj : Set.InjOn (fun l : ℕ => ⌊θ_val A⌋ + (l : ℤ)) ((Finset.Icc (lLo A) (lHi A)) : Set ℕ) := by
          intro x _ y _ hxy; dsimp only at hxy; omega
        rw [← Finset.sum_image (f := fun j : ℤ => binSup (F A) ((j - 3 : ℤ) : ℝ) ((j + 3 : ℤ) : ℝ)) hinj]
        have hb := sum_binSup_width_le (hF_cont A hA_sq) (hF_FTC A hA_sq) (hF_int A hA_sq) (hF'_int A hA_sq)
          (R := 3) (by norm_num) S_J
        calc ∑ j ∈ S_J, binSup (F A) ((j - 3 : ℤ) : ℝ) ((j + 3 : ℤ) : ℝ)
            ≤ 2 * ((3 : ℕ) : ℝ) * ((∫ u, |F A u|) + (∫ t, |F' A t|)) := hb
          _ = 6 * ((∫ u, |F A u|) + (∫ t, |F' A t|)) := by norm_num
      have hCbin_div : C_bin / Real.log (2 * Z_q) ≤ C_bin / V_q :=
        div_le_div_of_nonneg_left hCbin_pos.le hVq_pos hlogZq
      calc ∑ l ∈ Finset.Icc (lLo A) (lHi A), labelMass (labelsOfFinset (goodM l) fun m => mkLab A l m)
          ≤ ((sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (sWeight A / (A : ℝ)) / V_q) *
              ((C_bin / Real.log (2 * Z_q)) * ∑ l ∈ Finset.Icc (lLo A) (lHi A), wA l) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by
              have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q; have := sWeight_nonneg A
              positivity))
        _ ≤ ((sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (sWeight A / (A : ℝ)) / V_q) *
              ((C_bin / V_q) * (6 * ((∫ u, |F A u|) + (∫ t, |F' A t|)))) := by
            have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q; have := sWeight_nonneg A
            have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc (lLo A) (lHi A), wA l := Finset.sum_nonneg fun _ _ => le_max_left 0 _
            gcongr
        _ = (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (6 * C_bin / V_q ^ 2) *
              ((sWeight A / (A : ℝ)) * ((∫ u, |F A u|) + (∫ t, |F' A t|))) := by ring
    have hsubA : goodA ⊆ squarefreeOn S_q := Finset.filter_subset _ _
    have hcoeff_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (6 * C_bin / V_q ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sWeight_nonneg P) (Nat.cast_nonneg P))
        (div_nonneg (sWeight_nonneg p) (Nat.cast_nonneg p)))
        (div_nonneg (sWeight_nonneg q) (Nat.cast_nonneg q)))
        (div_nonneg (mul_nonneg (by norm_num) hCbin_pos.le) (sq_nonneg V_q))
    calc ∑ A ∈ goodA, labelMass (flatMapFinset (Finset.Icc (lLo A) (lHi A)) fun l =>
            labelsOfFinset (goodM l) fun m => mkLab A l m)
        ≤ ∑ A ∈ goodA,
            (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (6 * C_bin / V_q ^ 2) *
              ((sWeight A / (A : ℝ)) * ((∫ u, |F A u|) + (∫ t, |F' A t|))) :=
          Finset.sum_le_sum hA_bound
      _ ≤ ∑ A ∈ squarefreeOn S_q,
            (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (6 * C_bin / V_q ^ 2) *
              ((sWeight A / (A : ℝ)) * ((∫ u, |F A u|) + (∫ t, |F' A t|))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubA fun A _ _ =>
            mul_nonneg hcoeff_nn (mul_nonneg (div_nonneg (sWeight_nonneg A) (Nat.cast_nonneg A))
              (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)))
      _ = (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
            (6 * C_bin / V_q ^ 2) *
            ∑ A ∈ squarefreeOn S_q,
              (sWeight A / (A : ℝ)) * ((∫ u, |F A u|) + (∫ t, |F' A t|)) :=
          (Finset.mul_sum _ _ _).symm

private lemma badCore_cover_aux {act D_set : Finset ℕ} {D_of : ℕ → ℕ} {m_of : ℕ → ℕ → ℕ}
    {lo_R hi_R : ℕ → ℝ} {goodM : ℕ → ℕ → Finset ℕ} {mkLab : ℕ → ℕ → SieveLabel}
    {M_w : ℝ} {n : ℕ} {g : ℕ → ℝ}
    (hMw : 0 ≤ M_w)
    (hlab_w : ∀ D m, (mkLab D m).w = M_w)
    (hg_le : ∀ d ∈ act, g d ≤ M_w)
    (hD_mem : ∀ d ∈ act, D_of d ∈ D_set)
    (hl_mem : ∀ d ∈ act,
      ⌊Real.log ((m_of (D_of d) d : ℕ) : ℝ)⌋₊ ∈
        Finset.Icc ⌊Real.log (lo_R (D_of d))⌋₊ ⌊Real.log (hi_R (D_of d))⌋₊)
    (hm_mem : ∀ d ∈ act,
      m_of (D_of d) d ∈ goodM (D_of d) ⌊Real.log ((m_of (D_of d) d : ℕ) : ℝ)⌋₊)
    (hm_inj : ∀ D ∈ D_set, Set.InjOn (m_of D) ((act.filter (fun d : ℕ => D_of d = D)) : Set ℕ))
    (hdiv_rough : ∀ d ∈ act,
      (mkLab (D_of d) (m_of (D_of d) d)).k ∣ n ∧
      IsRough (mkLab (D_of d) (m_of (D_of d) d)).u (n / (mkLab (D_of d) (m_of (D_of d) d)).k)) :
    ∑ d ∈ act, g d ≤
      evalLabels (flatMapFinset D_set fun D =>
        flatMapFinset (Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊) fun l =>
          labelsOfFinset (goodM D l) fun m => mkLab D m) n := by
  rw [evalLabels_flatMapFinset]
  rw [← Finset.sum_fiberwise_of_maps_to (g := D_of) hD_mem]
  refine Finset.sum_le_sum fun D hD => ?_
  rw [evalLabels_flatMapFinset]
  set S_D := act.filter (fun d : ℕ => D_of d = D)
  have hl_SD : ∀ d ∈ S_D,
      ⌊Real.log ((m_of D d : ℕ) : ℝ)⌋₊ ∈ Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊ := by
    intro d hd
    have hd_act := (Finset.mem_filter.mp hd).1
    have hD_eq := (Finset.mem_filter.mp hd).2
    simpa only [hD_eq] using hl_mem d hd_act
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => ⌊Real.log ((m_of D d : ℕ) : ℝ)⌋₊) hl_SD]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [evalLabels_labelsOfFinset]
  set S_Dl := S_D.filter (fun d : ℕ => ⌊Real.log ((m_of D d : ℕ) : ℝ)⌋₊ = l)
  have hinj : Set.InjOn (m_of D) (S_Dl : Set ℕ) :=
    (hm_inj D hD).mono (by intro d hd; exact (Finset.mem_filter.mp hd).1)
  have hsub : S_Dl.image (m_of D) ⊆ goodM D l := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
    have hfl := (Finset.mem_filter.mp hd).2
    have hd_SD := (Finset.mem_filter.mp hd).1
    have hd_act := (Finset.mem_filter.mp hd_SD).1
    have hD_eq := (Finset.mem_filter.mp hd_SD).2
    have h1 := hm_mem d hd_act
    rw [hD_eq, hfl] at h1
    exact h1
  calc ∑ d ∈ S_Dl, g d
      ≤ ∑ _d ∈ S_Dl, M_w := Finset.sum_le_sum fun d hd => hg_le d (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    _ = (S_Dl.card : ℝ) * M_w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((S_Dl.image (m_of D)).card : ℝ) * M_w := by rw [Finset.card_image_of_injOn hinj]
    _ = ∑ _m ∈ S_Dl.image (m_of D), M_w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S_Dl.image (m_of D),
          if (mkLab D m).k ∣ n ∧ IsRough (mkLab D m).u (n / (mkLab D m).k) then (mkLab D m).w else 0 := by
        refine Finset.sum_le_sum fun m hm => ?_
        rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
        have hd_SD := (Finset.mem_filter.mp hd).1
        have hd_act := (Finset.mem_filter.mp hd_SD).1
        have hD_eq := (Finset.mem_filter.mp hd_SD).2
        have hok := hdiv_rough d hd_act
        rw [hD_eq] at hok
        rw [ite_eq_left hok, hlab_w]
    _ ≤ ∑ m ∈ goodM D l,
          if (mkLab D m).k ∣ n ∧ IsRough (mkLab D m).u (n / (mkLab D m).k) then (mkLab D m).w else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
          split_ifs
          · rw [hlab_w]; exact hMw
          · exact le_rfl

private lemma badCore_mass_aux {C_bin_thr C_bin M_w : ℝ} {P p q : ℕ} {D_set D_all : Finset ℕ}
    {lo_R hi_R : ℕ → ℝ} {goodM : ℕ → ℕ → Finset ℕ} {mkLab : ℕ → ℕ → SieveLabel}
    (hBin : ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → 1 ≤ A → A ≤ B → B ≤ 4 * A →
      C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) →
      ∑ m ∈ (Finset.Icc A B).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
        C_bin / Real.log (2 * u))
    (hCbin_pos : 0 < C_bin) (hP1 : 1 ≤ P) (hp : p.Prime) (hq : q.Prime)
    (hMw : 0 ≤ M_w) (hsubD : D_set ⊆ D_all)
    (hD_ge1 : ∀ D ∈ D_set, 1 ≤ D)
    (hlab_eq : ∀ D ∈ D_set, ∀ l m, m ∈ goodM D l →
      (mkLab D m).k = P * (p * q) * D * m ∧ (mkLab D m).u = (q : ℝ) ∧ (mkLab D m).w = M_w ∧
      m ∈ (unitLogBin l).filter (fun m : ℕ => IsRough (q : ℝ) m) ∧ 1 ≤ m)
    (hlo_bin : ∀ D ∈ D_set, C_bin_thr * (max (q : ℝ) 2) ^ 200 ≤ Real.exp (⌊Real.log (lo_R D)⌋₊ : ℝ))
    (hcard_bin : ∀ D ∈ D_set,
      ((Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊).card : ℝ) ≤ 12 * Real.log (2 * (q : ℝ))) :
    labelMass (flatMapFinset D_set fun D =>
      flatMapFinset (Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊) fun l =>
        labelsOfFinset (goodM D l) fun m => mkLab D m) ≤
    (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
      (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w *
      ∑ D ∈ D_all, sWeight D / (D : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
  rw [labelMass_flatMapFinset]
  have hpt : ∀ D ∈ D_set,
      labelMass (flatMapFinset (Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊) fun l =>
        labelsOfFinset (goodM D l) fun m => mkLab D m) ≤
      (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
        (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w * (sWeight D / (D : ℝ)) := by
    intro D hD
    have hD1 : 1 ≤ D := hD_ge1 D hD
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    rw [labelMass_flatMapFinset]
    have hstep1 :
        ∑ l ∈ Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊,
          labelMass (labelsOfFinset (goodM D l) fun m => mkLab D m) ≤
        ((sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (sWeight D / (D : ℝ)) *
          (M_w / Real.log (2 * (q : ℝ)))) *
          ∑ l ∈ Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊,
            ∑ m ∈ (unitLogBin l).filter (fun m : ℕ => IsRough (q : ℝ) m), sWeight m / (m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [labelMass_labelsOfFinset, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun m hm => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (hlab_eq D hD l m hm).2.2.2.1) fun m _ _ => by
          have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q
          have := sWeight_nonneg D; have := sWeight_nonneg m; positivity)
      obtain ⟨hk_eq, hu_eq, hw_eq, _, hm1⟩ := hlab_eq D hD l m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [hk_eq, hu_eq, hw_eq]
      have hs_mul : sWeight (P * (p * q) * D * m) ≤ sWeight P * sWeight p * sWeight q * sWeight D * sWeight m := by
        calc sWeight (P * (p * q) * D * m)
            ≤ sWeight (P * (p * q) * D) * sWeight m := sWeight_mul_le _ _
          _ ≤ (sWeight (P * (p * q)) * sWeight D) * sWeight m := mul_le_mul_of_nonneg_right (sWeight_mul_le _ _) (sWeight_nonneg m)
          _ ≤ ((sWeight P * sWeight (p * q)) * sWeight D) * sWeight m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sWeight_mul_le _ _) (sWeight_nonneg D)) (sWeight_nonneg m)
          _ ≤ ((sWeight P * (sWeight p * sWeight q)) * sWeight D) * sWeight m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sWeight_mul_le _ _) (sWeight_nonneg P)) (sWeight_nonneg D)) (sWeight_nonneg m)
          _ = sWeight P * sWeight p * sWeight q * sWeight D * sWeight m := by ring
      have hden_pos : 0 < ((P * (p * q) * D * m : ℕ) : ℝ) * Real.log (2 * (q : ℝ)) := by
        have : (0 : ℝ) < ((P * (p * q) * D * m : ℕ) : ℝ) := by
          push_cast; exact mul_pos (mul_pos (mul_pos hP_pos (mul_pos hp_pos hq_pos)) hD_pos) hm_pos
        exact mul_pos this hlog2q_pos
      calc M_w * sWeight (P * (p * q) * D * m) / (((P * (p * q) * D * m : ℕ) : ℝ) * Real.log (2 * (q : ℝ)))
          ≤ M_w * (sWeight P * sWeight p * sWeight q * sWeight D * sWeight m) /
              (((P * (p * q) * D * m : ℕ) : ℝ) * Real.log (2 * (q : ℝ))) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_mul hMw) hden_pos.le
        _ = (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (sWeight D / (D : ℝ)) *
              (M_w / Real.log (2 * (q : ℝ))) * (sWeight m / (m : ℝ)) := by
            push_cast
            field_simp [hP_pos.ne', hp_pos.ne', hq_pos.ne', hD_pos.ne', hm_pos.ne', hlog2q_pos.ne']
    have hbin_sum := sum_unitLogBin_rough_le hBin (by exact_mod_cast hq.one_le : (1 : ℝ) ≤ (q : ℝ))
      (l_hi := ⌊Real.log (hi_R D)⌋₊) (hlo_bin D hD) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hbin_sum
    have hsum_le : ∑ l ∈ Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊,
        ∑ m ∈ (unitLogBin l).filter (fun m : ℕ => IsRough (q : ℝ) m), sWeight m / (m : ℝ) ≤ 12 * C_bin := by
      calc _ ≤ (C_bin / Real.log (2 * (q : ℝ))) * ((Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊).card : ℝ) := hbin_sum
        _ ≤ (C_bin / Real.log (2 * (q : ℝ))) * (12 * Real.log (2 * (q : ℝ))) :=
            mul_le_mul_of_nonneg_left (hcard_bin D hD) (div_nonneg hCbin_pos.le hlog2q_pos.le)
        _ = 12 * C_bin := by field_simp [hlog2q_pos.ne']
    have hpre_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
        (sWeight D / (D : ℝ)) * (M_w / Real.log (2 * (q : ℝ))) := by
      have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q; have := sWeight_nonneg D
      positivity
    calc _ ≤ ((sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (sWeight D / (D : ℝ)) *
            (M_w / Real.log (2 * (q : ℝ)))) * (12 * C_bin) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hsum_le hpre_nn)
      _ = (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
            (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w * (sWeight D / (D : ℝ)) := by ring
  have hcoeff_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
      (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w := by
    have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q; positivity
  calc ∑ D ∈ D_set, labelMass (flatMapFinset (Finset.Icc ⌊Real.log (lo_R D)⌋₊ ⌊Real.log (hi_R D)⌋₊) fun l =>
          labelsOfFinset (goodM D l) fun m => mkLab D m)
      ≤ ∑ D ∈ D_set, (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w * (sWeight D / (D : ℝ)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ D ∈ D_all, (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w * (sWeight D / (D : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubD fun D _ _ =>
          mul_nonneg hcoeff_nn (div_nonneg (sWeight_nonneg D) (Nat.cast_nonneg D))
    _ = (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w * ∑ D ∈ D_all, sWeight D / (D : ℝ) :=
        (Finset.mul_sum _ _ _).symm

/-- **Generic Branch 2B (Bad-Core Marked-Divisor Block):**
For fixed `(P, e, p, q)`, interval `[a, b]`, cutoffs `s_lo ≤ t_hi` in `[c₁, c₂]` with
`(t_hi - s_lo) * L ≤ log p`, intermediate cutoff `Z_q = exp V_q ∈ [q, z]`, and any two-prime
kernel `F_pq` bounded by `M_w ≥ 0` and supported on `[-(t_hi - s_lo) L, log (p q)]`:
constructs a `List SieveLabel` with moduli `≤ X^(1/2 - σ/2)`, roughness `≤ z`, majorizing
`∑_{d ∣ w} |F_pq (s_lo L - log(e d))|` whenever `n = P (p q) w ∈ [a, b]` with `w = A * B`,
`A ∈ squarefreeOn S_q`, `X^(σ/5) < A`, `Squarefree w`, `IsRough q w`, with `labelMass` bounded by
the Rankin tail `∑_{D > X^(σ/20)} s(D) / D`! -/
lemma badCoreBlock {c₁ c₂ C_bin_thr C_bin : ℝ} {X a b P e p q : ℕ} {s_lo t_hi V_q M_w : ℝ}
    (hs : BulkSetup c₁ c₂ C_bin_thr X)
    (hBin : ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → 1 ≤ A → A ≤ B → B ≤ 4 * A →
      C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) →
      ∑ m ∈ (Finset.Icc A B).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
        C_bin / Real.log (2 * u))
    (hCbin_pos : 0 < C_bin)
    (hab : IsBulkInterval X a b)
    (hP1 : 1 ≤ P) (hP_le : (P : ℝ) ≤ Real.log (X : ℝ) ^ 100)
    (he1 : 1 ≤ e) (heP : e ≤ P)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqz : (q : ℝ) ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 2000))
    (hs_lo : c₁ ≤ s_lo) (hst : s_lo ≤ t_hi) (ht_hi : t_hi ≤ c₂)
    (hH_le : (t_hi - s_lo) * Real.log (X : ℝ) ≤ Real.log (p : ℝ))
    (hVq_lo : Real.log (q : ℝ) ≤ V_q)
    (hVq_hi : V_q ≤ (min (c₁ - 1 / 2) (1 - c₂) / 2000) * Real.log (X : ℝ))
    (hMw : 0 ≤ M_w)
    (F_pq : ℝ → ℝ)
    (hF_le : ∀ u : ℝ, |F_pq u| ≤ M_w)
    (hF_supp : ∀ u : ℝ, u < -((t_hi - s_lo) * Real.log (X : ℝ)) ∨ Real.log ((p * q : ℕ) : ℝ) < u → F_pq u = 0) :
    let σ := min (c₁ - 1 / 2) (1 - c₂)
    let δ := σ / 2000
    let z := (X : ℝ) ^ δ
    let Z_q := Real.exp V_q
    let S_q := (Finset.Ioc q ⌊Z_q⌋₊).filter Nat.Prime
    ∃ L_blk : List SieveLabel,
      (∀ ℓ ∈ L_blk, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
      (∀ n ∈ Finset.Icc a b, ∀ w A : ℕ,
        Squarefree w → IsRough (q : ℝ) w →
        A ∣ w → A ∈ squarefreeOn S_q → (X : ℝ) ^ (σ / 5) < (A : ℝ) →
        n = P * (p * q) * w →
        ∑ d ∈ w.divisors, |F_pq (s_lo * Real.log (X : ℝ) - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels L_blk n) ∧
      labelMass L_blk ≤
        (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (24 * C_bin / Real.log (2 * (q : ℝ))) * M_w *
          ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => (X : ℝ) ^ (σ / 20) < (D : ℝ)), sWeight D / (D : ℝ) := by
  intro σ δ z Z_q S_q
  set L := Real.log (X : ℝ)
  have hσ_pos : 0 < σ := hs.σ_pos
  have hσ_le : σ ≤ 1 / 4 := hs.σ_le_quarter
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hL_ge200 : 200 ≤ L := hs.L_ge200
  have hL_pos : 0 < L := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hpq_pos : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
  have hZq_ge_q : (q : ℝ) ≤ Z_q := by
    have := Real.exp_le_exp.mpr hVq_lo; rwa [Real.exp_log hq_pos] at this
  have hZq_le_z : Z_q ≤ z := by
    dsimp only [Z_q, z]; rw [Real.rpow_def_of_pos hXpos]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hVq_hi)
  have hSq_prime : ∀ r ∈ S_q, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) hab.1
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast hab.2.1)
  have ha1 : 1 ≤ a := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by
      have hX_big : 8 * L ^ 10 ≤ (X : ℝ) := by
        have h10 : L ^ 10 ≤ (X : ℝ) ^ (σ / 100) :=
          (pow_le_pow_right₀ (by linarith) (by norm_num : 10 ≤ 100)).trans hs.hL100
        have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (σ / 100) := (by linarith [hs.hCthr] : (8 : ℝ) ≤ 100 * C_bin_thr).trans hs.hCbin
        calc 8 * L ^ 10 ≤ (X : ℝ) ^ (σ / 100) * (X : ℝ) ^ (σ / 100) := mul_le_mul h8 h10 (by positivity) (by positivity)
          _ = (X : ℝ) ^ (σ / 50) := by rw [← Real.rpow_add hXpos]; congr 1; ring
          _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          _ = (X : ℝ) := Real.rpow_one _
      exact ((one_le_div (by positivity)).mpr hX_big).trans hab.1
    exact_mod_cast h1
  let T : ℝ := (X : ℝ) ^ (σ / 20)
  have hT_ge1 : 1 ≤ T := Real.one_le_rpow hX1 (by positivity)
  let D_set : Finset ℕ := (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ) ∧ (D : ℝ) ≤ T * Z_q)
  let mLo : ℝ := (e : ℝ) * (a : ℝ) / ((P : ℝ) * ((p * q : ℕ) : ℝ) * (X : ℝ) ^ t_hi)
  let mHi : ℝ := (e : ℝ) * (b : ℝ) / ((P : ℝ) * (X : ℝ) ^ s_lo)
  have hmLo_pos : 0 < mLo := by dsimp only [mLo]; positivity
  have hmHi_pos : 0 < mHi := by dsimp only [mHi]; positivity
  have hmLo_le_Hi : mLo ≤ mHi := by
    dsimp only [mLo, mHi]
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.2.1
    have h1 : (X : ℝ) ^ s_lo ≤ (X : ℝ) ^ t_hi := Real.rpow_le_rpow_of_exponent_le hX1 hst
    have hpq1 : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hp.one_le hq.one_le
    have hden : (P : ℝ) * (X : ℝ) ^ s_lo ≤ (P : ℝ) * ((p * q : ℕ) : ℝ) * (X : ℝ) ^ t_hi := by
      calc (P : ℝ) * (X : ℝ) ^ s_lo = (P : ℝ) * 1 * (X : ℝ) ^ s_lo := by ring
        _ ≤ (P : ℝ) * ((p * q : ℕ) : ℝ) * (X : ℝ) ^ t_hi := by gcongr
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hab' he_pos.le) (by positivity) hden
  let mkLab (D m : ℕ) : SieveLabel :=
    { k := max 1 (P * (p * q) * D * m)
      u := (q : ℝ)
      w := M_w
      hk := le_max_left _ _
      hu := by exact_mod_cast hq.one_le
      hw := hMw }
  let goodM1 (l : ℕ) : Finset ℕ :=
    (unitLogBin l).filter (fun m : ℕ => IsRough (q : ℝ) m ∧ 1 ≤ m ∧ (m : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ))
  let goodM2 (D l : ℕ) : Finset ℕ :=
    (unitLogBin l).filter (fun m' : ℕ => IsRough (q : ℝ) m' ∧ 1 ≤ m' ∧ ((D * m' : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ))
  let L₁ : List SieveLabel :=
    flatMapFinset D_set fun D =>
      flatMapFinset (Finset.Icc ⌊Real.log mLo⌋₊ ⌊Real.log mHi⌋₊) fun l =>
        labelsOfFinset (goodM1 l) fun m => mkLab D m
  let L₂ : List SieveLabel :=
    flatMapFinset D_set fun D =>
      flatMapFinset (Finset.Icc ⌊Real.log (mLo / (D : ℝ))⌋₊ ⌊Real.log (mHi / (D : ℝ))⌋₊) fun l =>
        labelsOfFinset (goodM2 D l) fun m' => mkLab D m'
  let L_blk := L₁ ++ L₂
  have hmLo_div_ge : ∀ D : ℝ, 1 ≤ D → D ≤ T * Z_q → 3 * C_bin_thr * z ^ 200 ≤ mLo / D := by
    intro D hD1 hD_le
    have hD_pos : 0 < D := by linarith
    have hpz : (p : ℝ) ≤ z := (by exact_mod_cast hpq.le : (p : ℝ) ≤ (q : ℝ)).trans hqz
    have hXt_le : (X : ℝ) ^ t_hi ≤ (X : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right (c₁ - 1 / 2) (1 - c₂)])
    have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
    have hD_le' : D ≤ (X : ℝ) ^ (σ / 20) * z := hD_le.trans (mul_le_mul_of_nonneg_left hZq_le_z (by positivity))
    have hden_le : (P : ℝ) * ((p * q : ℕ) : ℝ) * (X : ℝ) ^ t_hi * D ≤
        L ^ 100 * z ^ 3 * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ) := by
      push_cast
      calc (P : ℝ) * ((p : ℝ) * (q : ℝ)) * (X : ℝ) ^ t_hi * D
          ≤ L ^ 100 * (z * z) * (X : ℝ) ^ (1 - σ) * ((X : ℝ) ^ (σ / 20) * z) := by gcongr
        _ = L ^ 100 * z ^ 3 * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ) := by ring
    have h1 : (X : ℝ) / (8 * L ^ 110 * z ^ 3 * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ)) ≤ mLo / D := by
      dsimp only [mLo]; rw [div_div]
      calc (X : ℝ) / (8 * L ^ 110 * z ^ 3 * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ))
          = (1 * ((X : ℝ) / (8 * L ^ 10))) / (L ^ 100 * z ^ 3 * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ)) := by
              field_simp [hL_pos.ne']
        _ ≤ ((e : ℝ) * (a : ℝ)) / ((P : ℝ) * ((p * q : ℕ) : ℝ) * (X : ℝ) ^ t_hi * D) :=
              div_le_div₀ (by positivity) (mul_le_mul he1R hab.1 (by positivity) (by positivity))
                (by positivity) hden_le
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    have h24C : 24 * C_bin_thr ≤ (X : ℝ) ^ (σ / 100) := (by linarith [hs.hCthr] : 24 * C_bin_thr ≤ 100 * C_bin_thr).trans hs.hCbin
    have hz_pow : z ^ 200 * z ^ 3 = (X : ℝ) ^ (203 * δ) := by
      dsimp only [z]; rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
    calc 3 * C_bin_thr * z ^ 200 * (8 * L ^ 110 * z ^ 3 * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ))
        = (24 * C_bin_thr) * L ^ 110 * (z ^ 200 * z ^ 3) * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ) := by ring
      _ ≤ (X : ℝ) ^ (σ / 100) * (X : ℝ) ^ (σ / 50) * (X : ℝ) ^ (203 * δ) * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ (1 - σ) := by
          rw [hz_pow]; have := hs.hL110; gcongr
      _ = (X : ℝ) ^ (σ / 100 + σ / 50 + 203 * δ + σ / 20 + (1 - σ)) := by
          simp only [← Real.rpow_add hXpos]
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
      _ = (X : ℝ) := Real.rpow_one _
  have hbin_count : ∀ D : ℝ, 1 ≤ D → D ≤ T * Z_q →
      ((Finset.Icc ⌊Real.log (mLo / D)⌋₊ ⌊Real.log (mHi / D)⌋₊).card : ℝ) ≤ 12 * Real.log (2 * (q : ℝ)) := by
    intro D hD1 hD_le
    have hD_pos : 0 < D := by linarith
    have hmLo_gt1 : 1 ≤ mLo / D := by
      have h1 := hmLo_div_ge D hD1 hD_le
      have hz1 : (1 : ℝ) ≤ z ^ 200 := one_le_pow₀ (by linarith [hs.z_ge16])
      nlinarith [hs.hCthr]
    have hlog_lo_nn : 0 ≤ Real.log (mLo / D) := Real.log_nonneg hmLo_gt1
    have hlog_ge : Real.log (mLo / D) ≤ Real.log (mHi / D) :=
      Real.log_le_log (by linarith) (div_le_div_of_nonneg_right hmLo_le_Hi hD_pos.le)
    have hratio : (mHi / D) / (mLo / D) ≤ 8 * (q : ℝ) ^ 3 := by
      have hX_diff : (X : ℝ) ^ (t_hi - s_lo) ≤ (p : ℝ) := by
        rw [Real.rpow_def_of_pos hXpos]
        have h1 := Real.exp_le_exp.mpr hH_le
        rw [Real.exp_log hp_pos] at h1
        rwa [mul_comm]
      have hba : (b : ℝ) / (a : ℝ) ≤ 8 := (div_le_iff₀ ha_pos).mpr hab.2.2.1
      have hp_le_q : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq.le
      calc (mHi / D) / (mLo / D)
          = mHi / mLo := by field_simp [hD_pos.ne']
        _ = ((b : ℝ) / (a : ℝ)) * ((p : ℝ) * (q : ℝ)) * ((X : ℝ) ^ t_hi / (X : ℝ) ^ s_lo) := by
            dsimp only [mHi, mLo]; push_cast
            field_simp [ha_pos.ne', hP_pos.ne', he_pos.ne', hp_pos.ne', hq_pos.ne',
              (Real.rpow_pos_of_pos hXpos s_lo).ne', (Real.rpow_pos_of_pos hXpos t_hi).ne']
        _ = ((b : ℝ) / (a : ℝ)) * ((p : ℝ) * (q : ℝ)) * (X : ℝ) ^ (t_hi - s_lo) := by
            rw [← Real.rpow_sub hXpos]
        _ ≤ 8 * ((q : ℝ) * (q : ℝ)) * (q : ℝ) := by
            have hX_le_q : (X : ℝ) ^ (t_hi - s_lo) ≤ (q : ℝ) := hX_diff.trans hp_le_q
            gcongr
        _ = 8 * (q : ℝ) ^ 3 := by ring
    have hlog_diff : Real.log (mHi / D) - Real.log (mLo / D) ≤ 6 * Real.log (q : ℝ) := by
      have hmLoD_pos : 0 < mLo / D := div_pos hmLo_pos hD_pos
      have hmHiD_pos : 0 < mHi / D := div_pos hmHi_pos hD_pos
      have h1 : Real.log ((mHi / D) / (mLo / D)) ≤ Real.log (8 * (q : ℝ) ^ 3) :=
        Real.log_le_log (div_pos hmHiD_pos hmLoD_pos) hratio
      rw [Real.log_div hmHiD_pos.ne' hmLoD_pos.ne', Real.log_mul (by norm_num) (pow_pos hq_pos 3).ne', Real.log_pow] at h1
      have hlog8 : Real.log 8 ≤ 3 * Real.log (q : ℝ) := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h8, Real.log_pow]; push_cast
        have := Real.log_le_log two_pos (by exact_mod_cast hq.two_le : (2 : ℝ) ≤ (q : ℝ))
        linarith
      push_cast at h1; linarith
    have hcard_le : ((Finset.Icc ⌊Real.log (mLo / D)⌋₊ ⌊Real.log (mHi / D)⌋₊).card : ℝ) ≤
        Real.log (mHi / D) - Real.log (mLo / D) + 2 := by
      rw [Nat.card_Icc]
      have hle : ⌊Real.log (mLo / D)⌋₊ ≤ ⌊Real.log (mHi / D)⌋₊ := Nat.floor_le_floor hlog_ge
      have hsub : (⌊Real.log (mHi / D)⌋₊ + 1 - ⌊Real.log (mLo / D)⌋₊ : ℕ) =
          (⌊Real.log (mHi / D)⌋₊ - ⌊Real.log (mLo / D)⌋₊) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
      have h1 : (⌊Real.log (mHi / D)⌋₊ : ℝ) ≤ Real.log (mHi / D) := Nat.floor_le (hlog_lo_nn.trans hlog_ge)
      have h2 : Real.log (mLo / D) - 1 < (⌊Real.log (mLo / D)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.log (mLo / D))]
      linarith
    have hlog2q : Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ)) :=
      Real.log_le_log hq_pos (by linarith)
    have h2_le : 2 ≤ 6 * Real.log (2 * (q : ℝ)) := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have h4 : (4 : ℝ) ≤ 2 * (q : ℝ) := by linarith
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
      have := Real.log_le_log (by norm_num) h4; linarith
    linarith
  refine ⟨L_blk, ?_, ?_, ?_⟩
  · -- Part 1: Modulus `≤ X^(1/2 - σ/2)` and roughness `≤ z`!
    intro ℓ hℓ
    have hmod_le : ∀ D m : ℕ, D ∈ D_set → 1 ≤ m →
        ((D * m : ℕ) : ℝ) ≤ T * Z_q * (4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) →
        ((mkLab D m).k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ (mkLab D m).u ≤ z := by
      intro D m hD hm1 hDm_le
      have hD_sq := (Finset.mem_filter.mp hD).1
      have hD1 : 1 ≤ D := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp hD_sq).1
      have hpq1 : 1 ≤ p * q := Nat.mul_le_mul hp.one_le hq.one_le
      have hprod_ge1 : 1 ≤ P * (p * q) * D * m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP1 hpq1) hD1) hm1
      refine ⟨?_, hqz⟩
      dsimp only [mkLab]; rw [max_eq_right hprod_ge1]
      have hpz : (p : ℝ) ≤ z := (by exact_mod_cast hpq.le : (p : ℝ) ≤ (q : ℝ)).trans hqz
      have h4 : (4 : ℝ) ≤ (X : ℝ) ^ (σ / 100) := (by linarith [hs.hCthr] : (4 : ℝ) ≤ 100 * C_bin_thr).trans hs.hCbin
      have hDm_le' : (D : ℝ) * (m : ℝ) ≤ 4 * (X : ℝ) ^ (σ / 20) * z * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
        have h1 : (D : ℝ) * (m : ℝ) ≤ T * Z_q * (4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by exact_mod_cast hDm_le
        calc (D : ℝ) * (m : ℝ) ≤ T * z * (4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) :=
              h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZq_le_z (by positivity)) (by positivity))
          _ = 4 * (X : ℝ) ^ (σ / 20) * z * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := by dsimp only [T]; ring
      calc ((P * (p * q) * D * m : ℕ) : ℝ)
          = (P : ℝ) * (p : ℝ) * (q : ℝ) * ((D : ℝ) * (m : ℝ)) := by push_cast; ring
        _ ≤ (X : ℝ) ^ (σ / 100) * z * z * (4 * (X : ℝ) ^ (σ / 20) * z * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by
            have hP' : (P : ℝ) ≤ (X : ℝ) ^ (σ / 100) := hP_le.trans hs.hL100; gcongr
        _ = 4 * ((X : ℝ) ^ (σ / 100) * (X : ℝ) ^ δ * (X : ℝ) ^ δ * (X : ℝ) ^ δ * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) := by ring
        _ ≤ (X : ℝ) ^ (σ / 100) * ((X : ℝ) ^ (σ / 100) * (X : ℝ) ^ δ * (X : ℝ) ^ δ * (X : ℝ) ^ δ * (X : ℝ) ^ (σ / 20) * (X : ℝ) ^ ((1 : ℝ) / 2 - σ)) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (X : ℝ) ^ (σ / 100 + σ / 100 + δ + δ + δ + σ / 20 + ((1 : ℝ) / 2 - σ)) := by
            simp only [← Real.rpow_add hXpos]; congr 1; ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
    rcases List.mem_append.mp hℓ with h1 | h2
    · rw [mem_flatMapFinset] at h1; rcases h1 with ⟨D, hD, h1⟩
      rw [mem_flatMapFinset] at h1; rcases h1 with ⟨l, _, h1⟩
      rw [mem_labelsOfFinset] at h1; rcases h1 with ⟨m, hm, rfl⟩
      have hD_le := (Finset.mem_filter.mp hD).2.2
      have hm1 := (Finset.mem_filter.mp hm).2.2.1
      have hm_le := (Finset.mem_filter.mp hm).2.2.2
      refine hmod_le D m hD hm1 ?_
      push_cast; exact mul_le_mul hD_le hm_le (Nat.cast_nonneg m) (by positivity)
    · rw [mem_flatMapFinset] at h2; rcases h2 with ⟨D, hD, h2⟩
      rw [mem_flatMapFinset] at h2; rcases h2 with ⟨l, _, h2⟩
      rw [mem_labelsOfFinset] at h2; rcases h2 with ⟨m', hm', rfl⟩
      have hm'1 := (Finset.mem_filter.mp hm').2.2.1
      have hDm'_le := (Finset.mem_filter.mp hm').2.2.2
      refine hmod_le D m' hD hm'1 ?_
      have hTZ : 1 ≤ T * Z_q := one_le_mul_of_one_le_of_one_le hT_ge1 ((by exact_mod_cast hq.one_le : (1 : ℝ) ≤ (q : ℝ)).trans hZq_ge_q)
      exact hDm'_le.trans (le_mul_of_one_le_left (by positivity) hTZ)
  · -- Part 2: Majorization on `n = P (p q) w ∈ [a, b]` with `A ∣ w`, `A > X^(σ/5)`!
    intro n hnI w A hw_sq hw_rough hAw hA_sq hA_gt hn_eq
    have hw0 : w ≠ 0 := hw_sq.ne_zero
    have hpq1 : 1 ≤ p * q := Nat.mul_le_mul hp.one_le hq.one_le
    let predD (d : ℕ) : Prop :=
      -((t_hi - s_lo) * L) ≤ s_lo * L - Real.log ((e * d : ℕ) : ℝ) ∧
      s_lo * L - Real.log ((e * d : ℕ) : ℝ) ≤ Real.log ((p * q : ℕ) : ℝ)
    let activeD : Finset ℕ := w.divisors.filter predD
    have hact_eq : ∑ d ∈ w.divisors, |F_pq (s_lo * L - Real.log ((e * d : ℕ) : ℝ))| =
        ∑ d ∈ activeD, |F_pq (s_lo * L - Real.log ((e * d : ℕ) : ℝ))| := by
      rw [← Finset.sum_filter_add_sum_filter_not w.divisors predD]
      have hzero : ∑ d ∈ w.divisors.filter (fun d : ℕ => ¬ predD d),
          |F_pq (s_lo * L - Real.log ((e * d : ℕ) : ℝ))| = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hnot : ¬ predD d := (Finset.mem_filter.mp hd).2
        dsimp only [predD] at hnot
        rw [not_and_or, not_le, not_le] at hnot
        rw [hF_supp _ hnot, abs_zero]
      rw [hzero, add_zero]
    rw [hact_eq, evalLabels_append]
    let act1 : Finset ℕ := activeD.filter (fun d : ℕ => T < (Nat.gcd A d : ℝ))
    let act2 : Finset ℕ := activeD.filter (fun d : ℕ => ¬ T < (Nat.gcd A d : ℝ))
    rw [← Finset.sum_filter_add_sum_filter_not activeD (fun d : ℕ => T < (Nat.gcd A d : ℝ))]
    have hm_active : ∀ d ∈ activeD,
        mLo ≤ ((w / d : ℕ) : ℝ) ∧ ((w / d : ℕ) : ℝ) ≤ mHi ∧ ((w / d : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdw, hu_lo, hu_hi⟩
      have hd_dvd : d ∣ w := Nat.dvd_of_mem_divisors hdw
      have hdm : d * (w / d) = w := Nat.mul_div_cancel' hd_dvd
      have hm1 : 1 ≤ w / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd_dvd) (Nat.pos_of_mem_divisors hdw)
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hdw).ne'
      have hn_mul : n = P * (p * q) * (w / d) * d := by
        calc n = P * (p * q) * w := hn_eq
          _ = P * (p * q) * (d * (w / d)) := by rw [hdm]
          _ = P * (p * q) * (w / d) * d := by ring
      have hn_div : n / (P * (p * q) * (w / d)) = d := by
        rw [hn_mul, Nat.mul_div_right _ (by positivity)]
      have hn_eq' : n = P * (p * q) * (w / d) * (n / (P * (p * q) * (w / d))) := by
        rw [hn_div]; exact hn_mul
      rw [← hn_div] at hu_lo hu_hi hd0
      obtain ⟨h1, h2⟩ := m_bounds_of_u_mem hs.X_ge1 hnI ha1 hP1 he1 heP hpq1 hm1 hn_eq' hd0 hu_lo hu_hi
      have h3 : ((w / d : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := by
        have heP_le : (e : ℝ) / (P : ℝ) ≤ 1 := (div_le_one hP_pos).mpr (by exact_mod_cast heP)
        have hXs : (X : ℝ) ^ ((1 : ℝ) / 2 + σ) ≤ (X : ℝ) ^ s_lo :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left (c₁ - 1 / 2) (1 - c₂)])
        have hdiv_le : (b : ℝ) / (X : ℝ) ^ s_lo ≤ (2 * (X : ℝ)) / (X : ℝ) ^ ((1 : ℝ) / 2 + σ) :=
          div_le_div₀ (by linarith) hab.2.2.2 (Real.rpow_pos_of_pos hXpos _) hXs
        calc ((w / d : ℕ) : ℝ) ≤ (e : ℝ) * (b : ℝ) / ((P : ℝ) * (X : ℝ) ^ s_lo) := h2
          _ = ((e : ℝ) / (P : ℝ)) * ((b : ℝ) / (X : ℝ) ^ s_lo) := by ring
          _ ≤ 1 * ((2 * (X : ℝ)) / (X : ℝ) ^ ((1 : ℝ) / 2 + σ)) :=
              mul_le_mul heP_le hdiv_le (div_nonneg hb_pos.le (Real.rpow_pos_of_pos hXpos _).le) zero_le_one
          _ = 2 * ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 2 + σ)) := by rw [one_mul, Real.rpow_one]; ring
          _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) := by rw [← Real.rpow_sub hXpos]; congr 2; ring
          _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - σ) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hXpos _).le
      exact ⟨h1, h2, h3⟩
    have hZ_primes : ∀ r ∈ S_q, (r : ℝ) ≤ Z_q := fun r hr =>
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2 : (r : ℝ) ≤ (⌊Z_q⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.exp_pos _).le)
    refine add_le_add ?_ ?_
    · -- Case 1 (`act1`: `T < gcd A d`) via `badCore_cover_aux`!
      have hchoose1 : ∀ d ∈ act1, ∃ D ∈ D_set, D ∣ d := by
        intro d hd
        have hgt : T < (Nat.gcd A d : ℝ) := (Finset.mem_filter.mp hd).2
        have hA_info := (mem_squarefreeOn_iff hSq_prime).mp hA_sq
        have hgcd_mem : Nat.gcd A d ∈ squarefreeOn S_q := by
          rw [mem_squarefreeOn_iff hSq_prime]
          have hdvd := Nat.gcd_dvd_left A d
          have hsq := hA_info.2.1.squarefree_of_dvd hdvd
          exact ⟨hsq.ne_zero, hsq, fun r hr hrg => hA_info.2.2 r hr (hrg.trans hdvd)⟩
        obtain ⟨D, hDg, hD_sq, hDT, hDZ⟩ := exists_marked_divisor hSq_prime hT_ge1 hZ_primes hgcd_mem hgt
        exact ⟨D, Finset.mem_filter.mpr ⟨hD_sq, hDT, hDZ⟩, hDg.trans (Nat.gcd_dvd_right A d)⟩
      let D1 (d : ℕ) : ℕ := if h : d ∈ act1 then (hchoose1 d h).choose else 1
      have hD1_spec : ∀ d (hd : d ∈ act1), D1 d ∈ D_set ∧ D1 d ∣ d := fun d hd => by
        simp only [D1, hd, ↓reduceDIte]; exact (hchoose1 d hd).choose_spec
      refine badCore_cover_aux (D_of := D1) (m_of := fun _ d => w / d)
        (lo_R := fun _ => mLo) (hi_R := fun _ => mHi) (goodM := fun _ l => goodM1 l) (mkLab := mkLab)
        hMw (fun _ _ => rfl) (fun d _ => hF_le _) (fun d hd => (hD1_spec d hd).1) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨h1, h2, _⟩ := hm_active d (Finset.mem_filter.mp hd).1
        exact Finset.mem_Icc.mpr ⟨Nat.floor_le_floor (Real.log_le_log hmLo_pos h1),
          Nat.floor_le_floor (Real.log_le_log (lt_of_lt_of_le hmLo_pos h1) h2)⟩
      · intro d hd
        have hdA := (Finset.mem_filter.mp hd).1
        have hdw := (Finset.mem_filter.mp hdA).1
        have hm1 : 1 ≤ w / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) (Nat.dvd_of_mem_divisors hdw)) (Nat.pos_of_mem_divisors hdw)
        obtain ⟨_, _, h3⟩ := hm_active d hdA
        exact Finset.mem_filter.mpr ⟨mem_unitLogBin_floor_log hm1,
          isRough_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hdw)) hw_rough, hm1, h3⟩
      · intro _ _ d₁ h1 d₂ h2 heq
        have hd1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
        have hd2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
        have hpos1 : 0 < w / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd1) (Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hw0))
        dsimp only at heq
        have : d₁ * (w / d₁) = d₂ * (w / d₁) := by
          calc d₁ * (w / d₁) = w := Nat.mul_div_cancel' hd1
            _ = d₂ * (w / d₂) := (Nat.mul_div_cancel' hd2).symm
            _ = d₂ * (w / d₁) := by rw [heq]
        exact mul_right_cancel₀ hpos1.ne' this
      · intro d hd
        obtain ⟨hD_mem, hDd⟩ := hD1_spec d hd
        have hD1_ge : 1 ≤ D1 d := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp (Finset.mem_filter.mp hD_mem).1).1
        have hdw := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        have hd_dvd := Nat.dvd_of_mem_divisors hdw
        have hdm : d * (w / d) = w := Nat.mul_div_cancel' hd_dvd
        have hm1 : 1 ≤ w / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd_dvd) (Nat.pos_of_mem_divisors hdw)
        have hprod_ge1 : 1 ≤ P * (p * q) * D1 d * (w / d) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP1 hpq1) hD1_ge) hm1
        obtain ⟨d', hd_eq⟩ := hDd
        have h_dm : d * (w / d) = D1 d * d' * (w / d) := congrArg (· * (w / d)) hd_eq
        have hn_fac : n = P * (p * q) * D1 d * (w / d) * d' := by
          calc n = P * (p * q) * w := hn_eq
            _ = P * (p * q) * (d * (w / d)) := by rw [hdm]
            _ = P * (p * q) * (D1 d * d' * (w / d)) := by rw [h_dm]
            _ = P * (p * q) * D1 d * (w / d) * d' := by ring
        dsimp only [mkLab]; rw [max_eq_right hprod_ge1]
        refine ⟨⟨d', hn_fac⟩, ?_⟩
        rw [hn_fac, Nat.mul_div_right _ (by omega)]
        exact isRough_of_dvd ((show d' ∣ d from ⟨D1 d, hd_eq.trans (mul_comm _ _)⟩).trans hd_dvd) hw_rough
    · -- Case 2 (`act2`: `gcd A d ≤ T`, so `T < gcd A (w / d)`) via `badCore_cover_aux`!
      have hchoose2 : ∀ d ∈ act2, ∃ D ∈ D_set, D ∣ (w / d) := by
        intro d hd
        have hleT : (Nat.gcd A d : ℝ) ≤ T := not_lt.mp (Finset.mem_filter.mp hd).2
        have hdw : d ∈ w.divisors := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        have hd_dvd : d ∣ w := Nat.dvd_of_mem_divisors hdw
        have hdm : d * (w / d) = w := Nat.mul_div_cancel' hd_dvd
        have hA_info := (mem_squarefreeOn_iff hSq_prime).mp hA_sq
        have hsq_dm : Squarefree (d * (w / d)) := by rw [hdm]; exact hw_sq
        have hcop_dm : Nat.Coprime d (w / d) := Nat.coprime_of_squarefree_mul hsq_dm
        have hA_prod : A = Nat.gcd A d * Nat.gcd A (w / d) := by
          refine Nat.dvd_antisymm ?_ ?_
          · have hAw' : A ∣ d * (w / d) := hdm.symm ▸ hAw
            obtain ⟨a₁, a₂, ha1_d, ha2_m, rfl⟩ := Nat.dvd_mul.mp hAw'
            exact mul_dvd_mul (Nat.dvd_gcd ⟨a₂, rfl⟩ ha1_d) (Nat.dvd_gcd ⟨a₁, mul_comm a₁ a₂⟩ ha2_m)
          · have hcop_g : Nat.Coprime (Nat.gcd A d) (Nat.gcd A (w / d)) :=
              (hcop_dm.coprime_dvd_left (Nat.gcd_dvd_right A d)).coprime_dvd_right (Nat.gcd_dvd_right A (w / d))
            exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left A d) (Nat.gcd_dvd_left A (w / d))
        have hgtT : T < (Nat.gcd A (w / d) : ℝ) := by
          have hT4 : T ^ 4 = (X : ℝ) ^ (σ / 5) := by
            dsimp only [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
          have hT2_le_T4 : T * T ≤ T ^ 4 := by
            have hT2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT_ge1 (by norm_num)
            linarith [sq T]
          have hAR : (A : ℝ) = (Nat.gcd A d : ℝ) * (Nat.gcd A (w / d) : ℝ) := by exact_mod_cast hA_prod
          by_contra hle
          push Not at hle
          have hmul : (A : ℝ) ≤ T * T := by
            rw [hAR]; exact mul_le_mul hleT hle (Nat.cast_nonneg _) (by linarith)
          linarith
        have hgcd_mem : Nat.gcd A (w / d) ∈ squarefreeOn S_q := by
          rw [mem_squarefreeOn_iff hSq_prime]
          have hdvd := Nat.gcd_dvd_left A (w / d)
          have hsq := hA_info.2.1.squarefree_of_dvd hdvd
          exact ⟨hsq.ne_zero, hsq, fun r hr hrg => hA_info.2.2 r hr (hrg.trans hdvd)⟩
        obtain ⟨D, hDg, hD_sq, hDT, hDZ⟩ := exists_marked_divisor hSq_prime hT_ge1 hZ_primes hgcd_mem hgtT
        exact ⟨D, Finset.mem_filter.mpr ⟨hD_sq, hDT, hDZ⟩, hDg.trans (Nat.gcd_dvd_right A (w / d))⟩
      let D2 (d : ℕ) : ℕ := if h : d ∈ act2 then (hchoose2 d h).choose else 1
      have hD2_spec : ∀ d (hd : d ∈ act2), D2 d ∈ D_set ∧ D2 d ∣ (w / d) := fun d hd => by
        simp only [D2, hd, ↓reduceDIte]; exact (hchoose2 d hd).choose_spec
      refine badCore_cover_aux (D_of := D2) (m_of := fun D d => (w / d) / D)
        (lo_R := fun D => mLo / (D : ℝ)) (hi_R := fun D => mHi / (D : ℝ)) (goodM := goodM2) (mkLab := mkLab)
        hMw (fun _ _ => rfl) (fun d _ => hF_le _) (fun d hd => (hD2_spec d hd).1) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hD_mem, hD_dvd⟩ := hD2_spec d hd
        have hD1_ge : 1 ≤ D2 d := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp (Finset.mem_filter.mp hD_mem).1).1
        have hD_pos : (0 : ℝ) < (D2 d : ℝ) := by exact_mod_cast (by omega : 0 < D2 d)
        obtain ⟨h1, h2, _⟩ := hm_active d (Finset.mem_filter.mp hd).1
        have hm'_eq : (((w / d) / D2 d : ℕ) : ℝ) = ((w / d : ℕ) : ℝ) / (D2 d : ℝ) := by
          have hmulR : (D2 d : ℝ) * (((w / d) / D2 d : ℕ) : ℝ) = ((w / d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hD_dvd
          rw [eq_div_iff hD_pos.ne', mul_comm]; exact hmulR
        have hlo' : mLo / (D2 d : ℝ) ≤ (((w / d) / D2 d : ℕ) : ℝ) := by rw [hm'_eq]; exact div_le_div_of_nonneg_right h1 hD_pos.le
        have hhi' : (((w / d) / D2 d : ℕ) : ℝ) ≤ mHi / (D2 d : ℝ) := by rw [hm'_eq]; exact div_le_div_of_nonneg_right h2 hD_pos.le
        exact Finset.mem_Icc.mpr ⟨Nat.floor_le_floor (Real.log_le_log (div_pos hmLo_pos hD_pos) hlo'),
          Nat.floor_le_floor (Real.log_le_log (lt_of_lt_of_le (div_pos hmLo_pos hD_pos) hlo') hhi')⟩
      · intro d hd
        obtain ⟨hD_mem, hD_dvd⟩ := hD2_spec d hd
        have hD1_ge : 1 ≤ D2 d := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp (Finset.mem_filter.mp hD_mem).1).1
        have hdA := (Finset.mem_filter.mp hd).1
        have hdw := (Finset.mem_filter.mp hdA).1
        have hd_dvd := Nat.dvd_of_mem_divisors hdw
        have hm1 : 1 ≤ w / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd_dvd) (Nat.pos_of_mem_divisors hdw)
        have hm'1 : 1 ≤ (w / d) / D2 d := Nat.div_pos (Nat.le_of_dvd (by omega) hD_dvd) hD1_ge
        obtain ⟨_, _, h3⟩ := hm_active d hdA
        refine Finset.mem_filter.mpr ⟨mem_unitLogBin_floor_log hm'1,
          isRough_of_dvd ((Nat.div_dvd_of_dvd hD_dvd).trans (Nat.div_dvd_of_dvd hd_dvd)) hw_rough, hm'1, ?_⟩
        rw [Nat.mul_div_cancel' hD_dvd]; exact h3
      · intro D _ d₁ h1 d₂ h2 heq
        have hd1_act2 := (Finset.mem_filter.mp h1).1
        have hd2_act2 := (Finset.mem_filter.mp h2).1
        have hD1' : D ∣ (w / d₁) := (Finset.mem_filter.mp h1).2 ▸ (hD2_spec d₁ hd1_act2).2
        have hD2' : D ∣ (w / d₂) := (Finset.mem_filter.mp h2).2 ▸ (hD2_spec d₂ hd2_act2).2
        have hd1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hd1_act2).1).1
        have hd2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hd2_act2).1).1
        dsimp only at heq
        have hm_eq : w / d₁ = w / d₂ := by
          calc w / d₁ = D * ((w / d₁) / D) := (Nat.mul_div_cancel' hD1').symm
            _ = D * ((w / d₂) / D) := by rw [heq]
            _ = w / d₂ := Nat.mul_div_cancel' hD2'
        have hpos1 : 0 < w / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd1) (Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hw0))
        have : d₁ * (w / d₁) = d₂ * (w / d₁) := by
          calc d₁ * (w / d₁) = w := Nat.mul_div_cancel' hd1
            _ = d₂ * (w / d₂) := (Nat.mul_div_cancel' hd2).symm
            _ = d₂ * (w / d₁) := by rw [hm_eq]
        exact mul_right_cancel₀ hpos1.ne' this
      · intro d hd
        obtain ⟨hD_mem, hD_dvd⟩ := hD2_spec d hd
        have hD1_ge : 1 ≤ D2 d := Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp (Finset.mem_filter.mp hD_mem).1).1
        have hdw := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        have hd_dvd := Nat.dvd_of_mem_divisors hdw
        have hdm : d * (w / d) = w := Nat.mul_div_cancel' hd_dvd
        have hm1 : 1 ≤ w / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd_dvd) (Nat.pos_of_mem_divisors hdw)
        have hm'1 : 1 ≤ (w / d) / D2 d := Nat.div_pos (Nat.le_of_dvd (by omega) hD_dvd) hD1_ge
        have hprod_ge1 : 1 ≤ P * (p * q) * D2 d * ((w / d) / D2 d) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP1 hpq1) hD1_ge) hm'1
        have hn_fac : n = P * (p * q) * D2 d * ((w / d) / D2 d) * d := by
          calc n = P * (p * q) * w := hn_eq
            _ = P * (p * q) * (d * (w / d)) := by rw [hdm]
            _ = P * (p * q) * (d * (D2 d * ((w / d) / D2 d))) := by rw [Nat.mul_div_cancel' hD_dvd]
            _ = P * (p * q) * D2 d * ((w / d) / D2 d) * d := by ring
        dsimp only [mkLab]; rw [max_eq_right hprod_ge1]
        refine ⟨⟨d, hn_fac⟩, ?_⟩
        rw [hn_fac, Nat.mul_div_right _ (by omega)]
        exact isRough_of_dvd hd_dvd hw_rough
  · -- Part 3: Label mass bound via `badCore_mass_aux`!
    rw [labelMass_append]
    have hsubD : D_set ⊆ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)) := fun D hD =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2.1⟩
    have hD_ge1 : ∀ D ∈ D_set, 1 ≤ D := fun D hD =>
      Nat.pos_of_ne_zero ((mem_squarefreeOn_iff hSq_prime).mp (Finset.mem_filter.mp hD).1).1
    have hexp_floor_ge : ∀ D : ℝ, 1 ≤ D → D ≤ T * Z_q →
        C_bin_thr * (max (q : ℝ) 2) ^ 200 ≤ Real.exp (⌊Real.log (mLo / D)⌋₊ : ℝ) := by
      intro D hD1 hD_le
      have hmax_eq : max (q : ℝ) 2 = (q : ℝ) := max_eq_left (by exact_mod_cast hq.two_le)
      rw [hmax_eq]
      have h1 := hmLo_div_ge D hD1 hD_le
      have hz1 : (1 : ℝ) ≤ z ^ 200 := one_le_pow₀ (by linarith [hs.z_ge16])
      have h3C : 6 ≤ 3 * C_bin_thr * z ^ 200 := by
        have h3 : (6 : ℝ) ≤ 3 * C_bin_thr := by linarith [hs.hCthr]
        exact h3.trans (le_mul_of_one_le_right (by linarith) hz1)
      have hmLo_gt1 : 1 ≤ mLo / D := by linarith
      have hfl_gt : Real.log (mLo / D) - 1 < (⌊Real.log (mLo / D)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.log (mLo / D))]
      have hexp_ge : (mLo / D) / 3 ≤ Real.exp (⌊Real.log (mLo / D)⌋₊ : ℝ) := by
        have h2 := Real.exp_le_exp.mpr hfl_gt.le
        rw [Real.exp_sub, Real.exp_log (by linarith)] at h2
        exact (div_le_div_of_nonneg_left (by linarith) (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))).trans h2
      have hq_pow : (q : ℝ) ^ 200 ≤ z ^ 200 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqz 200
      have hq_le : C_bin_thr * (q : ℝ) ^ 200 ≤ (mLo / D) / 3 := by
        have := mul_le_mul_of_nonneg_left hq_pow (by linarith [hs.hCthr] : 0 ≤ C_bin_thr); linarith
      exact hq_le.trans hexp_ge
    have hpq1 : 1 ≤ p * q := Nat.mul_le_mul hp.one_le hq.one_le
    have h1TZ : 1 ≤ T * Z_q := one_le_mul_of_one_le_of_one_le hT_ge1 ((by exact_mod_cast hq.one_le : (1 : ℝ) ≤ (q : ℝ)).trans hZq_ge_q)
    have hL1_mass : labelMass L₁ ≤
        (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w *
          ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)), sWeight D / (D : ℝ) := by
      refine badCore_mass_aux (lo_R := fun _ => mLo) (hi_R := fun _ => mHi)
        (goodM := fun _ l => goodM1 l) (mkLab := mkLab)
        hBin hCbin_pos hP1 hp hq hMw hsubD hD_ge1 ?_ ?_ ?_
      · intro D hD l m hm
        have hm1 : 1 ≤ m := (Finset.mem_filter.mp hm).2.2.1
        have hprod1 : 1 ≤ P * (p * q) * D * m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP1 hpq1) (hD_ge1 D hD)) hm1
        exact ⟨max_eq_right hprod1, rfl, rfl, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩, hm1⟩
      · intro _ _; have h := hexp_floor_ge 1 le_rfl h1TZ; rwa [div_one] at h
      · intro _ _; have h := hbin_count 1 le_rfl h1TZ; rwa [div_one, div_one] at h
    have hL2_mass : labelMass L₂ ≤
        (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
          (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w *
          ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)), sWeight D / (D : ℝ) := by
      refine badCore_mass_aux (lo_R := fun D => mLo / (D : ℝ)) (hi_R := fun D => mHi / (D : ℝ))
        (goodM := goodM2) (mkLab := mkLab)
        hBin hCbin_pos hP1 hp hq hMw hsubD hD_ge1 ?_ ?_ ?_
      · intro D hD l m hm
        have hm1 : 1 ≤ m := (Finset.mem_filter.mp hm).2.2.1
        have hprod1 : 1 ≤ P * (p * q) * D * m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP1 hpq1) (hD_ge1 D hD)) hm1
        exact ⟨max_eq_right hprod1, rfl, rfl, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩, hm1⟩
      · intro D hD
        exact hexp_floor_ge (D : ℝ) (by exact_mod_cast hD_ge1 D hD) (Finset.mem_filter.mp hD).2.2
      · intro D hD
        exact hbin_count (D : ℝ) (by exact_mod_cast hD_ge1 D hD) (Finset.mem_filter.mp hD).2.2
    calc labelMass L₁ + labelMass L₂
        ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
            (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w *
            ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)), sWeight D / (D : ℝ) +
          (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
            (12 * C_bin / Real.log (2 * (q : ℝ))) * M_w *
            ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => T < (D : ℝ)), sWeight D / (D : ℝ) :=
          add_le_add hL1_mass hL2_mass
      _ = (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
            (24 * C_bin / Real.log (2 * (q : ℝ))) * M_w *
            ∑ D ∈ (squarefreeOn S_q).filter (fun D : ℕ => (X : ℝ) ^ (σ / 20) < (D : ℝ)), sWeight D / (D : ℝ) := by
          dsimp only [T]; ring

/-! ### Section 4A: Powerful tail, `V_q` scaling, and Unified Fixed-Cutoff Majorant -/

/-- Tail sum `∑'_{P powerful, P > M} τ(P) s(P) / P`, tending to `0` as `M → ∞`. -/
noncomputable def powerfulTail (M : ℕ) : ℝ :=
  ∑' P : ℕ, if IsPowerful P ∧ M < P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0

lemma powerfulTail_nonneg (M : ℕ) : 0 ≤ powerfulTail M := by
  unfold powerfulTail
  refine tsum_nonneg fun P => ?_
  split_ifs
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
  · exact le_rfl

lemma powerfulTail_zero_eq : powerfulTail 0 = powerfulSumConst := by
  unfold powerfulTail powerfulSumConst
  refine tsum_congr fun P => ?_
  by_cases hP : IsPowerful P
  · have hP0 : 0 < P := Nat.pos_of_ne_zero hP.1
    simp [hP, hP0]
  · simp [hP]

lemma powerfulSum_rad_le_tail {M : ℕ} {S : Finset ℕ}
    (hS : ∀ P ∈ S, IsPowerful P ∧ M < P) :
    ∑ P ∈ S, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ powerfulTail M := by
  have hsumm : Summable (fun P : ℕ =>
      if IsPowerful P ∧ M < P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0) := by
    refine Summable.of_nonneg_of_le (fun P => ?_) (fun P => ?_) summable_powerful_tau_sWeight
    · split_ifs
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
      · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 h1.1
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
      · exact le_rfl
  calc ∑ P ∈ S, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)
      ≤ ∑ P ∈ S, (if IsPowerful P ∧ M < P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0) := by
        refine Finset.sum_le_sum fun P hP => ?_
        rw [ite_eq_left (hS P hP)]
        have hP0 : P ≠ 0 := (hS P hP).1.1
        have hsub : (rad P).divisors ⊆ P.divisors := Nat.divisors_subset_of_dvd hP0 (rad_dvd hP0)
        have hcard : ((rad P).divisors.card : ℝ) ≤ (P.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (sWeight_nonneg P)) (Nat.cast_nonneg P)
    _ ≤ powerfulTail M := by
        refine hsumm.sum_le_tsum S fun P _ => ?_
        split_ifs
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
        · exact le_rfl

lemma tendsto_powerfulTail_zero : Filter.Tendsto powerfulTail Filter.atTop (nhds 0) := by
  let f : ℕ → ℝ := fun P => if IsPowerful P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0
  have hf_sum : Summable f := summable_powerful_tau_sWeight
  have h_eq : ∀ M : ℕ, powerfulTail M = (∑' P, f P) - ∑ P ∈ Finset.range (M + 1), f P := by
    intro M
    have hsplit : ∀ P : ℕ, f P =
        (if P ∈ Finset.range (M + 1) then f P else 0) +
        (if IsPowerful P ∧ M < P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0) := by
      intro P
      by_cases hM : P < M + 1
      · have hnot : ¬ (IsPowerful P ∧ M < P) := fun h => by omega
        simp [Finset.mem_range, hM, hnot]
      · have hgt : M < P := by omega
        by_cases hP : IsPowerful P <;> simp [Finset.mem_range, hM, hgt, hP, f]
    have h1 : Summable (fun P : ℕ => if P ∈ Finset.range (M + 1) then f P else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun P hP => ite_eq_right hP
    have h2 : Summable (fun P : ℕ => if IsPowerful P ∧ M < P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0) := by
      refine Summable.of_nonneg_of_le (fun P => ?_) (fun P => ?_) hf_sum
      · split_ifs
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
        · exact le_rfl
      · dsimp only [f]; split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 h1.1)
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
        · exact le_rfl
    have htsum_fin : (∑' P : ℕ, if P ∈ Finset.range (M + 1) then f P else 0) = ∑ P ∈ Finset.range (M + 1), f P := by
      rw [tsum_eq_sum (s := Finset.range (M + 1)) fun P hP => ite_eq_right hP]
      exact Finset.sum_congr rfl fun P hP => ite_eq_left hP
    have htsum : (∑' P, f P) = (∑ P ∈ Finset.range (M + 1), f P) + powerfulTail M := by
      calc ∑' P, f P = ∑' P, ((if P ∈ Finset.range (M + 1) then f P else 0) +
              (if IsPowerful P ∧ M < P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0)) :=
            tsum_congr hsplit
        _ = (∑' P, if P ∈ Finset.range (M + 1) then f P else 0) + powerfulTail M := h1.tsum_add h2
        _ = (∑ P ∈ Finset.range (M + 1), f P) + powerfulTail M := by rw [htsum_fin]
    linarith
  have htend : Filter.Tendsto (fun M : ℕ => ∑ P ∈ Finset.range (M + 1), f P) Filter.atTop (nhds (∑' P, f P)) :=
    hf_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hsub := (tendsto_const_nhds (x := ∑' P, f P)).sub htend
  rw [sub_self] at hsub
  exact hsub.congr fun M => (h_eq M).symm

/-- `gammaZero = 3/2 - √2` lies strictly in `(0, 1/2)`. -/
private lemma gammaZero_bounds : 0 < gammaZero ∧ gammaZero < 1 / 2 := by
  unfold gammaZero
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h2 : Real.sqrt 2 < 3 / 2 := by
    have : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt zero_le_two this
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  constructor <;> linarith

/-- `kappaZero = gammaZero / 2` lies strictly in `(0, 1/4)`. -/
private lemma kappaZero_bounds : 0 < kappaZero ∧ kappaZero < 1 / 4 := by
  unfold kappaZero
  obtain ⟨h1, h2⟩ := gammaZero_bounds
  constructor <;> linarith

/-- Scaling algebra for `V_q = (log q)^α * Z_val^(1 - α)` connecting Plancherel and Rankin bounds. -/
private lemma vq_scaling_bounds {α Z_val q_log T_log C_exp : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq_pos : 0 < q_log) (hqZ : q_log ≤ Z_val)
    (hT_eq : T_log = 100 * Z_val)
    (hExp : ∀ x : ℝ, 1 ≤ x → x ^ (12 * (1 - α)) * Real.exp (-100 * x ^ α) ≤ C_exp / x) :
    let V_q := q_log ^ α * Z_val ^ (1 - α)
    let β := (1 - α) * gammaZero
    q_log ≤ V_q ∧ V_q ≤ Z_val ∧
    (1 / V_q ^ 2) * q_log * (V_q / q_log) ^ ((1 : ℝ) / 2 + Real.sqrt 2) =
      (1 / q_log) * (q_log / Z_val) ^ β ∧
    (V_q / q_log) ^ (12 : ℕ) * Real.exp (-T_log / V_q) ≤ C_exp * (q_log / Z_val) ^ β := by
  intro V_q β
  have hZ_pos : 0 < Z_val := lt_of_lt_of_le hq_pos hqZ
  set x : ℝ := Z_val / q_log
  have hx1 : 1 ≤ x := (one_le_div hq_pos).mpr hqZ
  have hx_pos : 0 < x := by linarith
  have hVq_eq : V_q = q_log * x ^ (1 - α) := by
    dsimp only [V_q, x]
    rw [Real.div_rpow hZ_pos.le hq_pos.le]
    have hq_pow : q_log * (Z_val ^ (1 - α) / q_log ^ (1 - α)) =
        (q_log ^ (1 : ℝ) / q_log ^ (1 - α)) * Z_val ^ (1 - α) := by rw [Real.rpow_one]; ring
    rw [hq_pow, ← Real.rpow_sub hq_pos, show (1 : ℝ) - (1 - α) = α by ring]
  have hVq_div : V_q / q_log = x ^ (1 - α) := by
    rw [hVq_eq, mul_div_cancel_left₀ _ hq_pos.ne']
  have hVq_pos : 0 < V_q := by rw [hVq_eq]; exact mul_pos hq_pos (Real.rpow_pos_of_pos hx_pos _)
  have hx_pow_ge1 : 1 ≤ x ^ (1 - α) := Real.one_le_rpow hx1 (by linarith)
  have hx_pow_le : x ^ (1 - α) ≤ x := by
    calc x ^ (1 - α) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one _
  have hVq_lo : q_log ≤ V_q := by
    rw [hVq_eq]; exact le_mul_of_one_le_right hq_pos.le hx_pow_ge1
  have hVq_hi : V_q ≤ Z_val := by
    rw [hVq_eq]
    calc q_log * x ^ (1 - α) ≤ q_log * x := mul_le_mul_of_nonneg_left hx_pow_le hq_pos.le
      _ = Z_val := mul_div_cancel₀ _ hq_pos.ne'
  refine ⟨hVq_lo, hVq_hi, ?_, ?_⟩
  · -- Plancherel scaling identity
    have hqZ_inv : q_log / Z_val = x⁻¹ := by dsimp only [x]; rw [inv_div]
    rw [hVq_div, hqZ_inv, hVq_eq]
    have hsq : (q_log * x ^ (1 - α)) ^ 2 = q_log ^ 2 * x ^ (2 * (1 - α)) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 - α)) 2, ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    have hpow2 : (x ^ (1 - α)) ^ ((1 : ℝ) / 2 + Real.sqrt 2) =
        x ^ ((1 - α) * ((1 : ℝ) / 2 + Real.sqrt 2)) := (Real.rpow_mul hx_pos.le _ _).symm
    rw [hsq, hpow2, Real.inv_rpow hx_pos.le]
    have hcomb : x ^ ((1 - α) * ((1 : ℝ) / 2 + Real.sqrt 2)) / x ^ (2 * (1 - α)) = (x ^ β)⁻¹ := by
      rw [← Real.rpow_sub hx_pos, ← Real.rpow_neg hx_pos.le]
      congr 1; dsimp only [β, gammaZero]; ring
    calc 1 / (q_log ^ 2 * x ^ (2 * (1 - α))) * q_log * x ^ ((1 - α) * ((1 : ℝ) / 2 + Real.sqrt 2))
        = (1 / q_log) * (x ^ ((1 - α) * ((1 : ℝ) / 2 + Real.sqrt 2)) / x ^ (2 * (1 - α))) := by
            field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hx_pos _).ne']
      _ = (1 / q_log) * (x ^ β)⁻¹ := by rw [hcomb]
  · -- Rankin exponential decay bound
    have hT_div : T_log / V_q = 100 * x ^ α := by
      rw [hT_eq, hVq_eq]
      have hdiv : Z_val / (q_log * x ^ (1 - α)) = x / x ^ (1 - α) := by dsimp only [x]; rw [div_mul_eq_div_div]
      calc 100 * Z_val / (q_log * x ^ (1 - α))
          = 100 * (Z_val / (q_log * x ^ (1 - α))) := by ring
        _ = 100 * (x / x ^ (1 - α)) := by rw [hdiv]
        _ = 100 * (x ^ (1 : ℝ) / x ^ (1 - α)) := by rw [Real.rpow_one]
        _ = 100 * x ^ α := by rw [← Real.rpow_sub hx_pos]; congr 2; ring
    have h12 : (V_q / q_log) ^ (12 : ℕ) = x ^ (12 * (1 - α)) := by
      rw [hVq_div, ← Real.rpow_natCast (x ^ (1 - α)) 12, ← Real.rpow_mul hx_pos.le]
      congr 1; push_cast; ring
    have hβ_lt1 : β < 1 := by
      dsimp only [β]
      have hγ := gammaZero_bounds
      nlinarith
    have hinv_le : x⁻¹ ≤ (q_log / Z_val) ^ β := by
      have h1 : q_log / Z_val = x⁻¹ := by dsimp only [x]; rw [inv_div]
      rw [h1]
      have hxinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
      have hxinv_le1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      calc x⁻¹ = (x⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x⁻¹) ^ β := Real.rpow_le_rpow_of_exponent_ge hxinv_pos hxinv_le1 hβ_lt1.le
    have hExp_x := hExp x hx1
    have hCexp_nn : 0 ≤ C_exp := by
      have h1 : 0 ≤ C_exp / x := le_trans (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.exp_pos _).le) hExp_x
      exact (div_nonneg_iff.mp h1).resolve_right (fun h => by linarith) |>.1
    calc (V_q / q_log) ^ (12 : ℕ) * Real.exp (-T_log / V_q)
        = x ^ (12 * (1 - α)) * Real.exp (-100 * x ^ α) := by
          rw [h12, neg_div, hT_div, neg_mul]
      _ ≤ C_exp / x := hExp_x
      _ = C_exp * x⁻¹ := div_eq_mul_inv _ _
      _ ≤ C_exp * (q_log / Z_val) ^ β := mul_le_mul_of_nonneg_left hinv_le hCexp_nn

/-- For `1 ≤ v ≤ 2 X` and `u = X^η` (`0 < η`, `X ≥ e^200`), any `u`-rough `v` has
`#(rad v).divisors ≤ 2 ^ (2 / η)`. -/
private lemma rad_divisors_card_le_two_rpow {X v : ℕ} {η : ℝ}
    (hX : Real.exp 200 ≤ (X : ℝ)) (hη : 0 < η) (hv1 : 1 ≤ v) (hv2 : (v : ℝ) ≤ 2 * (X : ℝ))
    (hrough : IsRough ((X : ℝ) ^ η) v) :
    ((rad v).divisors.card : ℝ) ≤ (2 : ℝ) ^ (2 / η) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hX
  have hL200 : 200 ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 200) hX; rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log (X : ℝ) := by linarith
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by linarith [Real.add_one_le_exp (200 : ℝ)]
  have hu_gt1 : (1 : ℝ) < (X : ℝ) ^ η := Real.one_lt_rpow hX_gt1 hη
  have hcard := rad_divisors_card_le_of_isRough hv1 hu_gt1 hrough
  have h2X_le : 2 * (X : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
    have hX2 : (2 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (200 : ℝ)]
    nlinarith
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hlogv : Real.log (v : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    calc Real.log (v : ℝ) ≤ Real.log ((X : ℝ) ^ (2 : ℕ)) := Real.log_le_log hv_pos (hv2.trans h2X_le)
      _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogu : Real.log ((X : ℝ) ^ η) = η * Real.log (X : ℝ) := Real.log_rpow hXpos η
  have hdiv_le : Real.log (v : ℝ) / Real.log ((X : ℝ) ^ η) ≤ 2 / η := by
    rw [hlogu]
    calc Real.log (v : ℝ) / (η * Real.log (X : ℝ))
        ≤ (2 * Real.log (X : ℝ)) / (η * Real.log (X : ℝ)) :=
          div_le_div_of_nonneg_right hlogv (mul_nonneg hη.le hLpos.le)
      _ = 2 / η := by field_simp [hη.ne', hLpos.ne']
  exact hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le)

/-- Helper: `|μ d| ≤ 1` in `ℝ`. -/
private lemma abs_moebius_real_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

/-- Helper: for a fixed `(P, p, q)` with `p < q ≤ z`, combines `goodCoreBlock` and `badCoreBlock`
over `e ∈ (rad P).divisors` for the fixed-cutoff hinge `lambdaExp X t`. -/
private lemma pq_core_block_fixed {c₁ c₂ C_bin_thr C_bin C_pl C_rk0 C_exp α : ℝ}
    {X a b P p q : ℕ} {t : ℝ}
    (hs : BulkSetup c₁ c₂ C_bin_thr X)
    (hBin : ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → 1 ≤ A → A ≤ B → B ≤ 4 * A →
      C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) →
      ∑ m ∈ (Finset.Icc A B).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
        C_bin / Real.log (2 * u))
    (hCbin_pos : 0 < C_bin)
    (hPl : ∀ p' q' : ℕ, p'.Prime → q'.Prime → p' < q' → ∀ Z : ℝ, (q' : ℝ) ≤ Z →
      ∑ A ∈ squarefreeOn ((Finset.Ioc q' ⌊Z⌋₊).filter Nat.Prime),
        (sWeight A / (A : ℝ)) * ((∫ u, |hingeKernel (p' * q' * A) u|) + (∫ r, |hingeDeriv (p' * q' * A) r|)) ≤
      C_pl * Real.log (p' : ℝ) * Real.log (q' : ℝ) * (Real.log Z / Real.log (q' : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2))
    (_hCpl_pos : 0 < C_pl)
    (hRk : ∀ (q' : ℕ) (V_q T : ℝ), q'.Prime → Real.log (q' : ℝ) ≤ V_q → 1 ≤ T →
      ∑ D ∈ (squarefreeOn ((Finset.Ioc q' ⌊Real.exp V_q⌋₊).filter Nat.Prime)).filter (fun D : ℕ => T < (D : ℝ)),
        sWeight D / (D : ℝ) ≤ C_rk0 * (V_q / Real.log (q' : ℝ)) ^ 12 * Real.exp (-Real.log T / V_q))
    (hCrk_pos : 0 < C_rk0)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hExp : ∀ x : ℝ, 1 ≤ x → x ^ (12 * (1 - α)) * Real.exp (-100 * x ^ α) ≤ C_exp / x)
    (hab : IsBulkInterval X a b)
    (hP1 : 1 ≤ P) (hP_le : (P : ℝ) ≤ Real.log (X : ℝ) ^ 100)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqz : (q : ℝ) ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 2000))
    (ht1 : c₁ ≤ t) (ht2 : t ≤ c₂) :
    let σ := min (c₁ - 1 / 2) (1 - c₂)
    let δ := σ / 2000
    let z := (X : ℝ) ^ δ
    let Z_val := δ * Real.log (X : ℝ)
    let β := (1 - α) * gammaZero
    ∃ L_pq : List SieveLabel,
      (∀ ℓ ∈ L_pq, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
      (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
        Squarefree w → IsRough (q : ℝ) w →
        Nat.Coprime P (p * q * w) → Nat.Coprime (p * q) w →
        n = P * (p * q) * w →
        |lambdaExp X t n| ≤ evalLabels L_pq n) ∧
      labelMass L_pq ≤
        (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
          (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) *
          (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
          (Real.log (q : ℝ) / Z_val) ^ β *
          ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) := by
  intro σ δ z Z_val β
  set L := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq_le_Z : Real.log (q : ℝ) ≤ Z_val := by
    have h1 := Real.log_le_log hq_pos hqz
    rwa [Real.log_rpow hXpos] at h1
  set V_q : ℝ := Real.log (q : ℝ) ^ α * Z_val ^ (1 - α)
  set Z_q : ℝ := Real.exp V_q
  set S_q : Finset ℕ := (Finset.Ioc q ⌊Z_q⌋₊).filter Nat.Prime
  have hSq_prime : ∀ r ∈ S_q, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hT_log : Real.log ((X : ℝ) ^ (σ / 20)) = 100 * Z_val := by
    rw [Real.log_rpow hXpos]; dsimp only [Z_val, δ]; ring
  obtain ⟨hVq_lo, hVq_hi, hpl_scale, hrk_scale⟩ :=
    vq_scaling_bounds hα0 hα1 hlogq_pos hlogq_le_Z hT_log hExp
  have hZq_ge_q : (q : ℝ) ≤ Z_q := by
    have := Real.exp_le_exp.mpr hVq_lo; rwa [Real.exp_log hq_pos] at this
  have hP0 : P ≠ 0 := by omega
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hsq_pq : Squarefree (p * q) := (Nat.squarefree_mul hcop_pq).mpr ⟨hp.squarefree, hq.squarefree⟩
  have hcard_pq : 2 ≤ (p * q).primeFactors.card := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      Finset.card_union_of_disjoint (by simp [hpq.ne])]
    norm_num
  have hA_props : ∀ A ∈ squarefreeOn S_q, Squarefree (p * q * A) ∧ 2 ≤ (p * q * A).primeFactors.card ∧ 1 < p * q * A := by
    intro A hA
    have hA_info := (mem_squarefreeOn_iff hSq_prime).mp hA
    have hcop_pqA : Nat.Coprime (p * q) A := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine hp.coprime_iff_not_dvd.mpr fun hpd => ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hA_info.2.2 p hp hpd)).1).1; omega
      · refine hq.coprime_iff_not_dvd.mpr fun hqd => ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hA_info.2.2 q hq hqd)).1).1; omega
    have hsq : Squarefree (p * q * A) := (Nat.squarefree_mul hcop_pqA).mpr ⟨hsq_pq, hA_info.2.1⟩
    have hsub : (p * q).primeFactors ⊆ (p * q * A).primeFactors :=
      Nat.primeFactors_mono ⟨A, rfl⟩ hsq.ne_zero
    have hcard : 2 ≤ (p * q * A).primeFactors.card := hcard_pq.trans (Finset.card_le_card hsub)
    have hgt1 : 1 < p * q * A := by
      have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA_info.1
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      calc 1 < 2 * 2 * 1 := by norm_num
        _ ≤ p * q * A := Nat.mul_le_mul (Nat.mul_le_mul hp2 hq2) hA1
    exact ⟨hsq, hcard, hgt1⟩
  -- For each `e ∈ (rad P).divisors`, build `L_good e ++ L_bad e` using `goodCoreBlock` and `badCoreBlock`!
  have he_blocks : ∀ e ∈ (rad P).divisors,
      ∃ L_e : List SieveLabel,
        (∀ ℓ ∈ L_e, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
        (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
          Squarefree w → IsRough (q : ℝ) w →
          n = P * (p * q) * w →
          ∀ A B : ℕ, w = A * B → A ∈ squarefreeOn S_q → IsRough Z_q B → 1 ≤ B →
          ((A : ℝ) ≤ (X : ℝ) ^ (σ / 5) →
            ∑ d ∈ B.divisors, |hingeKernel (p * q * A) (t * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels L_e n) ∧
          ((X : ℝ) ^ (σ / 5) < (A : ℝ) →
            ∑ d ∈ w.divisors, |hingeKernel (p * q) (t * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels L_e n)) ∧
        labelMass L_e ≤
          (sWeight P / (P : ℝ)) *
            (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
            (Real.log (q : ℝ) / Z_val) ^ β *
            ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heP : e ≤ P := Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_divisors he).trans (rad_dvd hP0))
    have hH0 : (t - t) * L ≤ Real.log (p : ℝ) := by rw [sub_self, zero_mul]; exact hlogp_pos.le
    obtain ⟨Lg, hLg_mod, hLg_maj, hLg_mass⟩ :=
      goodCoreBlock hs hBin hCbin_pos hab hP1 hP_le he1 heP hp hq hpq hqz ht1 le_rfl ht2 hH0 hVq_lo hVq_hi
        (fun A => hingeKernel (p * q * A)) (fun A => hingeDeriv (p * q * A))
        (fun A _ => hingeKernel_continuous _)
        (fun A _ _ _ hxy => hingeKernel_sub_eq_integral _ hxy)
        (fun A hA => hingeKernel_integrable (hA_props A hA).1 (hA_props A hA).2.1)
        (fun A hA => hingeDeriv_integrable (hA_props A hA).2.2)
        (fun A hA u hu => by
          rw [sub_self, zero_mul, neg_zero] at hu
          rcases hu with hlt | hgt
          · exact hingeKernel_eq_zero_of_nonpos _ hlt.le
          · exact hingeKernel_eq_zero_of_log_le (hA_props A hA).1 (hA_props A hA).2.1 hgt.le)
    obtain ⟨Lb, hLb_mod, hLb_maj, hLb_mass⟩ :=
      badCoreBlock hs hBin hCbin_pos hab hP1 hP_le he1 heP hp hq hpq hqz ht1 le_rfl ht2 hH0 hVq_lo hVq_hi
        hlogp_pos.le (hingeKernel (p * q)) (abs_hingeKernel_two_prime_le hp hq hpq)
        (fun u hu => by
          rw [sub_self, zero_mul, neg_zero] at hu
          rcases hu with hlt | hgt
          · exact hingeKernel_eq_zero_of_nonpos _ hlt.le
          · exact hingeKernel_eq_zero_of_log_le hsq_pq hcard_pq hgt.le)
    refine ⟨Lg ++ Lb, ?_, ?_, ?_⟩
    · intro ℓ hℓ; rcases List.mem_append.mp hℓ with h1 | h2
      · exact hLg_mod ℓ h1
      · exact hLb_mod ℓ h2
    · intro n hnI w hw_sq hw_rough hn_eq A B hwAB hA_sq hB_rough hB1
      constructor
      · intro hA_le
        have hn_eq' : n = P * (p * q * A) * B := by rw [hn_eq, hwAB]; ring
        rw [evalLabels_append]
        exact (hLg_maj n hnI A B hA_sq hA_le hB_rough hB1 hn_eq').trans
          (le_add_of_nonneg_right (evalLabels_nonneg Lb n))
      · intro hA_gt
        rw [evalLabels_append]
        exact (hLb_maj n hnI w A hw_sq hw_rough ⟨B, hwAB⟩ hA_sq hA_gt hn_eq).trans
          (le_add_of_nonneg_left (evalLabels_nonneg Lg n))
    · rw [labelMass_append]
      have hVq_pos : 0 < V_q := lt_of_lt_of_le hlogq_pos hVq_lo
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hPl_bound := hPl p q hp hq hpq Z_q hZq_ge_q
      rw [Real.log_exp] at hPl_bound
      have hLg_le : labelMass Lg ≤
          (sWeight P / (P : ℝ)) * (6 * C_bin * C_pl) *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
            (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) := by
        have h1 : labelMass Lg ≤
            (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (6 * C_bin / V_q ^ 2) *
              (C_pl * Real.log (p : ℝ) * Real.log (q : ℝ) * (V_q / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2)) :=
          hLg_mass.trans (mul_le_mul_of_nonneg_left hPl_bound (by
            have := sWeight_nonneg P; have := sWeight_nonneg p; have := sWeight_nonneg q
            exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sWeight_nonneg P) hP_pos.le)
              (div_nonneg (sWeight_nonneg p) hp_pos.le)) (div_nonneg (sWeight_nonneg q) hq_pos.le))
              (div_nonneg (mul_nonneg (by norm_num) hCbin_pos.le) (sq_nonneg V_q))))
        refine h1.trans_eq ?_
        have hrew : (1 / V_q ^ 2) * Real.log (q : ℝ) * (V_q / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2) =
            (1 / Real.log (q : ℝ)) * (Real.log (q : ℝ) / Z_val) ^ β := hpl_scale
        calc (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (6 * C_bin / V_q ^ 2) *
              (C_pl * Real.log (p : ℝ) * Real.log (q : ℝ) * (V_q / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2))
            = (sWeight P / (P : ℝ)) * (6 * C_bin * C_pl) * (sWeight q / (q : ℝ)) *
                ((1 / V_q ^ 2) * Real.log (q : ℝ) * (V_q / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2)) *
                ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) := by ring
          _ = (sWeight P / (P : ℝ)) * (6 * C_bin * C_pl) * (sWeight q / (q : ℝ)) *
                ((1 / Real.log (q : ℝ)) * (Real.log (q : ℝ) / Z_val) ^ β) *
                ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) := by rw [hrew]
          _ = _ := by ring
      have hRk_bound := hRk q V_q ((X : ℝ) ^ (σ / 20)) hq hVq_lo (Real.one_le_rpow hX1 (by linarith [hs.σ_pos]))
      have hlogq_le_2q : Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log hq_pos (by linarith)
      have hdiv_q : 24 * C_bin / Real.log (2 * (q : ℝ)) ≤ 24 * C_bin / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hCbin_pos.le) hlogq_pos hlogq_le_2q
      have hLb_le : labelMass Lb ≤
          (sWeight P / (P : ℝ)) * (24 * C_bin * C_rk0 * C_exp) *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
            (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) := by
        have hpre_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
            (24 * C_bin / Real.log (2 * (q : ℝ))) * Real.log (p : ℝ) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sWeight_nonneg P) hP_pos.le)
            (div_nonneg (sWeight_nonneg p) hp_pos.le)) (div_nonneg (sWeight_nonneg q) hq_pos.le))
            (div_nonneg (mul_nonneg (by norm_num) hCbin_pos.le) (lt_of_lt_of_le hlogq_pos hlogq_le_2q).le)) hlogp_pos.le
        have hRk_le2 : C_rk0 * (V_q / Real.log (q : ℝ)) ^ 12 * Real.exp (-Real.log ((X : ℝ) ^ (σ / 20)) / V_q) ≤
            C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β := by
          calc C_rk0 * (V_q / Real.log (q : ℝ)) ^ 12 * Real.exp (-Real.log ((X : ℝ) ^ (σ / 20)) / V_q)
              = C_rk0 * ((V_q / Real.log (q : ℝ)) ^ (12 : ℕ) * Real.exp (-Real.log ((X : ℝ) ^ (σ / 20)) / V_q)) := by ring
            _ ≤ C_rk0 * (C_exp * (Real.log (q : ℝ) / Z_val) ^ β) := mul_le_mul_of_nonneg_left hrk_scale hCrk_pos.le
            _ = C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β := by ring
        have hCexp_nn : 0 ≤ C_exp := by
          have h1 := hExp 1 le_rfl; rw [div_one] at h1
          exact le_trans (mul_nonneg (by norm_num) (Real.exp_pos _).le) h1
        have h1 : labelMass Lb ≤
            (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (24 * C_bin / Real.log (2 * (q : ℝ))) * Real.log (p : ℝ) *
              (C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β) :=
          hLb_mass.trans (mul_le_mul_of_nonneg_left (hRk_bound.trans hRk_le2) hpre_nn)
        have h2 : (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (24 * C_bin / Real.log (2 * (q : ℝ))) * Real.log (p : ℝ) *
              (C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β) ≤
            (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (24 * C_bin / Real.log (q : ℝ)) * Real.log (p : ℝ) *
              (C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β) := by
          have hA_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) :=
            mul_nonneg (mul_nonneg (div_nonneg (sWeight_nonneg P) hP_pos.le)
              (div_nonneg (sWeight_nonneg p) hp_pos.le)) (div_nonneg (sWeight_nonneg q) hq_pos.le)
          have hB_nn : 0 ≤ Real.log (p : ℝ) * (C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β) :=
            mul_nonneg hlogp_pos.le (mul_nonneg (mul_nonneg hCrk_pos.le hCexp_nn)
              (Real.rpow_nonneg (div_nonneg hlogq_pos.le (lt_of_lt_of_le hlogq_pos hlogq_le_Z).le) _))
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_q hA_nn) hB_nn
          linarith
        refine (h1.trans h2).trans_eq ?_
        ring
      calc labelMass Lg + labelMass Lb
          ≤ (sWeight P / (P : ℝ)) * (6 * C_bin * C_pl) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
              (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) +
            (sWeight P / (P : ℝ)) * (24 * C_bin * C_rk0 * C_exp) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
              (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) :=
            add_le_add hLg_le hLb_le
        _ = _ := by ring
  let L_of (e : ℕ) : List SieveLabel := if h : e ∈ (rad P).divisors then (he_blocks e h).choose else []
  have hL_of : ∀ e (he : e ∈ (rad P).divisors),
      (∀ ℓ ∈ L_of e, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
      (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
        Squarefree w → IsRough (q : ℝ) w → n = P * (p * q) * w →
        ∀ A B : ℕ, w = A * B → A ∈ squarefreeOn S_q → IsRough Z_q B → 1 ≤ B →
        ((A : ℝ) ≤ (X : ℝ) ^ (σ / 5) →
          ∑ d ∈ B.divisors, |hingeKernel (p * q * A) (t * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels (L_of e) n) ∧
        ((X : ℝ) ^ (σ / 5) < (A : ℝ) →
          ∑ d ∈ w.divisors, |hingeKernel (p * q) (t * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels (L_of e) n)) ∧
      labelMass (L_of e) ≤
        (sWeight P / (P : ℝ)) * (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) *
          (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
          ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) := fun e he => by
    simp only [L_of, he, ↓reduceDIte]; exact (he_blocks e he).choose_spec
  let L_pq := flatMapFinset (rad P).divisors L_of
  refine ⟨L_pq, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rw [mem_flatMapFinset] at hℓ; rcases hℓ with ⟨e, he, hℓ⟩
    exact (hL_of e he).1 ℓ hℓ
  · intro n hnI w hw_sq hw_rough hcop_P hcop_pqw hn_eq
    obtain ⟨A, B, hwAB, hA_sq, hB_sq, hB_rough, hcop_AB⟩ := factor_qrough_smooth_rough (Z := Z_q) hw_sq hw_rough
    have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB_sq.ne_zero
    rw [evalLabels_flatMapFinset]
    by_cases hA_le : (A : ℝ) ≤ (X : ℝ) ^ (σ / 5)
    · have hcop_PpqA : Nat.Coprime P (p * q * A) := hcop_P.coprime_dvd_right (by rw [hwAB]; exact ⟨B, by ring⟩)
      have hcop_PB : Nat.Coprime P B := hcop_P.coprime_dvd_right (by rw [hwAB]; exact ⟨p * q * A, by ring⟩)
      have hcop_pqAB : Nat.Coprime (p * q * A) B :=
        (hcop_pqw.coprime_dvd_right ⟨A, by rw [hwAB, mul_comm]⟩).mul_left hcop_AB
      have hn_eq' : n = P * (p * q * A) * B := by rw [hn_eq, hwAB]; ring
      rw [hn_eq', lambdaExp_eq_sum_hingeKernel hs.X_ge1 hP0 (hA_props A hA_sq).1 hB_sq hcop_PpqA hcop_PB hcop_pqAB]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius e : ℝ)| * |∑ d ∈ B.divisors, (ArithmeticFunction.moebius d : ℝ) *
              hingeKernel (p * q * A) (t * L - Real.log ((e * d : ℕ) : ℝ))|
          ≤ 1 * ∑ d ∈ B.divisors, |(ArithmeticFunction.moebius d : ℝ) *
              hingeKernel (p * q * A) (t * L - Real.log ((e * d : ℕ) : ℝ))| :=
            mul_le_mul (abs_moebius_real_le_one e) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ ≤ ∑ d ∈ B.divisors, |hingeKernel (p * q * A) (t * L - Real.log ((e * d : ℕ) : ℝ))| := by
            rw [one_mul]; refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_real_le_one d)
        _ ≤ evalLabels (L_of e) (P * (p * q * A) * B) := by
            rw [← hn_eq']; exact ((hL_of e he).2.1 n hnI w hw_sq hw_rough hn_eq A B hwAB hA_sq hB_rough hB1).1 hA_le
    · push Not at hA_le
      have hcop_Ppq : Nat.Coprime P (p * q) := hcop_P.coprime_dvd_right ⟨w, rfl⟩
      have hcop_Pw : Nat.Coprime P w := hcop_P.coprime_dvd_right ⟨p * q, mul_comm _ _⟩
      rw [hn_eq, lambdaExp_eq_sum_hingeKernel hs.X_ge1 hP0 hsq_pq hw_sq hcop_Ppq hcop_Pw hcop_pqw]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius e : ℝ)| * |∑ d ∈ w.divisors, (ArithmeticFunction.moebius d : ℝ) *
              hingeKernel (p * q) (t * L - Real.log ((e * d : ℕ) : ℝ))|
          ≤ 1 * ∑ d ∈ w.divisors, |(ArithmeticFunction.moebius d : ℝ) *
              hingeKernel (p * q) (t * L - Real.log ((e * d : ℕ) : ℝ))| :=
            mul_le_mul (abs_moebius_real_le_one e) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ ≤ ∑ d ∈ w.divisors, |hingeKernel (p * q) (t * L - Real.log ((e * d : ℕ) : ℝ))| := by
            rw [one_mul]; refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_real_le_one d)
        _ ≤ evalLabels (L_of e) (P * (p * q) * w) := by
            rw [← hn_eq]; exact ((hL_of e he).2.1 n hnI w hw_sq hw_rough hn_eq A B hwAB hA_sq hB_rough hB1).2 hA_le
  · rw [labelMass_flatMapFinset]
    calc ∑ e ∈ (rad P).divisors, labelMass (L_of e)
        ≤ ∑ _e ∈ (rad P).divisors,
            (sWeight P / (P : ℝ)) * (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ((sWeight p / (p : ℝ)) * Real.log (p : ℝ)) :=
          Finset.sum_le_sum fun e he => (hL_of e he).2.2
      _ = ((rad P).divisors.card : ℝ) * ((sWeight P / (P : ℝ)) * (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ((sWeight p / (p : ℝ)) * Real.log (p : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring

/-- Shared helper for summing the Case-2 (`p < q ≤ z`) label mass over `P ∈ P_set`, `q ∈ Q_set`, `p ∈ P2_set q`. -/
private lemma sum_pq_L2_mass_aux {β Z_val H_eff K_pl C_pq : ℝ}
    {P_set Q_set : Finset ℕ} {P2_set : ℕ → Finset ℕ} {L2_cell : ℕ → ℕ → ℕ → List SieveLabel}
    (hZ_pos : 0 < Z_val) (hH_pos : 0 < H_eff) (hKpl_nn : 0 ≤ K_pl)
    (hP_pos : ∀ P ∈ P_set, 0 < P)
    (hQ_prime : ∀ q ∈ Q_set, q.Prime)
    (hP2_sub : ∀ q ∈ Q_set, P2_set q ⊆ (Finset.range q).filter Nat.Prime)
    (hPQ_bound : ∑ q ∈ Q_set,
        (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
          ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff ≤
        C_pq * (H_eff / Z_val) ^ β)
    (hcell_mass : ∀ P ∈ P_set, ∀ q ∈ Q_set, ∀ p ∈ P2_set q,
      labelMass (L2_cell P q p) ≤
        (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
          (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
          ((sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff)) :
    labelMass (flatMapFinset P_set fun P =>
      flatMapFinset Q_set fun q =>
        flatMapFinset (P2_set q) fun p => L2_cell P q p) ≤
    (K_pl * C_pq) * (∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
      (H_eff / Z_val) ^ β := by
  rw [labelMass_flatMapFinset]
  have hP_pt : ∀ P ∈ P_set,
      labelMass (flatMapFinset Q_set fun q => flatMapFinset (P2_set q) fun p => L2_cell P q p) ≤
      (K_pl * C_pq) * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * (H_eff / Z_val) ^ β := by
    intro P hP
    have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos P hP
    rw [labelMass_flatMapFinset]
    have hq_pt : ∀ q ∈ Q_set,
        labelMass (flatMapFinset (P2_set q) fun p => L2_cell P q p) ≤
        (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
          ((sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
            ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff) := by
      intro q hq
      have hqp : q.Prime := hQ_prime q hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
      rw [labelMass_flatMapFinset]
      have hpre_nn : 0 ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
          (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β :=
        mul_nonneg (mul_nonneg (mul_nonneg
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) hP_posR.le) hKpl_nn)
          (div_nonneg (sWeight_nonneg q) (mul_nonneg hq_pos.le hlogq_pos.le)))
          (Real.rpow_nonneg (div_nonneg hlogq_pos.le hZ_pos.le) _)
      calc ∑ p ∈ P2_set q, labelMass (L2_cell P q p)
          ≤ ∑ p ∈ P2_set q,
              (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
                (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
                ((sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff) :=
            Finset.sum_le_sum fun p hp => hcell_mass P hP q hq p hp
        _ = (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ∑ p ∈ P2_set q, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (hP2_sub q hq) fun p hp _ => ?_) hpre_nn
            have hpp : p.Prime := (Finset.mem_filter.mp hp).2
            exact mul_nonneg (div_nonneg (sWeight_nonneg p) (Nat.cast_nonneg p))
              (le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) hH_pos.le)
        _ = _ := by ring
    have hpreP_nn : 0 ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl :=
      mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) hP_posR.le) hKpl_nn
    calc ∑ q ∈ Q_set, labelMass (flatMapFinset (P2_set q) fun p => L2_cell P q p)
        ≤ ∑ q ∈ Q_set, (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
            ((sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff) :=
          Finset.sum_le_sum hq_pt
      _ = (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
            ∑ q ∈ Q_set, (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ∑ p ∈ (Finset.range q).filter Nat.Prime, (sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl * (C_pq * (H_eff / Z_val) ^ β) :=
          mul_le_mul_of_nonneg_left hPQ_bound hpreP_nn
      _ = (K_pl * C_pq) * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * (H_eff / Z_val) ^ β := by ring
  calc ∑ P ∈ P_set, labelMass (flatMapFinset Q_set fun q => flatMapFinset (P2_set q) fun p => L2_cell P q p)
      ≤ ∑ P ∈ P_set, (K_pl * C_pq) * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * (H_eff / Z_val) ^ β :=
        Finset.sum_le_sum hP_pt
    _ = (K_pl * C_pq) * (∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * (H_eff / Z_val) ^ β := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Shared helper for bounding Case-1 (`P * p`) label mass over `P ∈ P_set`, `p ∈ P1_set`. -/
private lemma sum_L1_mass_aux {K_c Z_val z : ℝ} {P_set P1_set : Finset ℕ} {g : ℕ → ℝ}
    {mkL1 : ℕ → ℕ → SieveLabel}
    (hKc : 0 ≤ K_c) (hZ_pos : 0 < Z_val) (hlog2z : Z_val ≤ Real.log (2 * z))
    (hP_pos : ∀ P ∈ P_set, 0 < P) (hP1_prime : ∀ p ∈ P1_set, p.Prime)
    (hg_nn : ∀ p ∈ P1_set, 0 ≤ g p)
    (hmk : ∀ P ∈ P_set, ∀ p ∈ P1_set,
      (mkL1 P p).k = P * p ∧ (mkL1 P p).u = z ∧
      (mkL1 P p).w = K_c * ((rad P).divisors.card : ℝ) * g p) :
    labelMass (flatMapFinset P_set fun P => labelsOfFinset P1_set fun p => mkL1 P p) ≤
    K_c * (∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
      ((1 / Z_val) * ∑ p ∈ P1_set, sWeight p * g p / (p : ℝ)) := by
  rw [labelMass_flatMapFinset]
  have hP_pt : ∀ P ∈ P_set,
      labelMass (labelsOfFinset P1_set fun p => mkL1 P p) ≤
      (K_c * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ))) *
        ((1 / Z_val) * ∑ p ∈ P1_set, sWeight p * g p / (p : ℝ)) := by
    intro P hP
    have hPpos_nat : 0 < P := hP_pos P hP
    have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos_nat
    rw [labelMass_labelsOfFinset, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hk_eq, hu_eq, hw_eq⟩ := hmk P hP p hp
    have hpp : p.Prime := hP1_prime p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hgp : 0 ≤ g p := hg_nn p hp
    rw [hk_eq, hu_eq, hw_eq]
    have hcoeff_nn : 0 ≤ K_c * ((rad P).divisors.card : ℝ) * g p :=
      mul_nonneg (mul_nonneg hKc (Nat.cast_nonneg _)) hgp
    have hden_pos : 0 < ((P * p : ℕ) : ℝ) * Z_val :=
      mul_pos (by exact_mod_cast Nat.mul_pos hPpos_nat hpp.pos) hZ_pos
    calc K_c * ((rad P).divisors.card : ℝ) * g p * sWeight (P * p) / (((P * p : ℕ) : ℝ) * Real.log (2 * z))
        ≤ K_c * ((rad P).divisors.card : ℝ) * g p * (sWeight P * sWeight p) / (((P * p : ℕ) : ℝ) * Z_val) :=
          div_le_div₀ (mul_nonneg hcoeff_nn (mul_nonneg (sWeight_nonneg P) (sWeight_nonneg p)))
            (mul_le_mul_of_nonneg_left (sWeight_mul_le P p) hcoeff_nn) hden_pos
            (mul_le_mul_of_nonneg_left hlog2z (Nat.cast_nonneg _))
      _ = (K_c * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ))) *
            ((1 / Z_val) * (sWeight p * g p / (p : ℝ))) := by
          push_cast; field_simp [hP_posR.ne', hp_pos.ne', hZ_pos.ne']
  calc ∑ P ∈ P_set, labelMass (labelsOfFinset P1_set fun p => mkL1 P p)
      ≤ ∑ P ∈ P_set, (K_c * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ))) *
          ((1 / Z_val) * ∑ p ∈ P1_set, sWeight p * g p / (p : ℝ)) := Finset.sum_le_sum hP_pt
    _ = K_c * (∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
          ((1 / Z_val) * ∑ p ∈ P1_set, sWeight p * g p / (p : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Unified Fixed-Cutoff Endpoint Majorant (Majorants 1, 3, and 4):**
Simultaneously yields:
- the `O(1)` Full-Hinge Majorant (`reqSmall = false`, all powerful `P ≤ L^100`),
- the `(ε / δ)^κ₀` Small-Prime Majorant (`reqSmall = true`, `Y = X^ε`), and
- the Large-Powerful Tail Majorant (`reqSmall = false`, `M < P ≤ L^100`). -/
theorem exists_fixed_endpoint_majorant {c₁ c₂ : ℝ}
    (hc1 : (1 : ℝ) / 2 < c₁) (_hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) :
    ∃ C_bin_thr : ℝ, 2 ≤ C_bin_thr ∧ ∃ C_fix : ℝ, 0 < C_fix ∧
      ∀ {X a b : ℕ} {t Y : ℝ} (reqSmall : Bool) (P_set : Finset ℕ),
        BulkSetup c₁ c₂ C_bin_thr X →
        IsBulkInterval X a b →
        c₁ ≤ t → t ≤ c₂ →
        (∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ Real.log (X : ℝ) ^ 100) →
        (reqSmall = true → 2 ≤ Y ∧ Y ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 2000)) →
        let σ := min (c₁ - 1 / 2) (1 - c₂)
        let δ := σ / 2000
        let z := (X : ℝ) ^ δ
        let Z_val := δ * Real.log (X : ℝ)
        let H_eff := if reqSmall then min (Real.log Y + 1) Z_val else Z_val
        ∃ L_maj : List SieveLabel,
          (∀ ℓ ∈ L_maj, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
          MajorizesOn L_maj
            (fun n => if powerfulPart n ∈ P_set ∧ (reqSmall = false ∨ HasSmallPrime Y (squarefreePart n))
                      then |lambdaExp X t n| else 0)
            (Finset.Icc a b) ∧
          labelMass L_maj ≤
            C_fix * (∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
              (H_eff / Z_val) ^ kappaZero := by
  obtain ⟨C_bin_thr, hCthr, C_bin, hCbin_pos, hBin⟩ := one_form_rough_s_sum_bin
  obtain ⟨C_pl, hCpl_pos, hPl⟩ := weighted_plancherel_fixed
  obtain ⟨C_rk0, hCrk_pos, hRk⟩ := rankin_large_core_bound
  obtain ⟨C_exp, hCexp_pos, hExp⟩ := rpow_mul_exp_neg_rpow_le (α := (1 : ℝ) / 2) (c₀ := 100) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_m1, hCm1_pos, hM1⟩ := mertens_first_upper
  obtain ⟨hκ0, hκ14⟩ := kappaZero_bounds
  obtain ⟨C_pq, hCpq_pos, hPQ⟩ := sum_pq_prime_kernel_bound (β := kappaZero) hκ0 (by linarith)
  set σ : ℝ := min (c₁ - 1 / 2) (1 - c₂)
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  set δ : ℝ := σ / 2000
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set K_r : ℝ := (2 : ℝ) ^ (2 / δ)
  have hKr_pos : 0 < K_r := Real.rpow_pos_of_pos two_pos _
  let C_fix : ℝ := K_r / δ + 16 * K_r * (1 + C_m1) + (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) * C_pq
  have hCfix_pos : 0 < C_fix := by dsimp only [C_fix]; positivity
  refine ⟨C_bin_thr, hCthr, C_fix, hCfix_pos, fun {X a b t Y} reqSmall P_set hs hab ht1 ht2 hP_set hY_cond => ?_⟩
  intro σ' δ' z Z_val H_eff
  have hσ_eq : σ' = σ := rfl
  have hδ_eq : δ' = δ := rfl
  set L := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hL200 : 200 ≤ L := hs.L_ge200
  have hLpos : 0 < L := by linarith
  have hZ_ge4 : 4 ≤ Z_val := hs.hZ_ge4
  have hZ_pos : 0 < Z_val := by linarith
  have hz_ge16 : 16 ≤ z := hs.z_ge16
  have hlogz : Real.log z = Z_val := by dsimp only [z, Z_val]; rw [Real.log_rpow hXpos]
  have hlog2z : Z_val ≤ Real.log (2 * z) := by
    rw [← hlogz]; exact Real.log_le_log (by linarith) (by linarith)
  have hz_exp : Real.exp Z_val = z := by rw [← hlogz, Real.exp_log (by linarith)]
  have hHeff_bounds : 1 ≤ H_eff ∧ H_eff ≤ Z_val := by
    cases reqSmall
    · simp only [H_eff, Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith, le_rfl⟩
    · simp only [H_eff, ↓reduceIte]
      obtain ⟨hY2, _⟩ := hY_cond rfl
      have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
      exact ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
  have hRatio_pos : 0 < H_eff / Z_val := div_pos (by linarith [hHeff_bounds.1]) hZ_pos
  have hRatio_le1 : H_eff / Z_val ≤ 1 := (div_le_one hZ_pos).mpr hHeff_bounds.2
  have hRatio_le_rpow : H_eff / Z_val ≤ (H_eff / Z_val) ^ kappaZero := by
    calc H_eff / Z_val = (H_eff / Z_val) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (H_eff / Z_val) ^ kappaZero := Real.rpow_le_rpow_of_exponent_ge hRatio_pos hRatio_le1 (by linarith)
  have hP_mod_le : ∀ P ∈ P_set, (P : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) := by
    intro P hP
    have hσ_le : σ ≤ 1 / 4 := hs.σ_le_quarter
    calc (P : ℝ) ≤ L ^ 100 := (hP_set P hP).2
      _ ≤ (X : ℝ) ^ (σ / 100) := hs.hL100
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hPp_mod_le : ∀ P ∈ P_set, ∀ p : ℕ, (p : ℝ) ≤ z → ((P * p : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) := by
    intro P hP p hpz
    have hσ_le : σ ≤ 1 / 4 := hs.σ_le_quarter
    push_cast
    calc (P : ℝ) * (p : ℝ) ≤ (X : ℝ) ^ (σ / 100) * (X : ℝ) ^ δ :=
          mul_le_mul ((hP_set P hP).2.trans hs.hL100) hpz (Nat.cast_nonneg p) (Real.rpow_nonneg hXpos.le _)
      _ = (X : ℝ) ^ (σ / 100 + δ) := (Real.rpow_add hXpos _ _).symm
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
  -- Define `Y_eff = if reqSmall then Y else z` and primes `P1_set`, `Q_set`, `P2_set q`!
  let Y_eff : ℝ := if reqSmall then Y else z
  have hYeff_bounds : 2 ≤ Y_eff ∧ Y_eff ≤ z := by
    cases reqSmall
    · simp only [Y_eff, Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith, le_rfl⟩
    · simp only [Y_eff, ↓reduceIte]; exact hY_cond rfl
  let P1_set : Finset ℕ := (Finset.Icc 1 ⌊Y_eff⌋₊).filter Nat.Prime
  let Q_set : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  -- Case 0 labels (only emitted when `reqSmall = false`)
  let L0 : List SieveLabel :=
    if reqSmall then []
    else labelsOfFinset P_set fun P =>
      { k := max 1 P, u := z, w := ((rad P).divisors.card : ℝ) * K_r * L,
        hk := le_max_left _ _, hu := by linarith,
        hw := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le) hLpos.le }
  -- Case 1 labels (over `P ∈ P_set`, `p ∈ P1_set`)
  let mkL1 (P p : ℕ) : SieveLabel :=
    { k := max 1 (P * p), u := z, w := 2 * K_r * ((rad P).divisors.card : ℝ) * max 0 (Real.log (p : ℝ)),
      hk := le_max_left _ _, hu := by linarith,
      hw := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKr_pos.le) (Nat.cast_nonneg _)) (le_max_left 0 _) }
  let L1' : List SieveLabel := flatMapFinset P_set fun P => labelsOfFinset P1_set fun p => mkL1 P p
  -- Case 2 labels: for each `P ∈ P_set`, `q ∈ Q_set`, `p ∈ (Finset.range q).filter (fun p => p.Prime ∧ (p : ℝ) ≤ Y_eff)`
  let P2_set (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ Y_eff)
  have h2_exists : ∀ P ∈ P_set, ∀ q ∈ Q_set, ∀ p ∈ P2_set q,
      ∃ L_pq : List SieveLabel,
        (∀ ℓ ∈ L_pq, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
        (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
          Squarefree w → IsRough (q : ℝ) w → Nat.Coprime P (p * q * w) → Nat.Coprime (p * q) w →
          n = P * (p * q) * w → |lambdaExp X t n| ≤ evalLabels L_pq n) ∧
        labelMass L_pq ≤
          (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
            (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
            (Real.log (q : ℝ) / Z_val) ^ kappaZero *
            ((sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H_eff) := by
    intro P hP q hq p hp
    have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
    have hP_le : (P : ℝ) ≤ L ^ 100 := (hP_set P hP).2
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hqz : (q : ℝ) ≤ z := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2 : (q : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))
    have hp_mem := Finset.mem_filter.mp hp
    have hpq : p < q := Finset.mem_range.mp hp_mem.1
    have hpp : p.Prime := hp_mem.2.1
    have hpY : (p : ℝ) ≤ Y_eff := hp_mem.2.2
    obtain ⟨L_pq, hmod, hmaj, hmass⟩ :=
      pq_core_block_fixed hs hBin hCbin_pos hPl hCpl_pos hRk hCrk_pos (α := (1 : ℝ) / 2) (by norm_num) (by norm_num)
        hExp hab hP1 hP_le hpp hqp hpq hqz ht1 ht2
    have hβ_eq : (1 - (1 : ℝ) / 2) * gammaZero = kappaZero := by unfold kappaZero; ring
    have hlogp_le : Real.log (p : ℝ) ≤ H_eff := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hlogp_le_Z : Real.log (p : ℝ) ≤ Z_val := by
        rw [← hlogz]; exact Real.log_le_log hp_pos ((by exact_mod_cast hpq.le : (p : ℝ) ≤ (q : ℝ)).trans hqz)
      cases reqSmall
      · simp only [H_eff, Bool.false_eq_true, ↓reduceIte]; exact hlogp_le_Z
      · simp only [H_eff, ↓reduceIte]
        simp only [Y_eff, ↓reduceIte] at hpY
        refine le_min ?_ hlogp_le_Z
        have := Real.log_le_log hp_pos hpY; linarith
    rw [hβ_eq, ← min_eq_left hlogp_le] at hmass
    exact ⟨L_pq, hmod, hmaj, hmass⟩
  let L2_cell (P q p : ℕ) : List SieveLabel :=
    if h : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ P2_set q then (h2_exists P h.1 q h.2.1 p h.2.2).choose else []
  let L2 : List SieveLabel :=
    flatMapFinset P_set fun P =>
      flatMapFinset Q_set fun q =>
        flatMapFinset (P2_set q) fun p => L2_cell P q p
  let L_maj := L0 ++ L1' ++ L2
  refine ⟨L_maj, ?_, ?_, ?_⟩
  · -- Part 1: Modulus and roughness bounds
    intro ℓ hℓ
    rcases List.mem_append.mp hℓ with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · cases reqSmall
        · simp only [L0, Bool.false_eq_true, ↓reduceIte, mem_labelsOfFinset] at h0
          rcases h0 with ⟨P, hP, rfl⟩
          have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
          exact ⟨by dsimp only; rw [max_eq_right hP1]; exact hP_mod_le P hP, le_rfl⟩
        · simp [L0] at h0
      · rw [mem_flatMapFinset] at h1; rcases h1 with ⟨P, hP, h1⟩
        rw [mem_labelsOfFinset] at h1; rcases h1 with ⟨p, hp, rfl⟩
        have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hpz : (p : ℝ) ≤ z := ((by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊Y_eff⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith [hYeff_bounds.1]))).trans hYeff_bounds.2
        have hprod1 : 1 ≤ P * p := Nat.mul_le_mul hP1 hpp.one_le
        exact ⟨by dsimp only [mkL1]; rw [max_eq_right hprod1]; exact hPp_mod_le P hP p hpz, le_rfl⟩
    · rw [mem_flatMapFinset] at h2; rcases h2 with ⟨P, hP, h2⟩
      rw [mem_flatMapFinset] at h2; rcases h2 with ⟨q, hq, h2⟩
      rw [mem_flatMapFinset] at h2; rcases h2 with ⟨p, hp, hℓ⟩
      have hcond : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ P2_set q := ⟨hP, hq, hp⟩
      simp only [L2_cell, hcond] at hℓ
      exact (h2_exists P hP q hq p hp).choose_spec.1 ℓ hℓ
  · -- Part 2: Majorization on `Finset.Icc a b`
    rw [majorizesOn_iff_evalLabels]
    intro n hnI
    split_ifs with hcond
    · rcases hcond with ⟨hP_mem, hsmall_cond⟩
      set P := powerfulPart n
      set v := squarefreePart n
      have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP_mem).1.1
      have hP0 : P ≠ 0 := by omega
      have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) hab.1
      have hn1 : 1 ≤ n := by
        have h1 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
        exact_mod_cast (Nat.pos_of_ne_zero (by intro h0; rw [h0] at h1; simp at h1) : 1 ≤ n)
      have hn0 : n ≠ 0 := by omega
      have hn_le2X : (n : ℝ) ≤ 2 * (X : ℝ) := (show (n : ℝ) ≤ (b : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hnI).2).trans hab.2.2.2
      have hPv : P * v = n := powerfulPart_mul_squarefreePart hn0
      have hv_sq : Squarefree v := squarefree_squarefreePart n
      have hcop_Pv : Nat.Coprime P v := coprime_powerfulPart_squarefreePart n
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv_sq.ne_zero
      have hv_le2X : (v : ℝ) ≤ 2 * (X : ℝ) :=
        (show (v : ℝ) ≤ (n : ℝ) from by exact_mod_cast Nat.le_of_dvd (by omega) ⟨P, by rw [← hPv, mul_comm]⟩).trans hn_le2X
      rw [evalLabels_append, evalLabels_append]
      rcases squarefree_classify_small_primes z hv_sq with hrough | ⟨p, b', hpp, hpz, hv_eq, hb_sq, hb_rough, hcop_pb⟩ | ⟨p, q, w, hpp, hqp, hpq, hqz, hv_eq, hw_sq, hw_rough, hcop_pq, hcop_pqw⟩
      · -- Case 0: `IsRough z v`
        cases reqSmall
        · -- `reqSmall = false`: covered by `L0`!
          have hcard_v : ((rad v).divisors.card : ℝ) ≤ K_r :=
            rad_divisors_card_le_two_rpow hs.hX_exp200 hδ_pos hv1 hv_le2X hrough
          have hrad_card : ((rad n).divisors.card : ℝ) = ((rad P).divisors.card : ℝ) * ((rad v).divisors.card : ℝ) := by
            have h1 : rad P * rad v = rad n := by
              rw [← rad_powerfulPart_mul_squarefreePart hn0]
              congr 1
              exact Nat.prod_primeFactors_of_squarefree hv_sq
            have hcop_r : Nat.Coprime (rad P) (rad v) :=
              (hcop_Pv.coprime_dvd_left (rad_dvd hP0)).coprime_dvd_right (rad_dvd hv_sq.ne_zero)
            rw [← h1, hcop_r.card_divisors_mul, Nat.cast_mul]
          have hlam_le : |lambdaExp X t n| ≤ ((rad P).divisors.card : ℝ) * K_r * L := by
            unfold lambdaExp
            rw [truncLambda_eq_sum_posPart (Real.rpow_pos_of_pos hXpos t), sum_moebius_divisors_eq_rad hn0, Real.log_rpow hXpos]
            calc |∑ d ∈ (rad n).divisors, (ArithmeticFunction.moebius d : ℝ) * max (t * L - Real.log (d : ℝ)) 0|
                ≤ ∑ d ∈ (rad n).divisors, |(ArithmeticFunction.moebius d : ℝ) * max (t * L - Real.log (d : ℝ)) 0| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _d ∈ (rad n).divisors, L := by
                  refine Finset.sum_le_sum fun d hd => ?_
                  rw [abs_mul, abs_of_nonneg (le_max_right (t * L - Real.log (d : ℝ)) 0)]
                  refine (mul_le_of_le_one_left (le_max_right _ _) (abs_moebius_real_le_one d)).trans ?_
                  refine max_le ?_ hLpos.le
                  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
                  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
                  have ht_le1 : t ≤ 1 := ht2.trans hs.hc2.le
                  nlinarith
              _ = ((rad n).divisors.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = ((rad P).divisors.card : ℝ) * ((rad v).divisors.card : ℝ) * L := by rw [hrad_card]
              _ ≤ ((rad P).divisors.card : ℝ) * K_r * L :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_v (Nat.cast_nonneg _)) hLpos.le
          have hL0_ge : ((rad P).divisors.card : ℝ) * K_r * L ≤ evalLabels L0 n := by
            simp only [L0, Bool.false_eq_true, ↓reduceIte, evalLabels_labelsOfFinset]
            refine le_trans ?_ (Finset.single_le_sum (fun P' _ => by
              split_ifs
              · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le) hLpos.le
              · exact le_rfl) hP_mem)
            have hkdvd : max 1 P ∣ n := by rw [max_eq_right hP1]; exact ⟨v, hPv.symm⟩
            have hdiv : n / max 1 P = v := by rw [max_eq_right hP1, ← hPv, Nat.mul_div_right _ (by omega)]
            rw [ite_eq_left ⟨hkdvd, hdiv ▸ hrough⟩]
          linarith [evalLabels_nonneg L1' n, evalLabels_nonneg L2 n]
        · -- `reqSmall = true`: impossible since `HasSmallPrime Y v` and `Y ≤ z`!
          exfalso
          rcases hsmall_cond with hfalse | ⟨r, hrp, hrv, hrY⟩
          · exact Bool.noConfusion hfalse
          · have hrz : (z : ℝ) < (r : ℝ) := hrough r hrp hrv
            linarith [(hY_cond rfl).2]
      · -- Case 1: `v = p * b'`, `p ≤ z`, `IsRough z b'`!
        have hpY : (p : ℝ) ≤ Y_eff := by
          cases reqSmall
          · simp only [Y_eff, Bool.false_eq_true, ↓reduceIte]; exact hpz
          · simp only [Y_eff, ↓reduceIte]
            rcases hsmall_cond with hfalse | ⟨r, hrp, hrv, hrY⟩
            · exact False.elim (Bool.noConfusion hfalse)
            · rw [hv_eq] at hrv
              rcases hrp.dvd_mul.mp hrv with hr_p | hr_b
              · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hr_p
                exact heq ▸ hrY
              · exfalso
                have hrz := hb_rough r hrp hr_b
                linarith [(hY_cond rfl).2]
        have hp_mem : p ∈ P1_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_floor hpY⟩, hpp⟩
        have hb1 : 1 ≤ b' := Nat.pos_of_ne_zero hb_sq.ne_zero
        have hb_le2X : (b' : ℝ) ≤ 2 * (X : ℝ) :=
          (show (b' : ℝ) ≤ (v : ℝ) from by exact_mod_cast Nat.le_of_dvd (by omega) ⟨p, by rw [hv_eq, mul_comm]⟩).trans hv_le2X
        have hcard_b : ((rad b').divisors.card : ℝ) ≤ K_r :=
          rad_divisors_card_le_two_rpow hs.hX_exp200 hδ_pos hb1 hb_le2X hb_rough
        have hrad_card : ((rad n).divisors.card : ℝ) = ((rad P).divisors.card : ℝ) * 2 * ((rad b').divisors.card : ℝ) := by
          have h1 : rad P * p * rad b' = rad n := by
            rw [← rad_powerfulPart_mul_squarefreePart hn0]
            change rad P * p * rad b' = rad P * v
            rw [hv_eq, show rad b' = b' from Nat.prod_primeFactors_of_squarefree hb_sq]; ring
          have hcop_Pp : Nat.Coprime (rad P) p := (hcop_Pv.coprime_dvd_left (rad_dvd hP0)).coprime_dvd_right ⟨b', hv_eq⟩
          have hcop_Pb : Nat.Coprime (rad P) (rad b') := (hcop_Pv.coprime_dvd_left (rad_dvd hP0)).coprime_dvd_right ((rad_dvd hb_sq.ne_zero).trans ⟨p, by rw [hv_eq, mul_comm]⟩)
          have hcop_pb' : Nat.Coprime p (rad b') := hcop_pb.coprime_dvd_right (rad_dvd hb_sq.ne_zero)
          have hcop_1 : Nat.Coprime (rad P * p) (rad b') := hcop_Pb.mul_left hcop_pb'
          rw [← h1, hcop_1.card_divisors_mul, hcop_Pp.card_divisors_mul, hpp.divisors, Finset.card_pair hpp.ne_one.symm]
          push_cast; ring
        have hp_dvd_n : p ∣ n := ⟨P * b', by rw [← hPv, hv_eq]; ring⟩
        have hlam_le : |lambdaExp X t n| ≤ 2 * K_r * ((rad P).divisors.card : ℝ) * max 0 (Real.log (p : ℝ)) := by
          have h1 := abs_truncLambda_le_of_prime_dvd (Real.rpow_pos_of_pos hXpos t) hn0 hpp hp_dvd_n
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
          rw [max_eq_right hlogp_nn]
          calc |lambdaExp X t n| ≤ Real.log (p : ℝ) * ((rad n).divisors.card : ℝ) := h1
            _ = 2 * ((rad b').divisors.card : ℝ) * ((rad P).divisors.card : ℝ) * Real.log (p : ℝ) := by rw [hrad_card]; ring
            _ ≤ 2 * K_r * ((rad P).divisors.card : ℝ) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcard_b (by norm_num)) (Nat.cast_nonneg _)) hlogp_nn
        have hL1_ge : 2 * K_r * ((rad P).divisors.card : ℝ) * max 0 (Real.log (p : ℝ)) ≤ evalLabels L1' n := by
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun P' _ => evalLabels_nonneg _ n) hP_mem)
          rw [evalLabels_labelsOfFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun p' _ => by split_ifs; exact (mkL1 P p').hw; exact le_rfl) hp_mem)
          have hprod1 : 1 ≤ P * p := Nat.mul_le_mul hP1 hpp.one_le
          have hn_fac : n = P * p * b' := by rw [← hPv, hv_eq]; ring
          have hkdvd : (mkL1 P p).k ∣ n := by dsimp only [mkL1]; rw [max_eq_right hprod1]; exact ⟨b', hn_fac⟩
          have hdiv : n / (mkL1 P p).k = b' := by dsimp only [mkL1]; rw [max_eq_right hprod1, hn_fac, Nat.mul_div_right _ (by omega)]
          rw [ite_eq_left ⟨hkdvd, hdiv ▸ hb_rough⟩]
        linarith [evalLabels_nonneg L0 n, evalLabels_nonneg L2 n]
      · -- Case 2: `v = p * q * w`, `p < q ≤ z`, `IsRough q w`!
        have hpY : (p : ℝ) ≤ Y_eff := by
          cases reqSmall
          · simp only [Y_eff, Bool.false_eq_true, ↓reduceIte]
            exact (show (p : ℝ) ≤ (q : ℝ) from by exact_mod_cast hpq.le).trans hqz
          · simp only [Y_eff, ↓reduceIte]
            rcases hsmall_cond with hfalse | ⟨r, hrp, hrv, hrY⟩
            · exact False.elim (Bool.noConfusion hfalse)
            · rw [hv_eq] at hrv
              rcases hrp.dvd_mul.mp hrv with hr_pq | hr_w
              · rcases hrp.dvd_mul.mp hr_pq with hr_p | hr_q
                · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hr_p
                  exact heq ▸ hrY
                · have heq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hqp).mp hr_q
                  exact (show (p : ℝ) ≤ (q : ℝ) from by exact_mod_cast hpq.le).trans (heq ▸ hrY)
              · have hq_lt := hw_rough r hrp hr_w
                have hp_lt : (p : ℝ) < (r : ℝ) := lt_trans (by exact_mod_cast hpq) hq_lt
                linarith
        have hq_mem : q ∈ Q_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, Nat.le_floor hqz⟩, hqp⟩
        have hp_mem : p ∈ P2_set q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpq, hpp, hpY⟩
        have hL2_ge : |lambdaExp X t n| ≤ evalLabels L2 n := by
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun P' _ => evalLabels_nonneg _ n) hP_mem)
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun q' _ => evalLabels_nonneg _ n) hq_mem)
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun p' _ => evalLabels_nonneg _ n) hp_mem)
          have hcond2 : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ P2_set q := ⟨hP_mem, hq_mem, hp_mem⟩
          simp only [L2_cell, hcond2]
          have hn_eq : n = P * (p * q) * w := by rw [← hPv, hv_eq]; ring
          have hcop_Ppqw : Nat.Coprime P (p * q * w) := hv_eq ▸ hcop_Pv
          exact (h2_exists P hP_mem q hq_mem p hp_mem).choose_spec.2.1 n hnI w hw_sq hw_rough hcop_Ppqw hcop_pqw hn_eq
        linarith [evalLabels_nonneg L0 n, evalLabels_nonneg L1' n]
    · exact evalLabels_nonneg L_maj n
  · -- Part 3: Total label mass bound (`L0 + L1' + L2`)!
    rw [labelMass_append, labelMass_append]
    set S_P : ℝ := ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)
    have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun P _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
    -- Bound `labelMass L0`
    have hM0 : labelMass L0 ≤ (K_r / δ) * S_P * (H_eff / Z_val) ^ kappaZero := by
      cases reqSmall
      · simp only [L0, Bool.false_eq_true, ↓reduceIte, labelMass_labelsOfFinset]
        have hH1 : (H_eff / Z_val) ^ kappaZero = 1 := by
          simp only [H_eff, Bool.false_eq_true, ↓reduceIte, div_self hZ_pos.ne', Real.one_rpow]
        rw [hH1, mul_one, show (K_r / δ) * S_P = ∑ P ∈ P_set, (K_r / δ) * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) by
          rw [Finset.mul_sum]]
        refine Finset.sum_le_sum fun P hP => ?_
        have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
        have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
        rw [max_eq_right hP1]
        calc ((rad P).divisors.card : ℝ) * K_r * L * sWeight P / ((P : ℝ) * Real.log (2 * z))
            ≤ ((rad P).divisors.card : ℝ) * K_r * L * sWeight P / ((P : ℝ) * Z_val) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le) hLpos.le) (sWeight_nonneg P))
                (mul_pos hP_pos hZ_pos)
                (mul_le_mul_of_nonneg_left hlog2z hP_pos.le)
          _ = (K_r / δ) * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) := by
              have hZ_eq : Z_val = δ * L := rfl
              rw [hZ_eq]
              have h1 : ((rad P).divisors.card : ℝ) * K_r * L * sWeight P / ((P : ℝ) * (δ * L)) =
                  (((rad P).divisors.card : ℝ) * K_r * sWeight P / ((P : ℝ) * δ)) * (L / L) := by ring
              rw [h1, div_self hLpos.ne', mul_one]; ring
      · simp only [L0, ↓reduceIte, labelMass_nil]
        exact mul_nonneg (mul_nonneg (div_nonneg hKr_pos.le hδ_pos.le) hSP_nn) (Real.rpow_nonneg hRatio_pos.le _)
    -- Bound `labelMass L1'`
    have hM1_sum : ∑ p ∈ P1_set, sWeight p * Real.log (p : ℝ) / (p : ℝ) ≤ 8 * (1 + C_m1) * H_eff := by
      have h1 : ∑ p ∈ P1_set, sWeight p * Real.log (p : ℝ) / (p : ℝ) ≤
          4 * ∑ p ∈ P1_set, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
        calc sWeight p * Real.log (p : ℝ) / (p : ℝ)
            ≤ 4 * Real.log (p : ℝ) / (p : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sWeight_prime_le_four hpp) hlogp_nn) (Nat.cast_nonneg p)
          _ = 4 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      have h2 := hM1 Y_eff hYeff_bounds.1
      have h3 : Real.log Y_eff + C_m1 ≤ 2 * (1 + C_m1) * H_eff := by
        have hlogY_le : Real.log Y_eff ≤ Z_val := by
          rw [← hlogz]; exact Real.log_le_log (by linarith [hYeff_bounds.1]) hYeff_bounds.2
        have hlogY_le_2H : Real.log Y_eff + 1 ≤ 2 * H_eff := by
          cases reqSmall
          · simp only [H_eff, Y_eff, Bool.false_eq_true, ↓reduceIte]; rw [hlogz]; linarith
          · simp only [H_eff, Y_eff, ↓reduceIte]
            have hlogY_nn' : 0 ≤ Real.log Y := Real.log_nonneg (by linarith [(hY_cond rfl).1])
            by_cases hle : Real.log Y + 1 ≤ Z_val
            · rw [min_eq_left hle]; linarith
            · rw [min_eq_right (le_of_not_ge hle)]
              simp only [Y_eff, ↓reduceIte] at hlogY_le; linarith
        have hlogY_nn : 0 ≤ Real.log Y_eff := Real.log_nonneg (by linarith [hYeff_bounds.1])
        have hHeff_ge1 : 1 ≤ H_eff := hHeff_bounds.1
        have h4 : Real.log Y_eff + C_m1 ≤ (Real.log Y_eff + 1) + C_m1 * H_eff := by
          have : C_m1 * 1 ≤ C_m1 * H_eff := mul_le_mul_of_nonneg_left hHeff_ge1 hCm1_pos.le
          linarith
        have h5 : C_m1 * H_eff ≤ 2 * C_m1 * H_eff := by
          have := mul_nonneg hCm1_pos.le (by linarith : (0 : ℝ) ≤ H_eff); linarith
        linarith
      linarith
    have hM1_mass : labelMass L1' ≤ (16 * K_r * (1 + C_m1)) * S_P * (H_eff / Z_val) ^ kappaZero := by
      have h1 := sum_L1_mass_aux (K_c := 2 * K_r) (Z_val := Z_val) (z := z)
        (P_set := P_set) (P1_set := P1_set)
        (g := fun p => Real.log (p : ℝ)) (mkL1 := mkL1)
        (mul_nonneg (by norm_num) hKr_pos.le) hZ_pos hlog2z
        (fun P hP => Nat.pos_of_ne_zero (hP_set P hP).1.1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
        (fun P hP p hp => by
          have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
          exact ⟨max_eq_right (Nat.mul_le_mul hP1 hpp.one_le), rfl, by
            dsimp only [mkL1]; rw [max_eq_right hlogp_nn]⟩)
      have h2 : (1 / Z_val) * ∑ p ∈ P1_set, sWeight p * Real.log (p : ℝ) / (p : ℝ) ≤
          8 * (1 + C_m1) * (H_eff / Z_val) := by
        calc (1 / Z_val) * ∑ p ∈ P1_set, sWeight p * Real.log (p : ℝ) / (p : ℝ)
            ≤ (1 / Z_val) * (8 * (1 + C_m1) * H_eff) :=
              mul_le_mul_of_nonneg_left hM1_sum (div_nonneg zero_le_one hZ_pos.le)
          _ = 8 * (1 + C_m1) * (H_eff / Z_val) := by ring
      calc labelMass L1'
          ≤ (2 * K_r) * S_P * ((1 / Z_val) * ∑ p ∈ P1_set, sWeight p * Real.log (p : ℝ) / (p : ℝ)) := h1
        _ ≤ (2 * K_r) * S_P * (8 * (1 + C_m1) * (H_eff / Z_val)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num) hKr_pos.le) hSP_nn)
        _ = (16 * K_r * (1 + C_m1)) * S_P * (H_eff / Z_val) := by ring
        _ ≤ (16 * K_r * (1 + C_m1)) * S_P * (H_eff / Z_val) ^ kappaZero :=
            mul_le_mul_of_nonneg_left hRatio_le_rpow
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKr_pos.le) (by linarith)) hSP_nn)
    -- Bound `labelMass L2` via `sum_pq_L2_mass_aux`!
    have hM2_mass : labelMass L2 ≤
        ((6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) * C_pq) * S_P * (H_eff / Z_val) ^ kappaZero := by
      have hPQ_bound := hPQ Z_val H_eff (by linarith) hHeff_bounds.1 hHeff_bounds.2
      rw [hz_exp] at hPQ_bound
      refine sum_pq_L2_mass_aux (β := kappaZero) (Z_val := Z_val) (H_eff := H_eff)
        (K_pl := 6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) (C_pq := C_pq)
        hZ_pos (by linarith [hHeff_bounds.1]) (by positivity)
        (fun P hP => Nat.pos_of_ne_zero (hP_set P hP).1.1)
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q _ p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
        hPQ_bound
        (fun P hP q hq p hp => by
          have hcond2 : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ P2_set q := ⟨hP, hq, hp⟩
          simp only [L2_cell, hcond2]
          exact (h2_exists P hP q hq p hp).choose_spec.2.2)
    calc labelMass L0 + labelMass L1' + labelMass L2
        ≤ (K_r / δ) * S_P * (H_eff / Z_val) ^ kappaZero +
          (16 * K_r * (1 + C_m1)) * S_P * (H_eff / Z_val) ^ kappaZero +
          ((6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) * C_pq) * S_P * (H_eff / Z_val) ^ kappaZero :=
          add_le_add (add_le_add hM0 hM1_mass) hM2_mass
      _ = C_fix * S_P * (H_eff / Z_val) ^ kappaZero := by dsimp only [C_fix]; ring

/-! ### Section 4B: Cutoff-Difference Hölder Majorant (Majorant 2) & Small-Powerful Rough Majorant (Majorant 5) -/

/-- For any prime `p` and `0 ≤ H ≤ log p`, `1 + H ≤ 3 * min (log p) (1 + H)`. -/
private lemma one_add_le_three_min_log_prime {p : ℕ} {H : ℝ}
    (hp : p.Prime) (hH0 : 0 ≤ H) (hHp : H ≤ Real.log (p : ℝ)) :
    1 + H ≤ 3 * min (Real.log (p : ℝ)) (1 + H) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have he12 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by ring]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    have := Real.log_le_log (Real.exp_pos _) he12
    rwa [Real.log_exp] at this
  have hlogp : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) :=
    hlog2.trans (Real.log_le_log two_pos (by exact_mod_cast hp.two_le))
  by_cases hle : Real.log (p : ℝ) ≤ 1 + H
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right (le_of_not_ge hle)]; linarith

/-- Elementary calculus bound: for `0 < β < 1` and `0 < x ≤ 1`,
`x * (1 + max (log (1 / x)) 0) ≤ (1 + 1 / (1 - β)) * x ^ β`. -/
private lemma mul_one_add_log_inv_le_rpow {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (1 + max (Real.log (1 / x)) 0) ≤ (1 + 1 / (1 - β)) * x ^ β := by
  have h1β : 0 < 1 - β := by linarith
  have hinv_ge1 : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
  have hlog_nn : 0 ≤ Real.log (1 / x) := Real.log_nonneg hinv_ge1
  rw [max_eq_left hlog_nn]
  have hlog_le : Real.log (1 / x) ≤ (1 / (1 - β)) * x ^ (β - 1) := by
    have hpow_pos : 0 < (1 / x) ^ (1 - β) := Real.rpow_pos_of_pos (div_pos one_pos hx0) _
    have h1 : Real.log ((1 / x) ^ (1 - β)) ≤ (1 / x) ^ (1 - β) :=
      (Real.log_le_sub_one_of_pos hpow_pos).trans (by linarith)
    rw [Real.log_rpow (div_pos one_pos hx0)] at h1
    have h2 : (1 / x) ^ (1 - β) = x ^ (β - 1) := by
      rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]; congr 1; ring
    rw [h2] at h1
    calc Real.log (1 / x) = (1 / (1 - β)) * ((1 - β) * Real.log (1 / x)) := by field_simp [h1β.ne']
      _ ≤ (1 / (1 - β)) * x ^ (β - 1) := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one h1β.le)
  have hx_le_rpow : x ≤ x ^ β := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ x ^ β := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hβ1.le
  have hx_mul : x * x ^ (β - 1) = x ^ β := by
    calc x * x ^ (β - 1) = x ^ (1 : ℝ) * x ^ (β - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (β - 1)) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ β := by congr 1; ring
  calc x * (1 + Real.log (1 / x))
      ≤ x * (1 + (1 / (1 - β)) * x ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hx0.le
    _ = x + (1 / (1 - β)) * (x * x ^ (β - 1)) := by ring
    _ = x + (1 / (1 - β)) * x ^ β := by rw [hx_mul]
    _ ≤ x ^ β + (1 / (1 - β)) * x ^ β := by linarith
    _ = (1 + 1 / (1 - β)) * x ^ β := by ring

/-- Helper: for fixed `(P, p, q)` with `p < q ≤ z` and `0 ≤ H = (t - s) * L ≤ log p`,
combines `goodCoreBlock` and `badCoreBlock` over `e ∈ (rad P).divisors` for `lambdaExp X t - lambdaExp X s`. -/
private lemma pq_core_block_diff {c₁ c₂ C_bin_thr C_bin C_pld C_rk0 C_exp α : ℝ}
    {X a b P p q : ℕ} {s t : ℝ}
    (hs : BulkSetup c₁ c₂ C_bin_thr X)
    (hBin : ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → 1 ≤ A → A ≤ B → B ≤ 4 * A →
      C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) →
      ∑ m ∈ (Finset.Icc A B).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
        C_bin / Real.log (2 * u))
    (hCbin_pos : 0 < C_bin)
    (hPld : ∀ p' q' : ℕ, p'.Prime → q'.Prime → p' < q' → ∀ Z H : ℝ,
      (q' : ℝ) ≤ Z → 0 ≤ H → H ≤ Real.log (p' : ℝ) →
      ∑ A ∈ squarefreeOn ((Finset.Ioc q' ⌊Z⌋₊).filter Nat.Prime),
        (sWeight A / (A : ℝ)) * ((∫ u, |hingeDiff (p' * q' * A) H u|) + (∫ r, |hingeDiffDeriv (p' * q' * A) H r|)) ≤
      C_pld * (1 + H) * Real.log (q' : ℝ) * (Real.log Z / Real.log (q' : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2))
    (hRk : ∀ (q' : ℕ) (V_q T : ℝ), q'.Prime → Real.log (q' : ℝ) ≤ V_q → 1 ≤ T →
      ∑ D ∈ (squarefreeOn ((Finset.Ioc q' ⌊Real.exp V_q⌋₊).filter Nat.Prime)).filter (fun D : ℕ => T < (D : ℝ)),
        sWeight D / (D : ℝ) ≤ C_rk0 * (V_q / Real.log (q' : ℝ)) ^ 12 * Real.exp (-Real.log T / V_q))
    (hCrk_pos : 0 < C_rk0)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hExp : ∀ x : ℝ, 1 ≤ x → x ^ (12 * (1 - α)) * Real.exp (-100 * x ^ α) ≤ C_exp / x)
    (hab : IsBulkInterval X a b)
    (hP1 : 1 ≤ P) (hP_le : (P : ℝ) ≤ Real.log (X : ℝ) ^ 100)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqz : (q : ℝ) ≤ (X : ℝ) ^ (min (c₁ - 1 / 2) (1 - c₂) / 2000))
    (hs1 : c₁ ≤ s) (hst : s ≤ t) (ht2 : t ≤ c₂)
    (hH_le : (t - s) * Real.log (X : ℝ) ≤ Real.log (p : ℝ)) :
    let σ := min (c₁ - 1 / 2) (1 - c₂)
    let δ := σ / 2000
    let z := (X : ℝ) ^ δ
    let Z_val := δ * Real.log (X : ℝ)
    let β := (1 - α) * gammaZero
    let H := (t - s) * Real.log (X : ℝ)
    ∃ L_pq : List SieveLabel,
      (∀ ℓ ∈ L_pq, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
      (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
        Squarefree w → IsRough (q : ℝ) w →
        Nat.Coprime P (p * q * w) → Nat.Coprime (p * q) w →
        n = P * (p * q) * w →
        |lambdaExp X t n - lambdaExp X s n| ≤ evalLabels L_pq n) ∧
      labelMass L_pq ≤
        (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
          (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) *
          (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
          (Real.log (q : ℝ) / Z_val) ^ β *
          ((sWeight p / (p : ℝ)) * (1 + H)) := by
  intro σ δ z Z_val β H
  set L := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hLpos : 0 < L := by linarith [hs.L_ge200]
  have hH_nn : 0 ≤ H := mul_nonneg (sub_nonneg.mpr hst) hLpos.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlogq_le_Z : Real.log (q : ℝ) ≤ Z_val := by
    have h1 := Real.log_le_log hq_pos hqz
    rwa [Real.log_rpow hXpos] at h1
  set V_q : ℝ := Real.log (q : ℝ) ^ α * Z_val ^ (1 - α)
  set Z_q : ℝ := Real.exp V_q
  set S_q : Finset ℕ := (Finset.Ioc q ⌊Z_q⌋₊).filter Nat.Prime
  have hSq_prime : ∀ r ∈ S_q, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hT_log : Real.log ((X : ℝ) ^ (σ / 20)) = 100 * Z_val := by
    rw [Real.log_rpow hXpos]; dsimp only [Z_val, δ]; ring
  obtain ⟨hVq_lo, hVq_hi, hpl_scale, hrk_scale⟩ :=
    vq_scaling_bounds hα0 hα1 hlogq_pos hlogq_le_Z hT_log hExp
  have hZq_ge_q : (q : ℝ) ≤ Z_q := by
    have := Real.exp_le_exp.mpr hVq_lo; rwa [Real.exp_log hq_pos] at this
  have hP0 : P ≠ 0 := by omega
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hsq_pq : Squarefree (p * q) := (Nat.squarefree_mul hcop_pq).mpr ⟨hp.squarefree, hq.squarefree⟩
  have hcard_pq : 2 ≤ (p * q).primeFactors.card := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      Finset.card_union_of_disjoint (by simp [hpq.ne])]
    norm_num
  have hA_props : ∀ A ∈ squarefreeOn S_q, Squarefree (p * q * A) ∧ 2 ≤ (p * q * A).primeFactors.card ∧ 1 < p * q * A := by
    intro A hA
    have hA_info := (mem_squarefreeOn_iff hSq_prime).mp hA
    have hcop_pqA : Nat.Coprime (p * q) A := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine hp.coprime_iff_not_dvd.mpr fun hpd => ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hA_info.2.2 p hp hpd)).1).1; omega
      · refine hq.coprime_iff_not_dvd.mpr fun hqd => ?_
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hA_info.2.2 q hq hqd)).1).1; omega
    have hsq : Squarefree (p * q * A) := (Nat.squarefree_mul hcop_pqA).mpr ⟨hsq_pq, hA_info.2.1⟩
    have hsub : (p * q).primeFactors ⊆ (p * q * A).primeFactors :=
      Nat.primeFactors_mono ⟨A, rfl⟩ hsq.ne_zero
    have hcard : 2 ≤ (p * q * A).primeFactors.card := hcard_pq.trans (Finset.card_le_card hsub)
    have hgt1 : 1 < p * q * A := by
      have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA_info.1
      calc 1 < 2 * 2 * 1 := by norm_num
        _ ≤ p * q * A := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hA1
    exact ⟨hsq, hcard, hgt1⟩
  have he_blocks : ∀ e ∈ (rad P).divisors,
      ∃ L_e : List SieveLabel,
        (∀ ℓ ∈ L_e, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
        (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
          Squarefree w → IsRough (q : ℝ) w → n = P * (p * q) * w →
          ∀ A B : ℕ, w = A * B → A ∈ squarefreeOn S_q → IsRough Z_q B → 1 ≤ B →
          ((A : ℝ) ≤ (X : ℝ) ^ (σ / 5) →
            ∑ d ∈ B.divisors, |hingeDiff (p * q * A) H (s * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels L_e n) ∧
          ((X : ℝ) ^ (σ / 5) < (A : ℝ) →
            ∑ d ∈ w.divisors, |hingeDiff (p * q) H (s * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels L_e n)) ∧
        labelMass L_e ≤
          (sWeight P / (P : ℝ)) * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
            ((sWeight p / (p : ℝ)) * (1 + H)) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heP : e ≤ P := Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_divisors he).trans (rad_dvd hP0))
    obtain ⟨Lg, hLg_mod, hLg_maj, hLg_mass⟩ :=
      goodCoreBlock hs hBin hCbin_pos hab hP1 hP_le he1 heP hp hq hpq hqz hs1 hst ht2 hH_le hVq_lo hVq_hi
        (fun A => hingeDiff (p * q * A) H) (fun A => hingeDiffDeriv (p * q * A) H)
        (fun A _ => hingeDiff_continuous _ _)
        (fun A _ _ _ hxy => hingeDiff_sub_eq_integral _ _ hxy)
        (fun A hA => hingeDiff_integrable (hA_props A hA).1 (hA_props A hA).2.1 _)
        (fun A hA => hingeDiffDeriv_integrable (hA_props A hA).2.2 _)
        (fun A hA u hu => by
          rcases hu with hlt | hgt
          · exact hingeDiff_eq_zero_of_le_neg hH_nn hlt.le
          · exact hingeDiff_eq_zero_of_log_le (hA_props A hA).1 (hA_props A hA).2.1 hH_nn hgt.le)
    obtain ⟨Lb, hLb_mod, hLb_maj, hLb_mass⟩ :=
      badCoreBlock hs hBin hCbin_pos hab hP1 hP_le he1 heP hp hq hpq hqz hs1 hst ht2 hH_le hVq_lo hVq_hi
        (by linarith : 0 ≤ 2 * H) (hingeDiff (p * q) H) (abs_hingeDiff_two_prime_le hp hq hpq hH_nn)
        (fun u hu => by
          rcases hu with hlt | hgt
          · exact hingeDiff_eq_zero_of_le_neg hH_nn hlt.le
          · exact hingeDiff_eq_zero_of_log_le hsq_pq hcard_pq hH_nn hgt.le)
    refine ⟨Lg ++ Lb, ?_, ?_, ?_⟩
    · intro ℓ hℓ; rcases List.mem_append.mp hℓ with h1 | h2
      · exact hLg_mod ℓ h1
      · exact hLb_mod ℓ h2
    · intro n hnI w hw_sq hw_rough hn_eq A B hwAB hA_sq hB_rough hB1
      constructor
      · intro hA_le
        have hn_eq' : n = P * (p * q * A) * B := by rw [hn_eq, hwAB]; ring
        rw [evalLabels_append]
        exact (hLg_maj n hnI A B hA_sq hA_le hB_rough hB1 hn_eq').trans
          (le_add_of_nonneg_right (evalLabels_nonneg Lb n))
      · intro hA_gt
        rw [evalLabels_append]
        exact (hLb_maj n hnI w A hw_sq hw_rough ⟨B, hwAB⟩ hA_sq hA_gt hn_eq).trans
          (le_add_of_nonneg_left (evalLabels_nonneg Lg n))
    · rw [labelMass_append]
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hPl_bound := hPld p q hp hq hpq Z_q H hZq_ge_q hH_nn hH_le
      rw [Real.log_exp] at hPl_bound
      have hLg_le : labelMass Lg ≤
          (sWeight P / (P : ℝ)) * (6 * C_bin * C_pld) *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
            (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * (1 + H)) := by
        have hpre_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) * (6 * C_bin / V_q ^ 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sWeight_nonneg P) hP_pos.le)
            (div_nonneg (sWeight_nonneg p) hp_pos.le)) (div_nonneg (sWeight_nonneg q) hq_pos.le))
            (div_nonneg (mul_nonneg (by norm_num) hCbin_pos.le) (sq_nonneg V_q))
        have h1 := hLg_mass.trans (mul_le_mul_of_nonneg_left hPl_bound hpre_nn)
        refine h1.trans_eq ?_
        calc (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
              (6 * C_bin / V_q ^ 2) *
              (C_pld * (1 + H) * Real.log (q : ℝ) * (V_q / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2))
            = (sWeight P / (P : ℝ)) * (6 * C_bin * C_pld) * (sWeight q / (q : ℝ)) *
                ((1 / V_q ^ 2) * Real.log (q : ℝ) * (V_q / Real.log (q : ℝ)) ^ ((1 : ℝ) / 2 + Real.sqrt 2)) *
                ((sWeight p / (p : ℝ)) * (1 + H)) := by ring
          _ = (sWeight P / (P : ℝ)) * (6 * C_bin * C_pld) * (sWeight q / (q : ℝ)) *
                ((1 / Real.log (q : ℝ)) * (Real.log (q : ℝ) / Z_val) ^ β) *
                ((sWeight p / (p : ℝ)) * (1 + H)) := by rw [hpl_scale]
          _ = _ := by ring
      have hRk_bound := hRk q V_q ((X : ℝ) ^ (σ / 20)) hq hVq_lo (Real.one_le_rpow hX1 (by linarith [hs.σ_pos]))
      have hlogq_le_2q : Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log hq_pos (by linarith)
      have hdiv_q : 24 * C_bin / Real.log (2 * (q : ℝ)) ≤ 24 * C_bin / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hCbin_pos.le) hlogq_pos hlogq_le_2q
      have hCexp_nn : 0 ≤ C_exp := by
        have h1 := hExp 1 le_rfl; rw [div_one] at h1
        exact le_trans (mul_nonneg (by norm_num) (Real.exp_pos _).le) h1
      have hLb_le : labelMass Lb ≤
          (sWeight P / (P : ℝ)) * (48 * C_bin * C_rk0 * C_exp) *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
            (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * (1 + H)) := by
        have hpre_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
            (24 * C_bin / Real.log (2 * (q : ℝ))) * (2 * H) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sWeight_nonneg P) hP_pos.le)
            (div_nonneg (sWeight_nonneg p) hp_pos.le)) (div_nonneg (sWeight_nonneg q) hq_pos.le))
            (div_nonneg (mul_nonneg (by norm_num) hCbin_pos.le) (lt_of_lt_of_le hlogq_pos hlogq_le_2q).le))
            (by linarith)
        have hRk_le2 : C_rk0 * (V_q / Real.log (q : ℝ)) ^ 12 * Real.exp (-Real.log ((X : ℝ) ^ (σ / 20)) / V_q) ≤
            C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β := by
          calc C_rk0 * (V_q / Real.log (q : ℝ)) ^ 12 * Real.exp (-Real.log ((X : ℝ) ^ (σ / 20)) / V_q)
              = C_rk0 * ((V_q / Real.log (q : ℝ)) ^ (12 : ℕ) * Real.exp (-Real.log ((X : ℝ) ^ (σ / 20)) / V_q)) := by ring
            _ ≤ C_rk0 * (C_exp * (Real.log (q : ℝ) / Z_val) ^ β) := mul_le_mul_of_nonneg_left hrk_scale hCrk_pos.le
            _ = C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β := by ring
        have hA_nn : 0 ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) :=
          mul_nonneg (mul_nonneg (div_nonneg (sWeight_nonneg P) hP_pos.le)
            (div_nonneg (sWeight_nonneg p) hp_pos.le)) (div_nonneg (sWeight_nonneg q) hq_pos.le)
        have hRk_nn : 0 ≤ C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β :=
          mul_nonneg (mul_nonneg hCrk_pos.le hCexp_nn)
            (Real.rpow_nonneg (div_nonneg hlogq_pos.le (lt_of_lt_of_le hlogq_pos hlogq_le_Z).le) _)
        have h1 := hLb_mass.trans (mul_le_mul_of_nonneg_left (hRk_bound.trans hRk_le2) hpre_nn)
        have h2 : (24 * C_bin / Real.log (2 * (q : ℝ))) * (2 * H) ≤ (24 * C_bin / Real.log (q : ℝ)) * (2 * (1 + H)) :=
          mul_le_mul hdiv_q (by linarith) (by linarith) (div_nonneg (mul_nonneg (by norm_num) hCbin_pos.le) hlogq_pos.le)
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA_nn) hRk_nn
        calc labelMass Lb
            ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
                ((24 * C_bin / Real.log (2 * (q : ℝ))) * (2 * H)) *
                (C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β) := by linarith
          _ ≤ (sWeight P / (P : ℝ)) * (sWeight p / (p : ℝ)) * (sWeight q / (q : ℝ)) *
                ((24 * C_bin / Real.log (q : ℝ)) * (2 * (1 + H))) *
                (C_rk0 * C_exp * (Real.log (q : ℝ) / Z_val) ^ β) := h3
          _ = _ := by ring
      calc labelMass Lg + labelMass Lb
          ≤ (sWeight P / (P : ℝ)) * (6 * C_bin * C_pld) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
              (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * (1 + H)) +
            (sWeight P / (P : ℝ)) * (48 * C_bin * C_rk0 * C_exp) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) *
              (Real.log (q : ℝ) / Z_val) ^ β * ((sWeight p / (p : ℝ)) * (1 + H)) :=
            add_le_add hLg_le hLb_le
        _ = _ := by ring
  let L_of (e : ℕ) : List SieveLabel := if h : e ∈ (rad P).divisors then (he_blocks e h).choose else []
  have hL_of : ∀ e (he : e ∈ (rad P).divisors),
      (∀ ℓ ∈ L_of e, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
      (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
        Squarefree w → IsRough (q : ℝ) w → n = P * (p * q) * w →
        ∀ A B : ℕ, w = A * B → A ∈ squarefreeOn S_q → IsRough Z_q B → 1 ≤ B →
        ((A : ℝ) ≤ (X : ℝ) ^ (σ / 5) →
          ∑ d ∈ B.divisors, |hingeDiff (p * q * A) H (s * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels (L_of e) n) ∧
        ((X : ℝ) ^ (σ / 5) < (A : ℝ) →
          ∑ d ∈ w.divisors, |hingeDiff (p * q) H (s * L - Real.log ((e * d : ℕ) : ℝ))| ≤ evalLabels (L_of e) n)) ∧
      labelMass (L_of e) ≤
        (sWeight P / (P : ℝ)) * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) *
          (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
          ((sWeight p / (p : ℝ)) * (1 + H)) := fun e he => by
    simp only [L_of, he, ↓reduceDIte]; exact (he_blocks e he).choose_spec
  let L_pq := flatMapFinset (rad P).divisors L_of
  refine ⟨L_pq, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rw [mem_flatMapFinset] at hℓ; rcases hℓ with ⟨e, he, hℓ⟩
    exact (hL_of e he).1 ℓ hℓ
  · intro n hnI w hw_sq hw_rough hcop_P hcop_pqw hn_eq
    obtain ⟨A, B, hwAB, hA_sq, hB_sq, hB_rough, hcop_AB⟩ := factor_qrough_smooth_rough (Z := Z_q) hw_sq hw_rough
    have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB_sq.ne_zero
    rw [evalLabels_flatMapFinset]
    by_cases hA_le : (A : ℝ) ≤ (X : ℝ) ^ (σ / 5)
    · have hcop_PpqA : Nat.Coprime P (p * q * A) := hcop_P.coprime_dvd_right (by rw [hwAB]; exact ⟨B, by ring⟩)
      have hcop_PB : Nat.Coprime P B := hcop_P.coprime_dvd_right (by rw [hwAB]; exact ⟨p * q * A, by ring⟩)
      have hcop_pqAB : Nat.Coprime (p * q * A) B :=
        (hcop_pqw.coprime_dvd_right ⟨A, by rw [hwAB, mul_comm]⟩).mul_left hcop_AB
      have hn_eq' : n = P * (p * q * A) * B := by rw [hn_eq, hwAB]; ring
      rw [hn_eq', lambdaExp_sub_eq_sum_hingeDiff hs.X_ge1 hP0 (hA_props A hA_sq).1 hB_sq hcop_PpqA hcop_PB hcop_pqAB]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius e : ℝ)| * |∑ d ∈ B.divisors, (ArithmeticFunction.moebius d : ℝ) *
              hingeDiff (p * q * A) H (s * L - Real.log ((e * d : ℕ) : ℝ))|
          ≤ 1 * ∑ d ∈ B.divisors, |(ArithmeticFunction.moebius d : ℝ) *
              hingeDiff (p * q * A) H (s * L - Real.log ((e * d : ℕ) : ℝ))| :=
            mul_le_mul (abs_moebius_real_le_one e) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ ≤ ∑ d ∈ B.divisors, |hingeDiff (p * q * A) H (s * L - Real.log ((e * d : ℕ) : ℝ))| := by
            rw [one_mul]; refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_real_le_one d)
        _ ≤ evalLabels (L_of e) (P * (p * q * A) * B) := by
            rw [← hn_eq']; exact ((hL_of e he).2.1 n hnI w hw_sq hw_rough hn_eq A B hwAB hA_sq hB_rough hB1).1 hA_le
    · push Not at hA_le
      have hcop_Ppq : Nat.Coprime P (p * q) := hcop_P.coprime_dvd_right ⟨w, rfl⟩
      have hcop_Pw : Nat.Coprime P w := hcop_P.coprime_dvd_right ⟨p * q, mul_comm _ _⟩
      rw [hn_eq, lambdaExp_sub_eq_sum_hingeDiff hs.X_ge1 hP0 hsq_pq hw_sq hcop_Ppq hcop_Pw hcop_pqw]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius e : ℝ)| * |∑ d ∈ w.divisors, (ArithmeticFunction.moebius d : ℝ) *
              hingeDiff (p * q) H (s * L - Real.log ((e * d : ℕ) : ℝ))|
          ≤ 1 * ∑ d ∈ w.divisors, |(ArithmeticFunction.moebius d : ℝ) *
              hingeDiff (p * q) H (s * L - Real.log ((e * d : ℕ) : ℝ))| :=
            mul_le_mul (abs_moebius_real_le_one e) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ ≤ ∑ d ∈ w.divisors, |hingeDiff (p * q) H (s * L - Real.log ((e * d : ℕ) : ℝ))| := by
            rw [one_mul]; refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_real_le_one d)
        _ ≤ evalLabels (L_of e) (P * (p * q) * w) := by
            rw [← hn_eq]; exact ((hL_of e he).2.1 n hnI w hw_sq hw_rough hn_eq A B hwAB hA_sq hB_rough hB1).2 hA_le
  · rw [labelMass_flatMapFinset]
    calc ∑ e ∈ (rad P).divisors, labelMass (L_of e)
        ≤ ∑ _e ∈ (rad P).divisors,
            (sWeight P / (P : ℝ)) * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ((sWeight p / (p : ℝ)) * (1 + H)) :=
          Finset.sum_le_sum fun e he => (hL_of e he).2.2
      _ = ((rad P).divisors.card : ℝ) * ((sWeight P / (P : ℝ)) * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
              ((sWeight p / (p : ℝ)) * (1 + H))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring

/-- Small-shift regime (`s ≤ t` and `1 + (t - s) L ≤ δ L`) of the cutoff-difference Hölder majorant. -/
private lemma exists_diff_endpoint_majorant_small {c₁ c₂ ρ : ℝ}
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C_bin_thr : ℝ, 2 ≤ C_bin_thr ∧ ∃ C_d0 : ℝ, 0 < C_d0 ∧
      ∀ {X a b : ℕ} {s t : ℝ},
        BulkSetup c₁ c₂ C_bin_thr X →
        IsBulkInterval X a b →
        c₁ ≤ s → s ≤ t → t ≤ c₂ →
        1 + (t - s) * Real.log (X : ℝ) ≤ (min (c₁ - 1 / 2) (1 - c₂) / 2000) * Real.log (X : ℝ) →
        let σ := min (c₁ - 1 / 2) (1 - c₂)
        let δ := σ / 2000
        let z := (X : ℝ) ^ δ
        let L := Real.log (X : ℝ)
        ∃ L_maj : List SieveLabel,
          (∀ ℓ ∈ L_maj, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
          MajorizesOn L_maj
            (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then |lambdaExp X t n - lambdaExp X s n| else 0)
            (Finset.Icc a b) ∧
          labelMass L_maj ≤ C_d0 * (L⁻¹ + (t - s)) ^ ρ := by
  obtain ⟨C_bin_thr, hCthr, C_bin, hCbin_pos, hBin⟩ := one_form_rough_s_sum_bin
  obtain ⟨C_pl, hCpl_pos, hPl⟩ := weighted_plancherel_fixed
  obtain ⟨C_pld, hCpld_pos, hPld⟩ := weighted_plancherel_diff
  obtain ⟨C_rk0, hCrk_pos, hRk⟩ := rankin_large_core_bound
  obtain ⟨C_min, hCmin_pos, hMin⟩ := sum_prime_min_log_div_le
  obtain ⟨hγ0, hγ12⟩ := gammaZero_bounds
  set α : ℝ := (1 - ρ / gammaZero) / 2
  have hα0 : 0 < α := by
    have : ρ / gammaZero < 1 := (div_lt_one hγ0).mpr hρ1
    dsimp only [α]; linarith
  have hα1 : α < 1 := by
    have : 0 < ρ / gammaZero := div_pos hρ0 hγ0
    dsimp only [α]; linarith
  set β : ℝ := (1 - α) * gammaZero
  have hβ_eq : β = (gammaZero + ρ) / 2 := by
    dsimp only [β, α]; field_simp [hγ0.ne']; ring
  have hρ_lt_β : ρ < β := by rw [hβ_eq]; linarith
  have hβ_pos : 0 < β := lt_trans hρ0 hρ_lt_β
  have hβ_lt1 : β < 1 := by rw [hβ_eq]; linarith
  obtain ⟨C_exp, hCexp_pos, hExp⟩ := rpow_mul_exp_neg_rpow_le hα0 hα1 (c₀ := 100) (by norm_num)
  obtain ⟨C_pq, hCpq_pos, hPQ⟩ := sum_pq_prime_kernel_bound hβ_pos hβ_lt1
  set σ : ℝ := min (c₁ - 1 / 2) (1 - c₂)
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  set δ : ℝ := σ / 2000
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set K_r : ℝ := (2 : ℝ) ^ (2 / δ)
  have hKr_pos : 0 < K_r := Real.rpow_pos_of_pos two_pos _
  set K_pl : ℝ := 3 * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) +
    2 * (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp)
  have hKpl_pos : 0 < K_pl := by dsimp only [K_pl]; positivity
  set C_p : ℝ := max 1 powerfulSumConst
  have hCp_pos : 0 < C_p := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C_d0 : ℝ := (K_r + 32 * K_r * C_min * (1 + 1 / (1 - β)) + K_pl * C_pq) * C_p * (1 / δ) ^ ρ
  have hCd0_pos : 0 < C_d0 := by
    have : 0 < 1 - β := by linarith
    dsimp only [C_d0]; positivity
  refine ⟨C_bin_thr, hCthr, C_d0, hCd0_pos, fun {X a b s t} hs hab hs1 hst ht2 hH_small => ?_⟩
  intro σ' δ' z L
  set Z_val : ℝ := δ * L
  set H : ℝ := (t - s) * L
  set H' : ℝ := 1 + H
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hLpos : 0 < L := by linarith [hs.L_ge200]
  have hH_nn : 0 ≤ H := mul_nonneg (sub_nonneg.mpr hst) hLpos.le
  have hH'_ge1 : 1 ≤ H' := by dsimp only [H']; linarith
  have hH'_le_Z : H' ≤ Z_val := hH_small
  have hZ_ge4 : 4 ≤ Z_val := hs.hZ_ge4
  have hZ_pos : 0 < Z_val := by linarith
  have hz_ge16 : 16 ≤ z := hs.z_ge16
  have hlogz : Real.log z = Z_val := by dsimp only [z, Z_val, L]; rw [Real.log_rpow hXpos]
  have hlog2z : Z_val ≤ Real.log (2 * z) := by
    rw [← hlogz]; exact Real.log_le_log (by linarith) (by linarith)
  have hz_exp : Real.exp Z_val = z := by rw [← hlogz, Real.exp_log (by linarith)]
  have hRatio_eq : H' / Z_val = (1 / δ) * (L⁻¹ + (t - s)) := by
    dsimp only [H', H, Z_val]; field_simp [hδ_pos.ne', hLpos.ne']
  have hRatio_pos : 0 < H' / Z_val := div_pos (by linarith) hZ_pos
  have hRatio_le1 : H' / Z_val ≤ 1 := (div_le_one hZ_pos).mpr hH'_le_Z
  have hRatio_pow : (H' / Z_val) ^ β ≤ (1 / δ) ^ ρ * (L⁻¹ + (t - s)) ^ ρ := by
    calc (H' / Z_val) ^ β ≤ (H' / Z_val) ^ ρ :=
          Real.rpow_le_rpow_of_exponent_ge hRatio_pos hRatio_le1 hρ_lt_β.le
      _ = ((1 / δ) * (L⁻¹ + (t - s))) ^ ρ := by rw [hRatio_eq]
      _ = (1 / δ) ^ ρ * (L⁻¹ + (t - s)) ^ ρ :=
          Real.mul_rpow (div_nonneg zero_le_one hδ_pos.le) (add_nonneg (inv_nonneg.mpr hLpos.le) (sub_nonneg.mpr hst))
  let P_set : Finset ℕ := (Finset.Icc 1 ⌊L ^ 100⌋₊).filter IsPowerful
  have hP_set : ∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ L ^ 100 := by
    intro P hP
    rcases Finset.mem_filter.mp hP with ⟨hI, hPow⟩
    exact ⟨hPow, (show (P : ℝ) ≤ (⌊L ^ 100⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hI).2).trans
      (Nat.floor_le (pow_nonneg hLpos.le 100))⟩
  have hSP_le : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_p := by
    have h1 : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ powerfulTail 0 :=
      powerfulSum_rad_le_tail fun P hP => ⟨(hP_set P hP).1, Nat.pos_of_ne_zero (hP_set P hP).1.1⟩
    rw [powerfulTail_zero_eq] at h1
    exact h1.trans (le_max_right _ _)
  let P1_set : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  let Q_set : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  -- Case 0 labels
  let mkL0 (P : ℕ) : SieveLabel :=
    { k := max 1 P, u := z, w := ((rad P).divisors.card : ℝ) * K_r * H,
      hk := le_max_left _ _, hu := by linarith,
      hw := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le) hH_nn }
  let L0 : List SieveLabel := labelsOfFinset P_set mkL0
  -- Case 1 labels
  let mkL1 (P p : ℕ) : SieveLabel :=
    { k := max 1 (P * p), u := z, w := 4 * K_r * ((rad P).divisors.card : ℝ) * max 0 (min (Real.log (p : ℝ)) H),
      hk := le_max_left _ _, hu := by linarith,
      hw := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKr_pos.le) (Nat.cast_nonneg _)) (le_max_left 0 _) }
  let L1 : List SieveLabel := flatMapFinset P_set fun P => labelsOfFinset P1_set fun p => mkL1 P p
  -- Case 2 labels: if `H ≤ log p` use `pq_core_block_diff`, else concatenate two `pq_core_block_fixed` at `t` and `s`!
  have h2_exists : ∀ P ∈ P_set, ∀ q ∈ Q_set, ∀ p ∈ (Finset.range q).filter Nat.Prime,
      ∃ L_pq : List SieveLabel,
        (∀ ℓ ∈ L_pq, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
        (∀ n ∈ Finset.Icc a b, ∀ w : ℕ,
          Squarefree w → IsRough (q : ℝ) w → Nat.Coprime P (p * q * w) → Nat.Coprime (p * q) w →
          n = P * (p * q) * w → |lambdaExp X t n - lambdaExp X s n| ≤ evalLabels L_pq n) ∧
        labelMass L_pq ≤
          (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * K_pl *
            (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β *
            ((sWeight p / (p : ℝ)) * min (Real.log (p : ℝ)) H') := by
    intro P hP q hq p hp
    have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
    have hP_le : (P : ℝ) ≤ L ^ 100 := (hP_set P hP).2
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hqz : (q : ℝ) ≤ z := (show (q : ℝ) ≤ (⌊z⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans
      (Nat.floor_le (by linarith))
    have hpq : p < q := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqp.one_lt)
    have hpre_nn : 0 ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
        (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β * (sWeight p / (p : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) hP_pos.le)
        (div_nonneg (sWeight_nonneg q) (mul_nonneg hq_pos.le hlogq_pos.le)))
        (Real.rpow_nonneg (div_nonneg hlogq_pos.le hZ_pos.le) _))
        (div_nonneg (sWeight_nonneg p) hp_pos.le)
    by_cases hHp : H ≤ Real.log (p : ℝ)
    · obtain ⟨L_pq, hmod, hmaj, hmass⟩ :=
        pq_core_block_diff hs hBin hCbin_pos hPld hRk hCrk_pos hα0 hα1 hExp hab hP1 hP_le hpp hqp hpq hqz hs1 hst ht2 hHp
      refine ⟨L_pq, hmod, hmaj, ?_⟩
      have h13 : 1 + H ≤ 3 * min (Real.log (p : ℝ)) H' := one_add_le_three_min_log_prime hpp hH_nn hHp
      have hK_le : 3 * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) ≤ K_pl := by
        dsimp only [K_pl]
        have h2nn : 0 ≤ 2 * (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) := by positivity
        linarith
      have hmin_nn : 0 ≤ min (Real.log (p : ℝ)) H' := le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by linarith)
      have hmul1 : (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) * (1 + H) ≤ K_pl * min (Real.log (p : ℝ)) H' := by
        calc (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) * (1 + H)
            ≤ (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) * (3 * min (Real.log (p : ℝ)) H') :=
              mul_le_mul_of_nonneg_left h13 (by positivity)
          _ = (3 * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp)) * min (Real.log (p : ℝ)) H' := by ring
          _ ≤ K_pl * min (Real.log (p : ℝ)) H' := mul_le_mul_of_nonneg_right hK_le hmin_nn
      calc labelMass L_pq
          ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β * (sWeight p / (p : ℝ)) *
              ((6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) * (1 + H)) := by linarith
        _ ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
              (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β * (sWeight p / (p : ℝ)) *
              (K_pl * min (Real.log (p : ℝ)) H') := mul_le_mul_of_nonneg_left hmul1 hpre_nn
        _ = _ := by ring
    · push Not at hHp
      obtain ⟨Lt, hmod_t, hmaj_t, hmass_t⟩ :=
        pq_core_block_fixed hs hBin hCbin_pos hPl hCpl_pos hRk hCrk_pos hα0 hα1 hExp hab hP1 hP_le hpp hqp hpq hqz (hs1.trans hst) ht2
      obtain ⟨Ls, hmod_s, hmaj_s, hmass_s⟩ :=
        pq_core_block_fixed hs hBin hCbin_pos hPl hCpl_pos hRk hCrk_pos hα0 hα1 hExp hab hP1 hP_le hpp hqp hpq hqz hs1 (hst.trans ht2)
      refine ⟨Lt ++ Ls, ?_, ?_, ?_⟩
      · intro ℓ hℓ; rcases List.mem_append.mp hℓ with h1 | h2
        · exact hmod_t ℓ h1
        · exact hmod_s ℓ h2
      · intro n hnI w hw_sq hw_rough hcop_P hcop_pqw hn_eq
        rw [evalLabels_append]
        calc |lambdaExp X t n - lambdaExp X s n|
            ≤ |lambdaExp X t n| + |lambdaExp X s n| := abs_sub _ _
          _ ≤ evalLabels Lt n + evalLabels Ls n :=
              add_le_add (hmaj_t n hnI w hw_sq hw_rough hcop_P hcop_pqw hn_eq)
                (hmaj_s n hnI w hw_sq hw_rough hcop_P hcop_pqw hn_eq)
      · rw [labelMass_append]
        have hmin_eq : min (Real.log (p : ℝ)) H' = Real.log (p : ℝ) := min_eq_left (by dsimp only [H']; linarith)
        rw [hmin_eq]
        have hK_le : 2 * (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp) ≤ K_pl := by
          dsimp only [K_pl]
          have h1nn : 0 ≤ 3 * (6 * C_bin * C_pld + 48 * C_bin * C_rk0 * C_exp) := by positivity
          linarith
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
        calc labelMass Lt + labelMass Ls
            ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
                (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β * (sWeight p / (p : ℝ)) *
                ((2 * (6 * C_bin * C_pl + 24 * C_bin * C_rk0 * C_exp)) * Real.log (p : ℝ)) := by linarith
          _ ≤ (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) *
                (sWeight q / ((q : ℝ) * Real.log (q : ℝ))) * (Real.log (q : ℝ) / Z_val) ^ β * (sWeight p / (p : ℝ)) *
                (K_pl * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_le hlogp_nn) hpre_nn
          _ = _ := by ring
  let L2_cell (P q p : ℕ) : List SieveLabel :=
    if h : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ (Finset.range q).filter Nat.Prime
    then (h2_exists P h.1 q h.2.1 p h.2.2).choose else []
  let L2 : List SieveLabel :=
    flatMapFinset P_set fun P =>
      flatMapFinset Q_set fun q =>
        flatMapFinset ((Finset.range q).filter Nat.Prime) fun p => L2_cell P q p
  let L_maj := L0 ++ L1 ++ L2
  refine ⟨L_maj, ?_, ?_, ?_⟩
  · -- Part 1: Modulus & roughness bounds
    intro ℓ hℓ
    have hσ_le : σ ≤ 1 / 4 := hs.σ_le_quarter
    rcases List.mem_append.mp hℓ with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · rw [mem_labelsOfFinset] at h0; rcases h0 with ⟨P, hP, rfl⟩
        have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
        refine ⟨?_, le_rfl⟩
        dsimp only [mkL0]; rw [max_eq_right hP1]
        calc (P : ℝ) ≤ L ^ 100 := (hP_set P hP).2
          _ ≤ (X : ℝ) ^ (σ / 100) := hs.hL100
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      · rw [mem_flatMapFinset] at h1; rcases h1 with ⟨P, hP, h1⟩
        rw [mem_labelsOfFinset] at h1; rcases h1 with ⟨p, hp, rfl⟩
        have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hpz : (p : ℝ) ≤ z := (show (p : ℝ) ≤ (⌊z⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
          (Nat.floor_le (by linarith))
        refine ⟨?_, le_rfl⟩
        dsimp only [mkL1]; rw [max_eq_right (Nat.mul_le_mul hP1 hpp.one_le)]; push_cast
        calc (P : ℝ) * (p : ℝ) ≤ (X : ℝ) ^ (σ / 100) * (X : ℝ) ^ δ :=
              mul_le_mul ((hP_set P hP).2.trans hs.hL100) hpz (Nat.cast_nonneg p) (Real.rpow_nonneg hXpos.le _)
          _ = (X : ℝ) ^ (σ / 100 + δ) := (Real.rpow_add hXpos _ _).symm
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; linarith)
    · rw [mem_flatMapFinset] at h2; rcases h2 with ⟨P, hP, h2⟩
      rw [mem_flatMapFinset] at h2; rcases h2 with ⟨q, hq, h2⟩
      rw [mem_flatMapFinset] at h2; rcases h2 with ⟨p, hp, hℓ⟩
      have hcond : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ (Finset.range q).filter Nat.Prime := ⟨hP, hq, hp⟩
      simp only [L2_cell, hcond] at hℓ
      exact (h2_exists P hP q hq p hp).choose_spec.1 ℓ hℓ
  · -- Part 2: Majorization on `Icc a b`
    rw [majorizesOn_iff_evalLabels]
    intro n hnI
    split_ifs with hP_le100
    · set P := powerfulPart n
      set v := squarefreePart n
      have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) hab.1
      have hn1 : 1 ≤ n := by
        have h1 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
        exact_mod_cast (Nat.pos_of_ne_zero (by intro h0; rw [h0] at h1; simp at h1) : 1 ≤ n)
      have hn0 : n ≠ 0 := by omega
      have hP1 : 1 ≤ P := powerfulPart_pos n
      have hP0 : P ≠ 0 := by omega
      have hP_mem : P ∈ P_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hP1, Nat.le_floor hP_le100⟩, isPowerful_powerfulPart n⟩
      have hn_le2X : (n : ℝ) ≤ 2 * (X : ℝ) := (show (n : ℝ) ≤ (b : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hnI).2).trans hab.2.2.2
      have hPv : P * v = n := powerfulPart_mul_squarefreePart hn0
      have hv_sq : Squarefree v := squarefree_squarefreePart n
      have hcop_Pv : Nat.Coprime P v := coprime_powerfulPart_squarefreePart n
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv_sq.ne_zero
      have hv_le2X : (v : ℝ) ≤ 2 * (X : ℝ) :=
        (show (v : ℝ) ≤ (n : ℝ) from by exact_mod_cast Nat.le_of_dvd (by omega) ⟨P, by rw [← hPv, mul_comm]⟩).trans hn_le2X
      rw [evalLabels_append, evalLabels_append]
      rcases squarefree_classify_small_primes z hv_sq with hrough | ⟨p, b', hpp, hpz, hv_eq, hb_sq, hb_rough, hcop_pb⟩ | ⟨p, q, w, hpp, hqp, hpq, hqz, hv_eq, hw_sq, hw_rough, hcop_pq, hcop_pqw⟩
      · -- Case 0: `IsRough z v`
        have hcard_v : ((rad v).divisors.card : ℝ) ≤ K_r :=
          rad_divisors_card_le_two_rpow hs.hX_exp200 hδ_pos hv1 hv_le2X hrough
        have hrad_card : ((rad n).divisors.card : ℝ) = ((rad P).divisors.card : ℝ) * ((rad v).divisors.card : ℝ) := by
          have h1 : rad P * rad v = rad n := by
            rw [← rad_powerfulPart_mul_squarefreePart hn0]; congr 1; exact Nat.prod_primeFactors_of_squarefree hv_sq
          have hcop_r : Nat.Coprime (rad P) (rad v) :=
            (hcop_Pv.coprime_dvd_left (rad_dvd hP0)).coprime_dvd_right (rad_dvd hv_sq.ne_zero)
          rw [← h1, hcop_r.card_divisors_mul, Nat.cast_mul]
        have hlam_le : |lambdaExp X t n - lambdaExp X s n| ≤ ((rad P).divisors.card : ℝ) * K_r * H := by
          unfold lambdaExp
          rw [truncLambda_eq_sum_posPart (Real.rpow_pos_of_pos hXpos t),
              truncLambda_eq_sum_posPart (Real.rpow_pos_of_pos hXpos s),
              sum_moebius_divisors_eq_rad hn0, sum_moebius_divisors_eq_rad hn0,
              Real.log_rpow hXpos, Real.log_rpow hXpos, ← Finset.sum_sub_distrib]
          calc |∑ d ∈ (rad n).divisors, ((ArithmeticFunction.moebius d : ℝ) * max (t * L - Real.log (d : ℝ)) 0 -
                  (ArithmeticFunction.moebius d : ℝ) * max (s * L - Real.log (d : ℝ)) 0)|
              ≤ ∑ d ∈ (rad n).divisors, |(ArithmeticFunction.moebius d : ℝ) *
                  (max (t * L - Real.log (d : ℝ)) 0 - max (s * L - Real.log (d : ℝ)) 0)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => by ring_nf))
            _ ≤ ∑ _d ∈ (rad n).divisors, H := by
                refine Finset.sum_le_sum fun d _ => ?_
                rw [abs_mul]
                refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_real_le_one d)).trans ?_
                have hlip : |max (t * L - Real.log (d : ℝ)) 0 - max (s * L - Real.log (d : ℝ)) 0| ≤
                    |(t * L - Real.log (d : ℝ)) - (s * L - Real.log (d : ℝ))| := by
                  simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
                    linarith [le_abs_self ((t * L - Real.log (d : ℝ)) - (s * L - Real.log (d : ℝ))),
                              neg_le_abs ((t * L - Real.log (d : ℝ)) - (s * L - Real.log (d : ℝ)))]
                refine hlip.trans_eq ?_
                rw [show (t * L - Real.log (d : ℝ)) - (s * L - Real.log (d : ℝ)) = H by dsimp only [H]; ring,
                  abs_of_nonneg hH_nn]
            _ = ((rad n).divisors.card : ℝ) * H := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((rad P).divisors.card : ℝ) * ((rad v).divisors.card : ℝ) * H := by rw [hrad_card]
            _ ≤ ((rad P).divisors.card : ℝ) * K_r * H :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_v (Nat.cast_nonneg _)) hH_nn
        have hL0_ge : ((rad P).divisors.card : ℝ) * K_r * H ≤ evalLabels L0 n := by
          rw [evalLabels_labelsOfFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun P' _ => by split_ifs; exact (mkL0 P').hw; exact le_rfl) hP_mem)
          have hkdvd : (mkL0 P).k ∣ n := by dsimp only [mkL0]; rw [max_eq_right hP1]; exact ⟨v, hPv.symm⟩
          have hdiv : n / (mkL0 P).k = v := by dsimp only [mkL0]; rw [max_eq_right hP1, ← hPv, Nat.mul_div_right _ (by omega)]
          rw [ite_eq_left ⟨hkdvd, hdiv ▸ hrough⟩]
        linarith [evalLabels_nonneg L1 n, evalLabels_nonneg L2 n]
      · -- Case 1: `v = p * b'`, `p ≤ z`, `IsRough z b'`
        have hp_mem : p ∈ P1_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_floor hpz⟩, hpp⟩
        have hb1 : 1 ≤ b' := Nat.pos_of_ne_zero hb_sq.ne_zero
        have hb_le2X : (b' : ℝ) ≤ 2 * (X : ℝ) :=
          (show (b' : ℝ) ≤ (v : ℝ) from by exact_mod_cast Nat.le_of_dvd (by omega) ⟨p, by rw [hv_eq, mul_comm]⟩).trans hv_le2X
        have hcard_b : ((rad b').divisors.card : ℝ) ≤ K_r :=
          rad_divisors_card_le_two_rpow hs.hX_exp200 hδ_pos hb1 hb_le2X hb_rough
        have hnp_eq : n / p = P * b' := by
          have h1 : n = p * (P * b') := by rw [← hPv, hv_eq]; ring
          rw [h1, Nat.mul_div_right _ hpp.pos]
        have hrad_np : ((rad (n / p)).divisors.card : ℝ) = ((rad P).divisors.card : ℝ) * ((rad b').divisors.card : ℝ) := by
          have hcop_Pb : Nat.Coprime P b' := hcop_Pv.coprime_dvd_right ⟨p, by rw [hv_eq, mul_comm]⟩
          have h1 : rad P * rad b' = rad (P * b') := by
            have hsq_b : rad b' = b' := Nat.prod_primeFactors_of_squarefree hb_sq
            have hP_rad_cop : Nat.Coprime (rad P) (rad b') := (hcop_Pb.coprime_dvd_left (rad_dvd hP0)).coprime_dvd_right (rad_dvd hb_sq.ne_zero)
            unfold rad
            rw [Nat.primeFactors_mul hP0 hb_sq.ne_zero, Finset.prod_union hcop_Pb.disjoint_primeFactors]
          have hcop_r : Nat.Coprime (rad P) (rad b') :=
            (hcop_Pb.coprime_dvd_left (rad_dvd hP0)).coprime_dvd_right (rad_dvd hb_sq.ne_zero)
          rw [hnp_eq, ← h1, hcop_r.card_divisors_mul, Nat.cast_mul]
        have hp_dvd_n : p ∣ n := ⟨P * b', by rw [← hPv, hv_eq]; ring⟩
        have hlam_le : |lambdaExp X t n - lambdaExp X s n| ≤
            4 * K_r * ((rad P).divisors.card : ℝ) * max 0 (min (Real.log (p : ℝ)) H) := by
          have h1 := abs_lambdaExp_sub_le_of_prime_dvd (s := s) (t := t) hs.X_ge1 hn0 hpp hp_dvd_n
          rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h1
          have hmin_nn : 0 ≤ min (Real.log (p : ℝ)) H := le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) hH_nn
          rw [max_eq_right hmin_nn]
          calc |lambdaExp X t n - lambdaExp X s n|
              ≤ 4 * ((rad (n / p)).divisors.card : ℝ) * min (Real.log (p : ℝ)) H := h1
            _ = 4 * ((rad b').divisors.card : ℝ) * ((rad P).divisors.card : ℝ) * min (Real.log (p : ℝ)) H := by rw [hrad_np]; ring
            _ ≤ 4 * K_r * ((rad P).divisors.card : ℝ) * min (Real.log (p : ℝ)) H :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcard_b (by norm_num)) (Nat.cast_nonneg _)) hmin_nn
        have hL1_ge : 4 * K_r * ((rad P).divisors.card : ℝ) * max 0 (min (Real.log (p : ℝ)) H) ≤ evalLabels L1 n := by
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun P' _ => evalLabels_nonneg _ n) hP_mem)
          rw [evalLabels_labelsOfFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun p' _ => by split_ifs; exact (mkL1 P p').hw; exact le_rfl) hp_mem)
          have hprod1 : 1 ≤ P * p := Nat.mul_le_mul hP1 hpp.one_le
          have hn_fac : n = P * p * b' := by rw [← hPv, hv_eq]; ring
          have hkdvd : (mkL1 P p).k ∣ n := by dsimp only [mkL1]; rw [max_eq_right hprod1]; exact ⟨b', hn_fac⟩
          have hdiv : n / (mkL1 P p).k = b' := by dsimp only [mkL1]; rw [max_eq_right hprod1, hn_fac, Nat.mul_div_right _ (by omega)]
          rw [ite_eq_left ⟨hkdvd, hdiv ▸ hb_rough⟩]
        linarith [evalLabels_nonneg L0 n, evalLabels_nonneg L2 n]
      · -- Case 2: `v = p * q * w`, `p < q ≤ z`, `IsRough q w`
        have hq_mem : q ∈ Q_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, Nat.le_floor hqz⟩, hqp⟩
        have hp_mem : p ∈ (Finset.range q).filter Nat.Prime := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpq, hpp⟩
        have hL2_ge : |lambdaExp X t n - lambdaExp X s n| ≤ evalLabels L2 n := by
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun P' _ => evalLabels_nonneg _ n) hP_mem)
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun q' _ => evalLabels_nonneg _ n) hq_mem)
          rw [evalLabels_flatMapFinset]
          refine le_trans ?_ (Finset.single_le_sum (fun p' _ => evalLabels_nonneg _ n) hp_mem)
          have hcond2 : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ (Finset.range q).filter Nat.Prime := ⟨hP_mem, hq_mem, hp_mem⟩
          simp only [L2_cell, hcond2]
          have hn_eq : n = P * (p * q) * w := by rw [← hPv, hv_eq]; ring
          have hcop_Ppqw : Nat.Coprime P (p * q * w) := hv_eq ▸ hcop_Pv
          exact (h2_exists P hP_mem q hq_mem p hp_mem).choose_spec.2.1 n hnI w hw_sq hw_rough hcop_Ppqw hcop_pqw hn_eq
        linarith [evalLabels_nonneg L0 n, evalLabels_nonneg L1 n]
    · exact evalLabels_nonneg L_maj n
  · -- Part 3: Total label mass bound (`L0 + L1 + L2`)!
    rw [labelMass_append, labelMass_append]
    set S_P : ℝ := ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)
    have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun P _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
    have hRatio_le_β : H' / Z_val ≤ (H' / Z_val) ^ β := by
      calc H' / Z_val = (H' / Z_val) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (H' / Z_val) ^ β := Real.rpow_le_rpow_of_exponent_ge hRatio_pos hRatio_le1 hβ_lt1.le
    -- Mass of `L0`
    have hM0 : labelMass L0 ≤ K_r * S_P * (H' / Z_val) ^ β := by
      rw [labelMass_labelsOfFinset]
      have h0 : ∑ P ∈ P_set, (mkL0 P).w * sWeight (mkL0 P).k / (((mkL0 P).k : ℝ) * Real.log (2 * (mkL0 P).u)) ≤
          K_r * S_P * (H / Z_val) := by
        rw [show K_r * S_P * (H / Z_val) = ∑ P ∈ P_set, K_r * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * (H / Z_val) by
          rw [← Finset.sum_mul, ← Finset.mul_sum]]
        refine Finset.sum_le_sum fun P hP => ?_
        have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
        have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
        dsimp only [mkL0]; rw [max_eq_right hP1]
        calc ((rad P).divisors.card : ℝ) * K_r * H * sWeight P / ((P : ℝ) * Real.log (2 * z))
            ≤ ((rad P).divisors.card : ℝ) * K_r * H * sWeight P / ((P : ℝ) * Z_val) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le) hH_nn) (sWeight_nonneg P))
                (mul_pos hP_pos hZ_pos) (mul_le_mul_of_nonneg_left hlog2z hP_pos.le)
          _ = K_r * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) * (H / Z_val) := by ring
      have hH_le_H' : H / Z_val ≤ (H' / Z_val) ^ β :=
        (div_le_div_of_nonneg_right (by dsimp only [H']; linarith) hZ_pos.le).trans hRatio_le_β
      exact h0.trans (mul_le_mul_of_nonneg_left hH_le_H' (mul_nonneg hKr_pos.le hSP_nn))
    -- Mass of `L1` via `sum_prime_min_log_div_le` + `mul_one_add_log_inv_le_rpow`
    have hM1_sum : (1 / Z_val) * ∑ p ∈ P1_set, sWeight p * min (Real.log (p : ℝ)) H / (p : ℝ) ≤
        8 * C_min * (1 + 1 / (1 - β)) * (H' / Z_val) ^ β := by
      set q_cap : ℕ := ⌊z⌋₊ + 1
      have hqcap_ge2 : 2 ≤ q_cap := by
        have : 16 ≤ ⌊z⌋₊ := Nat.le_floor hz_ge16; omega
      have hsub1 : P1_set ⊆ (Finset.range q_cap).filter Nat.Prime := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hI).2), hpp⟩
      have hsum1 : ∑ p ∈ P1_set, sWeight p * min (Real.log (p : ℝ)) H / (p : ℝ) ≤
          4 * ∑ p ∈ (Finset.range q_cap).filter Nat.Prime, min (Real.log (p : ℝ)) H' / (p : ℝ) := by
        calc ∑ p ∈ P1_set, sWeight p * min (Real.log (p : ℝ)) H / (p : ℝ)
            ≤ ∑ p ∈ P1_set, 4 * (min (Real.log (p : ℝ)) H' / (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpp : p.Prime := (Finset.mem_filter.mp hp).2
              have hmin_nn : 0 ≤ min (Real.log (p : ℝ)) H := le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) hH_nn
              have hmin_le : min (Real.log (p : ℝ)) H ≤ min (Real.log (p : ℝ)) H' :=
                min_le_min_left _ (by dsimp only [H']; linarith)
              calc sWeight p * min (Real.log (p : ℝ)) H / (p : ℝ)
                  ≤ 4 * min (Real.log (p : ℝ)) H' / (p : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul (sWeight_prime_le_four hpp) hmin_le hmin_nn (by norm_num)) (Nat.cast_nonneg p)
                _ = 4 * (min (Real.log (p : ℝ)) H' / (p : ℝ)) := by ring
          _ = 4 * ∑ p ∈ P1_set, min (Real.log (p : ℝ)) H' / (p : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * ∑ p ∈ (Finset.range q_cap).filter Nat.Prime, min (Real.log (p : ℝ)) H' / (p : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun p hp _ => by
                have hpp : p.Prime := (Finset.mem_filter.mp hp).2
                exact div_nonneg (le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by linarith)) (Nat.cast_nonneg p)) (by norm_num)
      have hmin_b := (hMin q_cap hqcap_ge2 H' hH'_ge1).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hCmin_pos.le)
      have hlog_qcap : Real.log (q_cap : ℝ) ≤ 2 * Z_val := by
        have hq_le_2z : (q_cap : ℝ) ≤ 2 * z := by
          have : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
          dsimp only [q_cap]; push_cast; linarith
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_log two_pos (Real.exp_one_gt_d9.le.trans' (by norm_num : (2 : ℝ) ≤ 2.7182818283))
          rwa [Real.log_exp] at this
        calc Real.log (q_cap : ℝ) ≤ Real.log (2 * z) := Real.log_le_log (by exact_mod_cast (by omega : 0 < q_cap)) hq_le_2z
          _ = Real.log 2 + Real.log z := Real.log_mul two_pos.ne' (by linarith)
          _ ≤ 2 * Z_val := by rw [hlogz]; linarith
      set x : ℝ := H' / (2 * Z_val)
      have hx0 : 0 < x := div_pos (by linarith) (by linarith)
      have hx1 : x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hlog_div : Real.log (Real.log (q_cap : ℝ) / H') ≤ Real.log (1 / x) := by
        have hqpos : 0 < Real.log (q_cap : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q_cap))
        refine Real.log_le_log (div_pos hqpos (by linarith)) ?_
        rw [show 1 / x = 2 * Z_val / H' by dsimp only [x]; field_simp [hZ_pos.ne', (by linarith : H' ≠ 0)]]
        exact div_le_div_of_nonneg_right hlog_qcap (by linarith)
      have hcalc_x := mul_one_add_log_inv_le_rpow hβ_pos hβ_lt1 hx0 hx1
      have hx_rpow_le : x ^ β ≤ (H' / Z_val) ^ β :=
        Real.rpow_le_rpow hx0.le (div_le_div_of_nonneg_left (by linarith) hZ_pos (by linarith)) hβ_pos.le
      calc (1 / Z_val) * ∑ p ∈ P1_set, sWeight p * min (Real.log (p : ℝ)) H / (p : ℝ)
          ≤ (1 / Z_val) * (4 * (C_min * (H' * (1 + max (Real.log (Real.log (q_cap : ℝ) / H')) 0)))) :=
            mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hmin_b (by norm_num))) (div_nonneg zero_le_one hZ_pos.le)
        _ ≤ (1 / Z_val) * (4 * (C_min * (H' * (1 + max (Real.log (1 / x)) 0)))) := by
            have hmax_le : 1 + max (Real.log (Real.log (q_cap : ℝ) / H')) 0 ≤ 1 + max (Real.log (1 / x)) 0 := by
              have := max_le_max_right (0 : ℝ) hlog_div; linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmax_le (by linarith)) hCmin_pos.le)
              (by norm_num)) (div_nonneg zero_le_one hZ_pos.le)
        _ = 8 * C_min * (x * (1 + max (Real.log (1 / x)) 0)) := by dsimp only [x]; field_simp [hZ_pos.ne']; ring
        _ ≤ 8 * C_min * ((1 + 1 / (1 - β)) * x ^ β) := mul_le_mul_of_nonneg_left hcalc_x (by positivity)
        _ ≤ 8 * C_min * ((1 + 1 / (1 - β)) * (H' / Z_val) ^ β) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hx_rpow_le (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))))
              (mul_nonneg (by norm_num) hCmin_pos.le)
        _ = 8 * C_min * (1 + 1 / (1 - β)) * (H' / Z_val) ^ β := by ring
    have hM1 : labelMass L1 ≤ (32 * K_r * C_min * (1 + 1 / (1 - β))) * S_P * (H' / Z_val) ^ β := by
      have h1 := sum_L1_mass_aux (K_c := 4 * K_r) (Z_val := Z_val) (z := z)
        (P_set := P_set) (P1_set := P1_set)
        (g := fun p => min (Real.log (p : ℝ)) H) (mkL1 := mkL1)
        (mul_nonneg (by norm_num) hKr_pos.le) hZ_pos hlog2z
        (fun P hP => Nat.pos_of_ne_zero (hP_set P hP).1.1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => le_min (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) hH_nn)
        (fun P hP p hp => by
          have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (hP_set P hP).1.1
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          have hmin_nn : 0 ≤ min (Real.log (p : ℝ)) H := le_min (Real.log_nonneg (by exact_mod_cast hpp.one_le)) hH_nn
          exact ⟨max_eq_right (Nat.mul_le_mul hP1 hpp.one_le), rfl, by
            dsimp only [mkL1]; rw [max_eq_right hmin_nn]⟩)
      calc labelMass L1
          ≤ (4 * K_r) * S_P * ((1 / Z_val) * ∑ p ∈ P1_set, sWeight p * min (Real.log (p : ℝ)) H / (p : ℝ)) := h1
        _ ≤ (4 * K_r) * S_P * (8 * C_min * (1 + 1 / (1 - β)) * (H' / Z_val) ^ β) :=
            mul_le_mul_of_nonneg_left hM1_sum (mul_nonneg (mul_nonneg (by norm_num) hKr_pos.le) hSP_nn)
        _ = (32 * K_r * C_min * (1 + 1 / (1 - β))) * S_P * (H' / Z_val) ^ β := by ring
    -- Mass of `L2` via `sum_pq_L2_mass_aux`
    have hM2 : labelMass L2 ≤ (K_pl * C_pq) * S_P * (H' / Z_val) ^ β := by
      have hPQ_bound := hPQ Z_val H' (by linarith) hH'_ge1 hH'_le_Z
      rw [hz_exp] at hPQ_bound
      refine sum_pq_L2_mass_aux (β := β) (Z_val := Z_val) (H_eff := H') (K_pl := K_pl) (C_pq := C_pq)
        hZ_pos (by linarith) hKpl_pos.le
        (fun P hP => Nat.pos_of_ne_zero (hP_set P hP).1.1)
        (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun _ _ => Finset.Subset.refl _)
        hPQ_bound
        (fun P hP q hq p hp => by
          have hcond2 : P ∈ P_set ∧ q ∈ Q_set ∧ p ∈ (Finset.range q).filter Nat.Prime := ⟨hP, hq, hp⟩
          simp only [L2_cell, hcond2]
          exact (h2_exists P hP q hq p hp).choose_spec.2.2)
    have hsum_coeff_nn : 0 ≤ K_r + 32 * K_r * C_min * (1 + 1 / (1 - β)) + K_pl * C_pq := by
      have : 0 < 1 - β := by linarith
      positivity
    calc labelMass L0 + labelMass L1 + labelMass L2
        ≤ (K_r + 32 * K_r * C_min * (1 + 1 / (1 - β)) + K_pl * C_pq) * S_P * (H' / Z_val) ^ β := by linarith
      _ ≤ (K_r + 32 * K_r * C_min * (1 + 1 / (1 - β)) + K_pl * C_pq) * C_p * ((1 / δ) ^ ρ * (L⁻¹ + (t - s)) ^ ρ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSP_le hsum_coeff_nn) hRatio_pow
            (Real.rpow_nonneg hRatio_pos.le _) (mul_nonneg hsum_coeff_nn hCp_pos.le)
      _ = C_d0 * (L⁻¹ + (t - s)) ^ ρ := by dsimp only [C_d0]; ring

/-- **Cutoff-Difference Hölder Endpoint Majorant (Majorant 2):**
For every compact `[c₁, c₂] ⊂ (1/2, 1)` and every exponent `0 < ρ < γ₀ = 3/2 - √2`,
majorizes `|λ_t(n) - λ_s(n)|` on every bulk interval `Icc a b` (for `powerfulPart n ≤ L^100`)
with label mass `≤ C_diff * (L⁻¹ + |t - s|)^ρ`. -/
theorem exists_diff_endpoint_majorant {c₁ c₂ ρ : ℝ}
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < gammaZero) :
    ∃ C_bin_thr : ℝ, 2 ≤ C_bin_thr ∧ ∃ C_diff : ℝ, 0 < C_diff ∧
      ∀ {X a b : ℕ} {s t : ℝ},
        BulkSetup c₁ c₂ C_bin_thr X →
        IsBulkInterval X a b →
        c₁ ≤ s → s ≤ c₂ → c₁ ≤ t → t ≤ c₂ →
        let σ := min (c₁ - 1 / 2) (1 - c₂)
        let δ := σ / 2000
        let z := (X : ℝ) ^ δ
        let L := Real.log (X : ℝ)
        ∃ L_maj : List SieveLabel,
          (∀ ℓ ∈ L_maj, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
          MajorizesOn L_maj
            (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then |lambdaExp X t n - lambdaExp X s n| else 0)
            (Finset.Icc a b) ∧
          labelMass L_maj ≤ C_diff * (L⁻¹ + |t - s|) ^ ρ := by
  obtain ⟨C_thr1, hC1, C_fix, hCfix_pos, hFix⟩ := exists_fixed_endpoint_majorant hc1 hc12 hc2
  obtain ⟨C_thr2, hC2, C_d0, hCd0_pos, hDiff0⟩ := exists_diff_endpoint_majorant_small hc1 hc12 hc2 hρ0 hρ1
  set σ : ℝ := min (c₁ - 1 / 2) (1 - c₂)
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  set δ : ℝ := σ / 2000
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set C_p : ℝ := max 1 powerfulSumConst
  let C_bin_thr : ℝ := max C_thr1 C_thr2
  let C_diff : ℝ := max C_d0 (2 * C_fix * C_p * (2 / δ) ^ ρ)
  have hCdiff_pos : 0 < C_diff := lt_of_lt_of_le hCd0_pos (le_max_left _ _)
  -- Helper proving the ordered case `s ≤ t`
  have hordered : ∀ {X a b : ℕ} {s t : ℝ},
      BulkSetup c₁ c₂ C_bin_thr X → IsBulkInterval X a b →
      c₁ ≤ s → s ≤ t → t ≤ c₂ →
      let z := (X : ℝ) ^ δ
      let L := Real.log (X : ℝ)
      ∃ L_maj : List SieveLabel,
        (∀ ℓ ∈ L_maj, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
        MajorizesOn L_maj
          (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then |lambdaExp X t n - lambdaExp X s n| else 0)
          (Finset.Icc a b) ∧
        labelMass L_maj ≤ C_diff * (L⁻¹ + (t - s)) ^ ρ := by
    intro X a b s t hs hab hs1 hst ht2 z L
    have hs1_setup : BulkSetup c₁ c₂ C_thr1 X :=
      ⟨hs.hc1, hs.hc12, hs.hc2, hC1, hs.hX_exp200, hs.hZ_ge4, hs.hL100, hs.hL110,
       (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hs.hCbin⟩
    have hs2_setup : BulkSetup c₁ c₂ C_thr2 X :=
      ⟨hs.hc1, hs.hc12, hs.hc2, hC2, hs.hX_exp200, hs.hZ_ge4, hs.hL100, hs.hL110,
       (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hs.hCbin⟩
    have hLpos : 0 < L := by linarith [hs.L_ge200]
    by_cases hsmall : 1 + (t - s) * L ≤ δ * L
    · obtain ⟨Lm, hmod, hmaj, hmass⟩ := hDiff0 hs2_setup hab hs1 hst ht2 hsmall
      refine ⟨Lm, hmod, hmaj, hmass.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (add_nonneg (inv_nonneg.mpr hLpos.le) (sub_nonneg.mpr hst)) _)
    · push Not at hsmall
      -- Large shift: `|t - s| ≥ δ / 2`, so concatenate two `O(1)` Full-Hinge majorants at `t` and `s`!
      let P_set : Finset ℕ := (Finset.Icc 1 ⌊L ^ 100⌋₊).filter IsPowerful
      have hP_set : ∀ P ∈ P_set, IsPowerful P ∧ (P : ℝ) ≤ L ^ 100 := fun P hP =>
        ⟨(Finset.mem_filter.mp hP).2,
         (show (P : ℝ) ≤ (⌊L ^ 100⌋₊ : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hP).1).2).trans
           (Nat.floor_le (pow_nonneg hLpos.le 100))⟩
      obtain ⟨Lt, hmod_t, hmaj_t, hmass_t⟩ := hFix (Y := 2) false P_set hs1_setup hab (hs1.trans hst) ht2 hP_set (fun h => Bool.noConfusion h)
      obtain ⟨Ls, hmod_s, hmaj_s, hmass_s⟩ := hFix (Y := 2) false P_set hs1_setup hab hs1 (hst.trans ht2) hP_set (fun h => Bool.noConfusion h)
      refine ⟨Lt ++ Ls, ?_, ?_, ?_⟩
      · intro ℓ hℓ; rcases List.mem_append.mp hℓ with h1 | h2
        · exact hmod_t ℓ h1
        · exact hmod_s ℓ h2
      · rw [majorizesOn_iff_evalLabels]
        intro n hnI
        rw [evalLabels_append]
        split_ifs with hPle
        · have hP_mem : powerfulPart n ∈ P_set :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨powerfulPart_pos n, Nat.le_floor hPle⟩, isPowerful_powerfulPart n⟩
          have ht_pt := hmaj_t n hnI
          have hs_pt := hmaj_s n hnI
          simp only [hP_mem, true_and, true_or, ↓reduceIte] at ht_pt hs_pt
          exact (abs_sub _ _).trans (add_le_add ht_pt hs_pt)
        · exact add_nonneg (evalLabels_nonneg Lt n) (evalLabels_nonneg Ls n)
      · rw [labelMass_append]
        have hZ_ge4 : 4 ≤ δ * L := hs.hZ_ge4
        have hZ_pos : 0 < δ * L := by linarith
        have h1_ratio : (σ / 2000 * Real.log (X : ℝ) / (σ / 2000 * Real.log (X : ℝ))) ^ kappaZero = 1 := by
          rw [div_self hZ_pos.ne', Real.one_rpow]
        simp only [Bool.false_eq_true, ↓reduceIte, h1_ratio, mul_one] at hmass_t hmass_s
        have hSP_le : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_p := by
          have h1 := powerfulSum_rad_le_tail (M := 0) (S := P_set) fun P hP => ⟨(hP_set P hP).1, Nat.pos_of_ne_zero (hP_set P hP).1.1⟩
          rw [powerfulTail_zero_eq] at h1; exact h1.trans (le_max_right _ _)
        have hts_ge : δ / 2 ≤ L⁻¹ + (t - s) := by
          have h1 : (δ / 2) * L ≤ (t - s) * L := by linarith
          have h2 : δ / 2 ≤ t - s := le_of_mul_le_mul_right h1 hLpos
          linarith [inv_nonneg.mpr hLpos.le]
        have hone_le : 1 ≤ (2 / δ) ^ ρ * (L⁻¹ + (t - s)) ^ ρ := by
          rw [← Real.mul_rpow (div_nonneg (by norm_num) hδ_pos.le) (add_nonneg (inv_nonneg.mpr hLpos.le) (sub_nonneg.mpr hst))]
          refine Real.one_le_rpow ?_ hρ0.le
          calc (1 : ℝ) = (2 / δ) * (δ / 2) := by field_simp [hδ_pos.ne']
            _ ≤ (2 / δ) * (L⁻¹ + (t - s)) := mul_le_mul_of_nonneg_left hts_ge (div_nonneg (by norm_num) hδ_pos.le)
        have hmass_tot : labelMass Lt + labelMass Ls ≤ 2 * C_fix * C_p := by
          have h1 : labelMass Lt + labelMass Ls ≤ 2 * (C_fix * ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) := by linarith
          have h2 : C_fix * ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_fix * C_p :=
            mul_le_mul_of_nonneg_left hSP_le hCfix_pos.le
          linarith
        have hCp_nn : 0 ≤ 2 * C_fix * C_p := mul_nonneg (mul_nonneg (by norm_num) hCfix_pos.le) (le_trans zero_le_one (le_max_left _ _))
        calc labelMass Lt + labelMass Ls
            ≤ 2 * C_fix * C_p * 1 := by linarith
          _ ≤ 2 * C_fix * C_p * ((2 / δ) ^ ρ * (L⁻¹ + (t - s)) ^ ρ) := mul_le_mul_of_nonneg_left hone_le hCp_nn
          _ = (2 * C_fix * C_p * (2 / δ) ^ ρ) * (L⁻¹ + (t - s)) ^ ρ := by ring
          _ ≤ C_diff * (L⁻¹ + (t - s)) ^ ρ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg (add_nonneg (inv_nonneg.mpr hLpos.le) (sub_nonneg.mpr hst)) _)
  refine ⟨C_bin_thr, hC1.trans (le_max_left _ _), C_diff, hCdiff_pos, fun {X a b s t} hs hab hs1 hs2 ht1 ht2 => ?_⟩
  intro σ' δ' z L
  by_cases hst : s ≤ t
  · obtain ⟨Lm, hmod, hmaj, hmass⟩ := hordered hs hab hs1 hst ht2
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact ⟨Lm, hmod, hmaj, hmass⟩
  · have hts : t ≤ s := le_of_not_ge hst
    obtain ⟨Lm, hmod, hmaj, hmass⟩ := hordered hs hab ht1 hts hs2
    refine ⟨Lm, hmod, ?_, ?_⟩
    · intro n hn; have h := hmaj n hn; simpa only [abs_sub_comm] using h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hmass

/-- **Small Nontrivial Powerful + Rough Endpoint Majorant (Majorant 5):**
For fixed `M : ℕ` and `ε > 0`, majorizes `|λ_t(n)|` on `1 < powerfulPart n ≤ M ∧ IsRough (X^ε) (squarefreePart n)`
with label mass `≤ C_{M, ε} / log X`! -/
theorem exists_small_powerful_rough_majorant {c₁ c₂ ε : ℝ} (M : ℕ)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) (hε : 0 < ε) :
    ∃ X_sm : ℝ, Real.exp 200 ≤ X_sm ∧ ∃ C_sm : ℝ, 0 < C_sm ∧
      ∀ {X a b : ℕ} {t : ℝ},
        X_sm ≤ (X : ℝ) →
        IsBulkInterval X a b →
        c₁ ≤ t → t ≤ c₂ →
        let σ := min (c₁ - 1 / 2) (1 - c₂)
        let δ := σ / 2000
        let z := (X : ℝ) ^ δ
        let L := Real.log (X : ℝ)
        ∃ L_maj : List SieveLabel,
          (∀ ℓ ∈ L_maj, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
          MajorizesOn L_maj
            (fun n => if 1 < powerfulPart n ∧ powerfulPart n ≤ M ∧ IsRough ((X : ℝ) ^ ε) (squarefreePart n)
                      then |lambdaExp X t n| else 0)
            (Finset.Icc a b) ∧
          labelMass L_maj ≤ C_sm / L := by
  set σ : ℝ := min (c₁ - 1 / 2) (1 - c₂)
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  have hσ_le : σ ≤ 1 / 4 := by
    have h1 : σ ≤ c₁ - 1 / 2 := min_le_left _ _
    have h2 : σ ≤ 1 - c₂ := min_le_right _ _
    linarith
  set δ : ℝ := σ / 2000
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set ε' : ℝ := min ε δ
  have hε'_pos : 0 < ε' := lt_min hε hδ_pos
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_δ : ε' ≤ δ := min_le_right _ _
  set K_r : ℝ := (2 : ℝ) ^ (2 / ε')
  have hKr_pos : 0 < K_r := Real.rpow_pos_of_pos two_pos _
  set L_M : ℝ := max 1 (Real.log ((max 2 M : ℕ) : ℝ))
  have hLM_pos : 0 < L_M := lt_of_lt_of_le one_pos (le_max_left _ _)
  set C_p : ℝ := max 1 powerfulSumConst
  have hCp_pos : 0 < C_p := lt_of_lt_of_le one_pos (le_max_left _ _)
  let X_sm : ℝ := max (Real.exp 200) (max ((M : ℝ) ^ (4 : ℕ) + 1) (Real.exp (2 / ε')))
  let C_sm : ℝ := K_r * L_M * C_p / ε'
  refine ⟨X_sm, le_max_left _ _, C_sm, by dsimp only [C_sm]; positivity, fun {X a b t} hX hab _ _ => ?_⟩
  intro σ' δ' z L
  have hX_exp200 : Real.exp 200 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 200) hX_exp200
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (200 : ℝ)]
  have hL200 : 200 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 200) hX_exp200; rwa [Real.log_exp] at this
  have hLpos : 0 < L := by linarith
  have hX_eps'_ge1 : 1 ≤ (X : ℝ) ^ ε' := Real.one_le_rpow hX1 hε'_pos.le
  have hX_eps'_le_z : (X : ℝ) ^ ε' ≤ z := Real.rpow_le_rpow_of_exponent_le hX1 hε'_le_δ
  have hM_le_X : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) := by
    have hM4 : (M : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hX; linarith
    have hM_le14 : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (M : ℝ) = ((M : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg M) 4) hM4 (by norm_num)
    exact hM_le14.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  let P_set : Finset ℕ := (Finset.Ioc 1 M).filter IsPowerful
  let mkLab (P : ℕ) : SieveLabel :=
    { k := max 1 P, u := (X : ℝ) ^ ε', w := ((rad P).divisors.card : ℝ) * K_r * L_M,
      hk := le_max_left _ _, hu := hX_eps'_ge1,
      hw := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le) hLM_pos.le }
  let L_maj := labelsOfFinset P_set mkLab
  refine ⟨L_maj, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rw [mem_labelsOfFinset] at hℓ; rcases hℓ with ⟨P, hP, rfl⟩
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hP).1
    dsimp only [mkLab]; rw [max_eq_right (by omega : 1 ≤ P)]
    exact ⟨(show (P : ℝ) ≤ (M : ℝ) from by exact_mod_cast hI.2).trans hM_le_X, hX_eps'_le_z⟩
  · rw [majorizesOn_iff_evalLabels]
    intro n hnI
    split_ifs with hcond
    · rcases hcond with ⟨hP_gt1, hP_leM, hrough_ε⟩
      set P := powerfulPart n
      set v := squarefreePart n
      have hP_mem : P ∈ P_set := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hP_gt1, hP_leM⟩, isPowerful_powerfulPart n⟩
      have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by positivity) hab.1
      have hn1 : 1 ≤ n := by
        have h1 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
        exact_mod_cast (Nat.pos_of_ne_zero (by intro h0; rw [h0] at h1; simp at h1) : 1 ≤ n)
      have hn0 : n ≠ 0 := by omega
      have hPv : P * v = n := powerfulPart_mul_squarefreePart hn0
      have hv_sq : Squarefree v := squarefree_squarefreePart n
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv_sq.ne_zero
      have hcop_Pv : Nat.Coprime P v := coprime_powerfulPart_squarefreePart n
      have hn_le2X : (n : ℝ) ≤ 2 * (X : ℝ) := (show (n : ℝ) ≤ (b : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hnI).2).trans hab.2.2.2
      have hv_le2X : (v : ℝ) ≤ 2 * (X : ℝ) :=
        (show (v : ℝ) ≤ (n : ℝ) from by exact_mod_cast Nat.le_of_dvd (by omega) ⟨P, by rw [← hPv, mul_comm]⟩).trans hn_le2X
      have hrough_ε' : IsRough ((X : ℝ) ^ ε') v := fun p hp hpv =>
        lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 hε'_le_ε) (hrough_ε p hp hpv)
      have hcard_v : ((rad v).divisors.card : ℝ) ≤ K_r :=
        rad_divisors_card_le_two_rpow hX_exp200 hε'_pos hv1 hv_le2X hrough_ε'
      have hrad_card : ((rad n).divisors.card : ℝ) = ((rad P).divisors.card : ℝ) * ((rad v).divisors.card : ℝ) := by
        have h1 : rad P * rad v = rad n := by
          rw [← rad_powerfulPart_mul_squarefreePart hn0]; congr 1; exact Nat.prod_primeFactors_of_squarefree hv_sq
        have hcop_r : Nat.Coprime (rad P) (rad v) :=
          (hcop_Pv.coprime_dvd_left (rad_dvd (by omega))).coprime_dvd_right (rad_dvd hv_sq.ne_zero)
        rw [← h1, hcop_r.card_divisors_mul, Nat.cast_mul]
      obtain ⟨r, hrp, hrP⟩ := Nat.exists_prime_and_dvd (by omega : P ≠ 1)
      have hrn : r ∣ n := hrP.trans ⟨v, hPv.symm⟩
      have hlogr : Real.log (r : ℝ) ≤ L_M := by
        have hr_le : r ≤ max 2 M := (Nat.le_of_dvd (by omega) hrP).trans (hP_leM.trans (le_max_right 2 M))
        exact (Real.log_le_log (by exact_mod_cast hrp.pos) (by exact_mod_cast hr_le)).trans (le_max_right _ _)
      have hlam_le : |lambdaExp X t n| ≤ ((rad P).divisors.card : ℝ) * K_r * L_M := by
        have h1 := abs_truncLambda_le_of_prime_dvd (Real.rpow_pos_of_pos hXpos t) hn0 hrp hrn
        calc |lambdaExp X t n| ≤ Real.log (r : ℝ) * ((rad n).divisors.card : ℝ) := h1
          _ = ((rad P).divisors.card : ℝ) * ((rad v).divisors.card : ℝ) * Real.log (r : ℝ) := by rw [hrad_card]; ring
          _ ≤ ((rad P).divisors.card : ℝ) * K_r * L_M :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcard_v (Nat.cast_nonneg _)) hlogr
                (Real.log_nonneg (by exact_mod_cast hrp.one_le)) (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le)
      rw [evalLabels_labelsOfFinset]
      refine hlam_le.trans (le_trans ?_ (Finset.single_le_sum (fun P' _ => by split_ifs; exact (mkLab P').hw; exact le_rfl) hP_mem))
      have hkdvd : (mkLab P).k ∣ n := by dsimp only [mkLab]; rw [max_eq_right (by omega : 1 ≤ P)]; exact ⟨v, hPv.symm⟩
      have hdiv : n / (mkLab P).k = v := by dsimp only [mkLab]; rw [max_eq_right (by omega : 1 ≤ P), ← hPv, Nat.mul_div_right _ (by omega)]
      rw [ite_eq_left ⟨hkdvd, hdiv ▸ hrough_ε'⟩]
    · exact evalLabels_nonneg L_maj n
  · rw [labelMass_labelsOfFinset]
    have hlog_ge : ε' * L ≤ Real.log (2 * (X : ℝ) ^ ε') := by
      have h1 : Real.log ((X : ℝ) ^ ε') = ε' * L := Real.log_rpow hXpos ε'
      rw [← h1]; exact Real.log_le_log (Real.rpow_pos_of_pos hXpos _) (by linarith)
    have hSP_le : ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ C_p := by
      have h1 := powerfulSum_rad_le_tail (M := 0) (S := P_set) fun P hP =>
        ⟨(Finset.mem_filter.mp hP).2, Nat.pos_of_ne_zero (Finset.mem_filter.mp hP).2.1⟩
      rw [powerfulTail_zero_eq] at h1; exact h1.trans (le_max_right _ _)
    calc ∑ P ∈ P_set, (mkLab P).w * sWeight (mkLab P).k / (((mkLab P).k : ℝ) * Real.log (2 * (mkLab P).u))
        ≤ ∑ P ∈ P_set, (K_r * L_M / (ε' * L)) * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (Finset.mem_filter.mp hP).2.1
          have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
          dsimp only [mkLab]; rw [max_eq_right hP1]
          calc ((rad P).divisors.card : ℝ) * K_r * L_M * sWeight P / ((P : ℝ) * Real.log (2 * (X : ℝ) ^ ε'))
              ≤ ((rad P).divisors.card : ℝ) * K_r * L_M * sWeight P / ((P : ℝ) * (ε' * L)) :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKr_pos.le) hLM_pos.le) (sWeight_nonneg P))
                  (mul_pos hP_pos (mul_pos hε'_pos hLpos))
                  (mul_le_mul_of_nonneg_left hlog_ge hP_pos.le)
            _ = (K_r * L_M / (ε' * L)) * (((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ)) := by ring
      _ = (K_r * L_M / (ε' * L)) * ∑ P ∈ P_set, ((rad P).divisors.card : ℝ) * sWeight P / (P : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (K_r * L_M / (ε' * L)) * C_p :=
          mul_le_mul_of_nonneg_left hSP_le (div_nonneg (mul_nonneg hKr_pos.le hLM_pos.le) (mul_nonneg hε'_pos.le hLpos.le))
      _ = C_sm / L := by dsimp only [C_sm]; ring

/-! ### Section 5: Bilinear Dyadic Correlation Bound -/

/-- **Bilinear Dyadic Endpoint Correlation Theorem:**
Combines `dyadicCover` (`EndpointHelpers.lean`), `bilinear_label_bound` (`SelbergSieve.lean`),
and any pair of bulk endpoint sieve majorants `(M₁, M₂)` plus a tail bound `T_tail` to bound
`∑_{1 ≤ n ≤ X} W₁(n) * W₂((n + h).toNat) ≤ 128 |h| s(2|h|) X M₁ M₂ + T_tail`. -/
theorem bilinear_endpoint_correlation {c₁ c₂ : ℝ} (h : ℤ) (hh : h ≠ 0)
    (hc1 : (1 : ℝ) / 2 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1) :
    ∃ X₀ : ℝ, Real.exp 200 ≤ X₀ ∧
      ∀ {X : ℕ} {W₁ W₂ : ℕ → ℝ} {M₁ M₂ T_tail : ℝ},
        X₀ ≤ (X : ℝ) →
        0 ≤ M₁ → 0 ≤ M₂ →
        (∀ n ∈ Finset.Icc 1 X, 0 ≤ W₁ n) →
        (∀ n ∈ Finset.Icc 1 X, 0 ≤ W₂ ((n : ℤ) + h).toNat) →
        (let L := Real.log (X : ℝ)
         let N_lo := Nat.ceil ((X : ℝ) / L ^ 10)
         let bulk (n : ℕ) : Prop :=
           N_lo ≤ n ∧ 0 < (n : ℤ) + h ∧
           (powerfulPart n : ℝ) ≤ L ^ 100 ∧
           (powerfulPart ((n : ℤ) + h).toNat : ℝ) ≤ L ^ 100
         ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ bulk n),
           W₁ n * W₂ ((n : ℤ) + h).toNat ≤ T_tail) →
        (∀ a b : ℕ, IsBulkInterval X a b →
          let σ := min (c₁ - 1 / 2) (1 - c₂)
          let z := (X : ℝ) ^ (σ / 2000)
          let L := Real.log (X : ℝ)
          ∃ L₁ : List SieveLabel,
            (∀ ℓ ∈ L₁, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
            MajorizesOn L₁ (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then W₁ n else 0) (Finset.Icc a b) ∧
            labelMass L₁ ≤ M₁) →
        (∀ a b : ℕ, IsBulkInterval X a b →
          let σ := min (c₁ - 1 / 2) (1 - c₂)
          let z := (X : ℝ) ^ (σ / 2000)
          let L := Real.log (X : ℝ)
          ∃ L₂ : List SieveLabel,
            (∀ ℓ ∈ L₂, (ℓ.k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) ∧ ℓ.u ≤ z) ∧
            MajorizesOn L₂ (fun n => if (powerfulPart n : ℝ) ≤ L ^ 100 then W₂ n else 0) (Finset.Icc a b) ∧
            labelMass L₂ ≤ M₂) →
        ∑ n ∈ Finset.Icc 1 X, W₁ n * W₂ ((n : ℤ) + h).toNat ≤
          128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) * M₁ * M₂ + T_tail := by
  obtain ⟨C_two_thr, hCtwo, hBilin⟩ := bilinear_label_bound
  set C_bi_thr : ℝ := max C_two_thr (4 * (h.natAbs : ℝ) + 16)
  have hCbi_ge2 : 2 ≤ C_bi_thr := hCtwo.trans (le_max_left _ _)
  obtain ⟨X₀, hX₀_exp, hBulk⟩ := exists_bulkSetup_threshold hc1 hc12 hc2 hCbi_ge2
  refine ⟨X₀, hX₀_exp, fun {X W₁ W₂ M₁ M₂ T_tail} hX hM1 hM2 hW1_nn hW2_nn hTail hMaj1 hMaj2 => ?_⟩
  have hs : BulkSetup c₁ c₂ C_bi_thr X := hBulk X hX
  set σ : ℝ := min (c₁ - 1 / 2) (1 - c₂)
  set δ : ℝ := σ / 2000
  set z : ℝ := (X : ℝ) ^ δ
  set L : ℝ := Real.log (X : ℝ)
  set N_lo : ℕ := Nat.ceil ((X : ℝ) / L ^ 10)
  have hσ_pos : 0 < σ := hs.σ_pos
  have hσ_le : σ ≤ 1 / 4 := hs.σ_le_quarter
  have hXpos : (0 : ℝ) < (X : ℝ) := hs.X_pos
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hs.X_ge1
  have hL200 : 200 ≤ L := hs.L_ge200
  have hLpos : 0 < L := by linarith
  have hz_ge16 : 16 ≤ z := hs.z_ge16
  have hL10_le : L ^ 10 ≤ (X : ℝ) ^ (σ / 100) :=
    (pow_le_pow_right₀ (by linarith) (by norm_num : 10 ≤ 100)).trans hs.hL100
  have hCbi_le : 100 * C_bi_thr ≤ (X : ℝ) ^ (σ / 100) := hs.hCbin
  have hCtwo_le : C_two_thr ≤ (X : ℝ) ^ (σ / 100) := by
    have : C_two_thr ≤ 100 * C_bi_thr := by
      have : C_two_thr ≤ C_bi_thr := le_max_left _ _; linarith
    exact this.trans hCbi_le
  have hh_le : 4 * (h.natAbs : ℝ) + 16 ≤ (X : ℝ) ^ (σ / 100) := by
    have : 4 * (h.natAbs : ℝ) + 16 ≤ 100 * C_bi_thr := by
      have : 4 * (h.natAbs : ℝ) + 16 ≤ C_bi_thr := le_max_right _ _; linarith [hCbi_ge2]
    exact this.trans hCbi_le
  have hX_div_L10_ge : (X : ℝ) ^ (1 - σ / 100) ≤ (X : ℝ) / L ^ 10 := by
    rw [Real.rpow_sub hXpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hXpos.le (pow_pos hLpos 10) hL10_le
  have h4h_le_Nlo : 4 * (h.natAbs : ℝ) + 16 ≤ (N_lo : ℝ) := by
    calc 4 * (h.natAbs : ℝ) + 16 ≤ (X : ℝ) ^ (σ / 100) := hh_le
      _ ≤ (X : ℝ) ^ (1 - σ / 100) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ ≤ (X : ℝ) / L ^ 10 := hX_div_L10_ge
      _ ≤ (N_lo : ℝ) := Nat.le_ceil _
  have hNlo_ge2 : 2 ≤ N_lo := by
    have h1 : (2 : ℝ) ≤ (N_lo : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h.natAbs]
    exact_mod_cast h1
  have h2Nlo_le_X : 2 * N_lo ≤ X := by
    have hL10_ge8 : 8 ≤ L ^ 10 := by
      calc (8 : ℝ) ≤ 200 ^ 10 := by norm_num
        _ ≤ L ^ 10 := pow_le_pow_left₀ (by norm_num) hL200 10
    have hNlo_le : (N_lo : ℝ) ≤ (X : ℝ) / 8 + 1 := by
      have h1 : (N_lo : ℝ) < (X : ℝ) / L ^ 10 + 1 := Nat.ceil_lt_add_one (div_nonneg hXpos.le (pow_nonneg hLpos.le 10))
      have h2 : (X : ℝ) / L ^ 10 ≤ (X : ℝ) / 8 := div_le_div_of_nonneg_left hXpos.le (by norm_num) hL10_ge8
      linarith
    have hX_ge8 : (8 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (200 : ℝ), hs.hX_exp200]
    have h2N : (2 * N_lo : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast h2N
  -- Split `Finset.Icc 1 X` into `bulk` and `¬ bulk`!
  let bulk (n : ℕ) : Prop :=
    N_lo ≤ n ∧ 0 < (n : ℤ) + h ∧
    (powerfulPart n : ℝ) ≤ L ^ 100 ∧
    (powerfulPart ((n : ℤ) + h).toNat : ℝ) ≤ L ^ 100
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) bulk]
  refine add_le_add ?_ hTail
  -- Bound the bulk sum by truncating `W₁, W₂` to `powerfulPart ≤ L^100` on `Icc N_lo X`!
  let W₁' (n : ℕ) : ℝ := if (powerfulPart n : ℝ) ≤ L ^ 100 then W₁ n else 0
  let W₂' (m : ℕ) : ℝ := if (powerfulPart m : ℝ) ≤ L ^ 100 then W₂ m else 0
  have hbulk_le_Icc : ∑ n ∈ (Finset.Icc 1 X).filter bulk, W₁ n * W₂ ((n : ℤ) + h).toNat ≤
      ∑ n ∈ Finset.Icc N_lo X, W₁' n * W₂' ((n : ℤ) + h).toNat := by
    have hsub : (Finset.Icc 1 X).filter bulk ⊆ Finset.Icc N_lo X := fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hI, hB⟩
      exact Finset.mem_Icc.mpr ⟨hB.1, (Finset.mem_Icc.mp hI).2⟩
    calc ∑ n ∈ (Finset.Icc 1 X).filter bulk, W₁ n * W₂ ((n : ℤ) + h).toNat
        = ∑ n ∈ (Finset.Icc 1 X).filter bulk, W₁' n * W₂' ((n : ℤ) + h).toNat := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hB := (Finset.mem_filter.mp hn).2
          simp only [W₁', W₂', hB.2.2.1, hB.2.2.2, ↓reduceIte]
      _ ≤ ∑ n ∈ Finset.Icc N_lo X, W₁' n * W₂' ((n : ℤ) + h).toNat := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
          have h1n : N_lo ≤ n := (Finset.mem_Icc.mp hn).1
          have hn1X : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hn).2⟩
          refine mul_nonneg ?_ ?_
          · dsimp only [W₁']; split_ifs; exact hW1_nn n hn1X; exact le_rfl
          · dsimp only [W₂']; split_ifs; exact hW2_nn n hn1X; exact le_rfl
  refine hbulk_le_Icc.trans ?_
  -- Apply `dyadicCover N_lo X` and `bilinear_label_bound` on each dyadic block `(a, b)`!
  obtain ⟨hiv_props, hdy_sum, hdy_len⟩ := dyadicCoverAux_props X N_lo X hNlo_ge2 h2Nlo_le_X (Nat.sub_le X N_lo)
  rw [hdy_sum]
  set C_h : ℝ := 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs)
  have hCh_nn : 0 ≤ C_h := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sWeight_nonneg _)
  have hblock : ∀ iv ∈ dyadicCoverAux X N_lo X,
      ∑ n ∈ Finset.Icc iv.1 iv.2, W₁' n * W₂' ((n : ℤ) + h).toNat ≤
        C_h * ((iv.2 - iv.1 + 1 : ℕ) : ℝ) * M₁ * M₂ := by
    intro iv hiv
    obtain ⟨ha_ge, hb_le, hab_le, hb5a, hlen_ge⟩ := hiv_props iv hiv
    set a := iv.1
    set b := iv.2
    have ha_ge_X : (X : ℝ) / L ^ 10 ≤ (a : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ha_ge)
    have hab_bulk : IsBulkInterval X a b :=
      ⟨(div_le_div_of_nonneg_left hXpos.le (pow_pos hLpos 10) (by linarith [pow_pos hLpos 10])).trans ha_ge_X,
       hab_le, by exact_mod_cast (by omega : b ≤ 8 * a), by exact_mod_cast (by omega : b ≤ 2 * X)⟩
    have hh_le_a : 4 * (h.natAbs : ℝ) + 16 ≤ (a : ℝ) := h4h_le_Nlo.trans (by exact_mod_cast ha_ge)
    have hpos_shift : ∀ n ∈ Finset.Icc a b, 0 < (n : ℤ) + h := by
      intro n hn
      have han : a ≤ n := (Finset.mem_Icc.mp hn).1
      have hha : 4 * h.natAbs + 16 ≤ a := by exact_mod_cast hh_le_a
      omega
    -- Shifted interval `[a', b']` is also a valid `IsBulkInterval X a' b'`!
    set a' : ℕ := ((a : ℤ) + h).toNat
    set b' : ℕ := ((b : ℤ) + h).toNat
    have ha'_cast : (a' : ℤ) = (a : ℤ) + h := Int.toNat_of_nonneg (hpos_shift a (Finset.left_mem_Icc.mpr hab_le)).le
    have hb'_cast : (b' : ℤ) = (b : ℤ) + h := Int.toNat_of_nonneg (hpos_shift b (Finset.right_mem_Icc.mpr hab_le)).le
    have hab'_bulk : IsBulkInterval X a' b' := by
      have hha : 4 * h.natAbs + 16 ≤ a := by exact_mod_cast hh_le_a
      have ha'_ge : 3 * a ≤ 4 * a' := by omega
      have hb'_le : 4 * b' ≤ 21 * a := by omega
      have ha'_X : (X : ℝ) / (8 * L ^ 10) ≤ (a' : ℝ) := by
        have h1 : (3 : ℝ) / 4 * (a : ℝ) ≤ (a' : ℝ) := by
          have h34 : (3 : ℝ) * (a : ℝ) ≤ 4 * (a' : ℝ) := by exact_mod_cast ha'_ge
          linarith
        have h2 : (X : ℝ) / (8 * L ^ 10) ≤ (3 : ℝ) / 4 * ((X : ℝ) / L ^ 10) := by
          calc (X : ℝ) / (8 * L ^ 10) = (1 : ℝ) / 8 * ((X : ℝ) / L ^ 10) := by ring
            _ ≤ (3 : ℝ) / 4 * ((X : ℝ) / L ^ 10) :=
                mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hXpos.le (pow_nonneg hLpos.le 10))
        exact h2.trans ((mul_le_mul_of_nonneg_left ha_ge_X (by norm_num)).trans h1)
      have hb'_8a' : (b' : ℝ) ≤ 8 * (a' : ℝ) := by
        have : b' ≤ 8 * a' := by omega
        exact_mod_cast this
      have hb'_2X : (b' : ℝ) ≤ 2 * (X : ℝ) := by
        have : b' ≤ 2 * X := by omega
        exact_mod_cast this
      exact ⟨ha'_X, by omega, hb'_8a', hb'_2X⟩
    obtain ⟨L₁, hL1_mod, hL1_maj, hL1_mass⟩ := hMaj1 a b hab_bulk
    obtain ⟨L₂, hL2_mod, hL2_maj, hL2_mass⟩ := hMaj2 a' b' hab'_bulk
    have hL2_img : MajorizesOn L₂ W₂' ((Finset.Icc a b).image (fun n : ℕ => ((n : ℤ) + h).toNat)) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
      have hm_mem : ((n : ℤ) + h).toNat ∈ Finset.Icc a' b' := by
        have hpos_n := hpos_shift n hn
        have hn_cast : ((((n : ℤ) + h).toNat : ℕ) : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hpos_n.le
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact hL2_maj _ hm_mem
    have hlen_cond : C_two_thr * ((X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) * (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2)) *
        (max z 2) ^ 100 ≤ ((b - a + 1 : ℕ) : ℝ) := by
      rw [max_eq_left (by linarith : (2 : ℝ) ≤ z)]
      have hz100 : z ^ (100 : ℕ) = (X : ℝ) ^ (σ / 20) := by
        dsimp only [z, δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
      have hK_prod : (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) * (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) = (X : ℝ) ^ (1 - σ) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      calc C_two_thr * ((X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2) * (X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2)) * z ^ (100 : ℕ)
          ≤ (X : ℝ) ^ (σ / 100) * (X : ℝ) ^ (1 - σ) * (X : ℝ) ^ (σ / 20) := by
            rw [hK_prod, hz100]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCtwo_le (Real.rpow_nonneg hXpos.le _)) (Real.rpow_nonneg hXpos.le _)
        _ = (X : ℝ) ^ (σ / 100 + (1 - σ) + σ / 20) := by simp only [← Real.rpow_add hXpos]
        _ ≤ (X : ℝ) ^ (1 - σ / 100) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ ≤ (X : ℝ) / L ^ 10 := hX_div_L10_ge
        _ ≤ (a : ℝ) := ha_ge_X
        _ ≤ ((b - a + 1 : ℕ) : ℝ) := by exact_mod_cast hlen_ge
    have hbi := hBilin h hh a b ((X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2)) ((X : ℝ) ^ ((1 : ℝ) / 2 - σ / 2)) z
      W₁' W₂' L₁ L₂ hab_le (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hXpos.le _) (by linarith) hpos_shift
      (fun n hn => by
        have han : a ≤ n := (Finset.mem_Icc.mp hn).1
        have hn1X : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hn).2.trans hb_le⟩
        dsimp only [W₁']; split_ifs; exact hW1_nn n hn1X; exact le_rfl)
      (fun n hn => by
        have han : a ≤ n := (Finset.mem_Icc.mp hn).1
        have hn1X : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hn).2.trans hb_le⟩
        dsimp only [W₂']; split_ifs; exact hW2_nn n hn1X; exact le_rfl)
      hL1_maj hL2_img hL1_mod hL2_mod hlen_cond
    calc ∑ n ∈ Finset.Icc a b, W₁' n * W₂' ((n : ℤ) + h).toNat
        ≤ C_h * ((b - a + 1 : ℕ) : ℝ) * labelMass L₁ * labelMass L₂ := hbi
      _ ≤ C_h * ((b - a + 1 : ℕ) : ℝ) * M₁ * M₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL1_mass (mul_nonneg hCh_nn (Nat.cast_nonneg _)))
            hL2_mass (labelMass_nonneg L₂) (mul_nonneg (mul_nonneg hCh_nn (Nat.cast_nonneg _)) hM1)
  have hlist_le : ∀ (L_iv : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℝ), (∀ iv ∈ L_iv, f iv ≤ g iv) →
      (L_iv.map f).sum ≤ (L_iv.map g).sum := by
    intro L_iv f g hfg
    induction L_iv with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))
  have hlist_mul : ∀ (L_iv : List (ℕ × ℕ)) (c : ℝ) (g : ℕ × ℕ → ℕ),
      (L_iv.map fun iv => c * (g iv : ℝ)).sum = c * ((L_iv.map g).sum : ℝ) := by
    intro L_iv c g
    induction L_iv with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; ring
  calc ((dyadicCoverAux X N_lo X).map fun iv => ∑ n ∈ Finset.Icc iv.1 iv.2, W₁' n * W₂' ((n : ℤ) + h).toNat).sum
      ≤ ((dyadicCoverAux X N_lo X).map fun iv => (C_h * M₁ * M₂) * ((iv.2 - iv.1 + 1 : ℕ) : ℝ)).sum :=
        hlist_le _ _ _ fun iv hiv => (hblock iv hiv).trans_eq (by ring)
    _ = (C_h * M₁ * M₂) * (((dyadicCoverAux X N_lo X).map fun iv => (iv.2 - iv.1 + 1 : ℕ)).sum : ℝ) :=
        hlist_mul _ _ _
    _ = (C_h * M₁ * M₂) * ((X - N_lo + 1 : ℕ) : ℝ) := by rw [hdy_len]
    _ ≤ (C_h * M₁ * M₂) * (X : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : X - N_lo + 1 ≤ X)) (mul_nonneg (mul_nonneg hCh_nn hM1) hM2)
    _ = 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * (X : ℝ) * M₁ * M₂ := by dsimp only [C_h]; ring

end TruncatedMangoldtHolder
