import TruncatedMangoldtHolder.Defs

/-!
# Elementary Arithmetic Tools

This module establishes the purely elementary arithmetic bounds needed by the Selberg sieve,
weighted Plancherel estimates, and tail bounds:

1. **Properties of `sWeight k = (k / φ(k))²`:** positivity, `1 ≤ s(k)`, prime bound
   `s(p) ≤ 1 + 6/p ≤ 4`, submultiplicativity `s(m * n) ≤ s(m) * s(n)`, squarefree divisor
   expansion `s(m) = ∑_{f ∣ m} cWeight f`, and summability `∑ cWeight f / f^(3/4) < ∞`.
2. **Powerful-part estimates:** every powerful `P` has a square divisor `r² ∣ P` with `P ≤ r³`,
   giving `#{1 ≤ n ≤ X : powerfulPart n > T} ≤ 2 X / T^(1/3)`, and the convergent powerful sum
   `∑_{P powerful} τ(P) s(P) / P < ∞`.
3. **Divisor moments & rough divisor counts:** `∑_{1 ≤ n ≤ N} τ(n)² ≤ N (1 + log N)³`,
   `∑_{1 ≤ n ≤ N} τ(n)⁴ ≤ N (1 + log N)¹⁵`, pointwise `τ(n) ≤ C_η n^η`, and
   `#(rad n).divisors ≤ 2^(log n / log u)` for `u`-rough `n`.
4. **Harmonic and elementary Mertens-3 lower bound:**
   `log(N + 1) ≤ ∑_{1 ≤ n ≤ N} 1 / n ≤ 1 + log N` and
   `∏_{p ≤ u} (1 - 1 / p)⁻¹ ≥ log(u + 1)` (hence `≫ log(2 u)` for `u ≥ 1`).
5. **Finite Euler product identities** for sums over squarefree numbers supported on a finite set
   of primes.
-/

open scoped BigOperators
open Finset Real

namespace TruncatedMangoldtHolder

/-! ### Section 1: Harmonic sum bounds and elementary inequalities -/

lemma sum_inv_Icc_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have h1 : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
            Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have hpos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hkpos hk1pos
          have h := Real.log_le_sub_one_of_pos hpos
          rw [Real.log_div hkpos.ne' hk1pos.ne'] at h
          rw [Real.log_div hk1pos.ne' hkpos.ne']
          linarith
        have h2 : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith [ih hk1]

lemma log_succ_le_sum_inv_Icc (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1 + 1) hk1pos)
      rw [Real.log_div (by linarith) hk1pos.ne'] at h
      have hdiv : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      linarith
    linarith

lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => by linarith [hf i hi])
    (fun i _ => by linarith [Real.add_one_le_exp (f i)])

lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have htel : ∀ m : ℕ, 1 ≤ m →
          ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ j ihj =>
          rcases eq_or_ne j 0 with rfl | hj
          · norm_num
          · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
            have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
            have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
            have hdiff : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
                1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
              have : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) =
                  1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp; ring
              rw [this]
              refine one_div_le_one_div_of_le (mul_pos hjpos hj1pos) ?_
              push_cast; nlinarith
            linarith [ihj hj1]
      have h := htel (k + 1) (by omega)
      have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

lemma summable_inv_nat_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ s)) := by
  simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hs

/-! ### Section 2: Finite Euler products over squarefree numbers -/

/-- The finite set of squarefree integers supported on a finite set `S` of primes. -/
def squarefreeOn (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun T => ∏ p ∈ T, p)

lemma mem_squarefreeOn_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {m : ℕ} :
    m ∈ squarefreeOn S ↔ m ≠ 0 ∧ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S := by
  unfold squarefreeOn
  simp only [Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨T, hTS, rfl⟩
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => hS p (hTS hp)
    have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hTprime p hp).pos
    refine ⟨hpos.ne', ?_, ?_⟩
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hsq
      have h1 : p ∣ ∏ q ∈ T, q := dvd_trans (dvd_mul_right p p) hsq
      rcases (hp.prime.dvd_finsetProd_iff _).mp h1 with ⟨q, hq, hpq⟩
      have hpeq := (Nat.prime_dvd_prime_iff_eq hp (hTprime q hq)).mp hpq
      subst hpeq
      rw [← Finset.mul_prod_erase T (fun r => r) hq] at hsq
      have h2 : p ∣ ∏ r ∈ T.erase p, r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
      rcases (hp.prime.dvd_finsetProd_iff _).mp h2 with ⟨r, hr, hpr⟩
      exact Finset.ne_of_mem_erase hr
        ((Nat.prime_dvd_prime_iff_eq hp (hTprime r (Finset.mem_of_mem_erase hr))).mp hpr).symm
    · intro p hp hpd
      rcases (hp.prime.dvd_finsetProd_iff _).mp hpd with ⟨q, hq, hpq⟩
      have hpeq := (Nat.prime_dvd_prime_iff_eq hp (hTprime q hq)).mp hpq
      subst hpeq
      exact hTS hq
  · rintro ⟨hm0, hmsq, hmp⟩
    refine ⟨m.primeFactors, ?_, ?_⟩
    · intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      exact hmp p hp'.1 hp'.2.1
    · have hle1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hmsq
      have h : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
      conv_rhs => rw [← h]
      refine Finset.prod_congr rfl fun p hp => ?_
      have h1 : 1 ≤ m.factorization p := by
        rw [← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have h2 : m.factorization p ≤ 1 := hle1 p
      have heq : m.factorization p = 1 := by omega
      rw [heq, pow_one]

/-- Prime products of distinct subsets of primes are distinct. -/
lemma prod_primes_injOn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  dsimp only at heq
  have h1 : ∀ p ∈ T₁, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hT₁ hp)
  have h2 : ∀ p ∈ T₂, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hT₂ hp)
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₂, q := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem (fun q => q) hp
    rcases ((h1 p hp).prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq, hpq⟩
    have hpeq := (Nat.prime_dvd_prime_iff_eq (h1 p hp) (h2 q hq)).mp hpq
    rwa [hpeq]
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₁, q := by
      rw [heq]
      exact Finset.dvd_prod_of_mem (fun q => q) hp
    rcases ((h2 p hp).prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq, hpq⟩
    have hpeq := (Nat.prime_dvd_prime_iff_eq (h2 p hp) (h1 q hq)).mp hpq
    rwa [hpeq]

/-- Multiplicative Euler product expansion over `squarefreeOn S`. -/
lemma sum_squarefreeOn_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b) :
    ∑ m ∈ squarefreeOn S, f m = ∏ p ∈ S, (1 + f p) := by
  unfold squarefreeOn
  rw [Finset.sum_image (by
    intro T₁ hT₁ T₂ hT₂ heq
    exact prod_primes_injOn hS hT₁ hT₂ heq)]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hT hp)
  clear hT
  induction T using Finset.induction_on with
  | empty => simp [hf1]
  | @insert a U ha ih =>
    have ha_prime : a.Prime := hTprime a (Finset.mem_insert_self a U)
    have hU_prime : ∀ p ∈ U, p.Prime := fun p hp => hTprime p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ U, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_prime (hU_prime p hp)).mpr hne
    rw [hfmul a (∏ p ∈ U, p) hcop, ih hU_prime]

/-- Differentiated Euler product: inserting `log m` into a squarefree sum over primes `S`. -/
lemma sum_squarefreeOn_mul_log_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : ℕ → ℝ} (hf1 : f 1 = 1) (hfnn : ∀ p ∈ S, 0 ≤ f p)
    (hfmul : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b) :
    ∑ m ∈ squarefreeOn S, f m * Real.log (m : ℝ) ≤
      (∏ p ∈ S, (1 + f p)) * ∑ p ∈ S, f p * Real.log (p : ℝ) := by
  unfold squarefreeOn
  rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => prod_primes_injOn hS hT₁ hT₂ heq)]
  have hT_val : ∀ T ∈ S.powerset,
      f (∏ p ∈ T, p) * Real.log ((∏ p ∈ T, p : ℕ) : ℝ) =
        ∑ q ∈ T, Real.log (q : ℝ) * f (∏ p ∈ T, p) := by
    intro T hT
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hT hp)
    have hlog : Real.log ((∏ p ∈ T, p : ℕ) : ℝ) = ∑ q ∈ T, Real.log (q : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hTprime p hp).ne_zero)]
    rw [hlog, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [Finset.sum_congr rfl hT_val]
  have hswap :
      ∑ T ∈ S.powerset, ∑ q ∈ T, Real.log (q : ℝ) * f (∏ p ∈ T, p) =
      ∑ q ∈ S, Real.log (q : ℝ) * ∑ T ∈ S.powerset.filter (fun T => q ∈ T), f (∏ p ∈ T, p) := by
    have h1 : ∀ T ∈ S.powerset,
        ∑ q ∈ T, Real.log (q : ℝ) * f (∏ p ∈ T, p) =
        ∑ q ∈ S, if q ∈ T then Real.log (q : ℝ) * f (∏ p ∈ T, p) else 0 := by
      intro T hT
      rw [← Finset.sum_filter]
      have hfilt : S.filter (fun q => q ∈ T) = T := by
        ext q
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hq => Finset.mem_powerset.mp hT hq
      rw [hfilt]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hinner :
      ∑ T ∈ S.powerset.filter (fun T => q ∈ T), f (∏ p ∈ T, p) =
        f q * ∏ p ∈ S.erase q, (1 + f p) := by
    have hbij :
        ∑ T ∈ S.powerset.filter (fun T => q ∈ T), f (∏ p ∈ T, p) =
        ∑ U ∈ (S.erase q).powerset, f (∏ p ∈ insert q U, p) := by
      refine Finset.sum_nbij' (fun T => T.erase q) (fun U => insert q U) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTS, _⟩
        rw [Finset.mem_powerset] at hTS ⊢
        exact Finset.erase_subset_erase q hTS
      · intro U hU
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, Finset.mem_insert_self q U⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact hq
        · exact Finset.mem_of_mem_erase (Finset.mem_powerset.mp hU hxU)
      · intro T hT
        exact Finset.insert_erase (Finset.mem_filter.mp hT).2
      · intro U hU
        have hqU : q ∉ U := fun h => Finset.notMem_erase q S (Finset.mem_powerset.mp hU h)
        exact Finset.erase_insert hqU
      · intro T hT
        rw [Finset.insert_erase (Finset.mem_filter.mp hT).2]
    rw [hbij]
    have hprod_eval : ∀ U ∈ (S.erase q).powerset,
        f (∏ p ∈ insert q U, p) = f q * ∏ p ∈ U, f p := by
      intro U hU
      have hqU : q ∉ U := fun h => Finset.notMem_erase q S (Finset.mem_powerset.mp hU h)
      have hUprime : ∀ p ∈ U, p.Prime := fun p hp =>
        hS p (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hU hp))
      have hqprime : q.Prime := hS q hq
      rw [Finset.prod_insert hqU]
      have hcop : Nat.Coprime q (∏ p ∈ U, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        exact (Nat.coprime_primes hqprime (hUprime p hp)).mpr (fun h => hqU (h ▸ hp))
      rw [hfmul q (∏ p ∈ U, p) hcop]
      congr 1
      clear hU hqU hcop
      induction U using Finset.induction_on with
      | empty => simp [hf1]
      | @insert a V ha ih =>
        have ha_prime := hUprime a (Finset.mem_insert_self a V)
        have hV_prime : ∀ p ∈ V, p.Prime := fun p hp => hUprime p (Finset.mem_insert_of_mem hp)
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hc : Nat.Coprime a (∏ p ∈ V, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_prime (hV_prime p hp)).mpr (fun h => ha (h ▸ hp))
        rw [hfmul _ _ hc, ih hV_prime]
    rw [Finset.sum_congr rfl hprod_eval, ← Finset.mul_sum, Finset.prod_one_add]
  rw [hinner]
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (hS q hq).one_lt.le)
  have hfq : 0 ≤ f q := hfnn q hq
  have hprod_le : ∏ p ∈ S.erase q, (1 + f p) ≤ ∏ p ∈ S, (1 + f p) := by
    rw [← Finset.mul_prod_erase S (fun p => 1 + f p) hq]
    have hnn : 0 ≤ ∏ p ∈ S.erase q, (1 + f p) :=
      Finset.prod_nonneg fun p hp => by linarith [hfnn p (Finset.mem_of_mem_erase hp)]
    nlinarith
  have hgoal : Real.log (q : ℝ) * (f q * ∏ p ∈ S.erase q, (1 + f p)) ≤
      Real.log (q : ℝ) * (f q * ∏ p ∈ S, (1 + f p)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le hfq) hlogq
  linarith

/-! ### Section 3: Properties of `sWeight k = (k / φ(k))²` -/

lemma sWeight_zero : sWeight 0 = 0 := by simp [sWeight]

lemma sWeight_one : sWeight 1 = 1 := by simp [sWeight]

lemma sWeight_nonneg (k : ℕ) : 0 ≤ sWeight k := by
  unfold sWeight
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma sWeight_pos {k : ℕ} (hk : k ≠ 0) : 0 < sWeight k := by
  unfold sWeight
  rw [ite_eq_right hk]
  have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h2 : (0 : ℝ) < (Nat.totient k : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk)
  exact pow_pos (div_pos h1 h2) 2

lemma one_le_sWeight {k : ℕ} (hk : k ≠ 0) : 1 ≤ sWeight k := by
  unfold sWeight
  rw [ite_eq_right hk]
  have h2 : (0 : ℝ) < (Nat.totient k : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk)
  have hle : (Nat.totient k : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.totient_le k
  have h1 : 1 ≤ (k : ℝ) / (Nat.totient k : ℝ) := (one_le_div h2).mpr hle
  nlinarith

lemma sWeight_eq_prod_primeFactors {k : ℕ} (hk : k ≠ 0) :
    sWeight k = ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
  unfold sWeight
  rw [ite_eq_right hk]
  have htot : (Nat.totient k : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors k
    have hq : ((Nat.totient k : ℚ) : ℝ) =
        (((k : ℚ) * ∏ p ∈ k.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      exact_mod_cast h
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using hq
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hprod_pos : 0 < ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  rw [htot, div_mul_eq_div_div, div_self hkpos.ne', one_div, ← Finset.prod_inv_distrib,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  congr 1
  field_simp

lemma sWeight_prime {p : ℕ} (hp : p.Prime) :
    sWeight p = ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
  rw [sWeight_eq_prod_primeFactors hp.ne_zero, hp.primeFactors, Finset.prod_singleton]

lemma sWeight_prime_le_four {p : ℕ} (hp : p.Prime) : sWeight p ≤ 4 := by
  rw [sWeight_prime hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  nlinarith

lemma sWeight_prime_le_one_add {p : ℕ} (hp : p.Prime) :
    sWeight p ≤ 1 + 6 / (p : ℝ) := by
  rw [sWeight_prime hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_pow, div_le_iff₀ (pow_pos hpm1 2)]
  have : (1 + 6 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2 =
      ((p : ℝ) - 2) * (4 * (p : ℝ) - 3) / (p : ℝ) := by
    field_simp; ring
  have hnn : 0 ≤ ((p : ℝ) - 2) * (4 * (p : ℝ) - 3) / (p : ℝ) := by
    refine div_nonneg (mul_nonneg (by linarith) (by linarith)) hp0.le
  linarith

lemma sWeight_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    sWeight (a * b) = sWeight a * sWeight b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [sWeight_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [sWeight_zero]
  unfold sWeight
  rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb]
  rw [Nat.totient_mul hcop]
  push_cast
  ring

lemma sWeight_mul_le (a b : ℕ) : sWeight (a * b) ≤ sWeight a * sWeight b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [sWeight_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [sWeight_zero]
  rw [sWeight_eq_prod_primeFactors (mul_ne_zero ha hb),
    sWeight_eq_prod_primeFactors ha, sWeight_eq_prod_primeFactors hb]
  rw [Nat.primeFactors_mul ha hb]
  have hge1 : ∀ p ∈ a.primeFactors ∪ b.primeFactors,
      (1 : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
    intro p hp
    have hp_prime : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have h1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := (one_le_div (by linarith)).mpr (by linarith)
    nlinarith
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) *
        (∏ p ∈ a.primeFactors ∩ b.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) := by
        refine le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => sq_nonneg _) ?_
        have hone : (1 : ℝ) = ∏ _p ∈ a.primeFactors ∩ b.primeFactors, (1 : ℝ) := by simp
        conv_lhs => rw [hone]
        exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp =>
          hge1 p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)
    _ = (∏ p ∈ a.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) *
        (∏ p ∈ b.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) := by
        rw [Finset.prod_union_inter]

lemma sWeight_eq_sWeight_rad {k : ℕ} (hk : k ≠ 0) : sWeight k = sWeight (rad k) := by
  rw [sWeight_eq_prod_primeFactors hk, sWeight_eq_prod_primeFactors (rad_ne_zero k)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, rad_ne_zero, not_false_eq_true, and_true, hk]
  exact ⟨fun ⟨hp, hpk⟩ => ⟨hp, (prime_dvd_rad_iff hp).mpr ⟨hpk, hk⟩⟩,
    fun ⟨hp, hpr⟩ => ⟨hp, ((prime_dvd_rad_iff hp).mp hpr).1⟩⟩

/-- The nonnegative squarefree multiplicative divisor-expansion coefficient of `sWeight`:
`cWeight f = ∏_{p ∣ f} ((p / (p - 1))² - 1)` for squarefree `f ≥ 1`, and `0` otherwise. -/
noncomputable def cWeight (f : ℕ) : ℝ :=
  if f ≠ 0 ∧ Squarefree f then
    ∏ p ∈ f.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1)
  else 0

lemma cWeight_nonneg (f : ℕ) : 0 ≤ cWeight f := by
  unfold cWeight
  split_ifs with h
  · refine Finset.prod_nonneg fun p hp => ?_
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have h1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := (one_le_div (by linarith)).mpr (by linarith)
    nlinarith
  · exact le_rfl

lemma cWeight_one : cWeight 1 = 1 := by
  simp [cWeight]

lemma cWeight_prime {p : ℕ} (hp : p.Prime) :
    cWeight p = ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 := by
  unfold cWeight
  rw [ite_eq_left ⟨hp.ne_zero, hp.squarefree⟩, hp.primeFactors, Finset.prod_singleton]

lemma cWeight_prime_le {p : ℕ} (hp : p.Prime) :
    cWeight p ≤ 6 / (p : ℝ) := by
  rw [cWeight_prime hp]
  have := sWeight_prime_le_one_add hp
  rw [sWeight_prime hp] at this
  linarith

lemma cWeight_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    cWeight (a * b) = cWeight a * cWeight b := by
  unfold cWeight
  by_cases ha : a ≠ 0 ∧ Squarefree a
  · by_cases hb : b ≠ 0 ∧ Squarefree b
    · have hab : a * b ≠ 0 ∧ Squarefree (a * b) :=
        ⟨mul_ne_zero ha.1 hb.1, (Nat.squarefree_mul_iff.mpr ⟨hcop, ha.2, hb.2⟩)⟩
      rw [ite_eq_left hab, ite_eq_left ha, ite_eq_left hb, Nat.primeFactors_mul ha.1 hb.1]
      have hdisj : Disjoint a.primeFactors b.primeFactors := by
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have hp := Nat.prime_of_mem_primeFactors hpa
        have hda := Nat.dvd_of_mem_primeFactors hpa
        have hdb := Nat.dvd_of_mem_primeFactors hpb
        exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hda hdb)
      exact Finset.prod_union hdisj
    · have hab : ¬ (a * b ≠ 0 ∧ Squarefree (a * b)) := by
        rintro ⟨h0, hsq⟩
        exact hb ⟨right_ne_zero_of_mul h0, (Nat.squarefree_mul_iff.mp hsq).2.2⟩
      rw [ite_eq_right hab, ite_eq_right hb, mul_zero]
  · have hab : ¬ (a * b ≠ 0 ∧ Squarefree (a * b)) := by
      rintro ⟨h0, hsq⟩
      exact ha ⟨left_ne_zero_of_mul h0, (Nat.squarefree_mul_iff.mp hsq).2.1⟩
    rw [ite_eq_right hab, ite_eq_right ha, zero_mul]

/-- Exact divisor expansion `s(m) = ∑_{f ∣ m} cWeight f` for every `m ≥ 1`. -/
lemma sWeight_eq_sum_cWeight {m : ℕ} (hm : m ≠ 0) :
    sWeight m = ∑ f ∈ m.divisors, cWeight f := by
  have hsub : (rad m).divisors ⊆ m.divisors := fun d hd => ((mem_divisors_rad_iff hm).mp hd).1
  rw [← Finset.sum_subset hsub]
  swap
  · intro f hf hnot
    have hnsq : ¬ Squarefree f := fun hsq => hnot ((mem_divisors_rad_iff hm).mpr ⟨hf, hsq⟩)
    simp [cWeight, hnsq]
  have hS : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hrad_eq : (rad m).divisors = squarefreeOn m.primeFactors := by
    ext d
    rw [mem_divisors_rad_iff hm, mem_squarefreeOn_iff hS, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdm, _⟩, hdsq⟩
      exact ⟨hdsq.ne_zero, hdsq, fun p hp hpd =>
        Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdm, hm⟩⟩
    · rintro ⟨hd0, hdsq, hdp⟩
      refine ⟨⟨?_, hm⟩, hdsq⟩
      have hle1 := (Nat.squarefree_iff_factorization_le_one hd0).mp hdsq
      have hprod : d = ∏ p ∈ d.primeFactors, p := by
        have h : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
          simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd0
        conv_lhs => rw [← h]
        refine Finset.prod_congr rfl fun p hp => ?_
        have h1 : 1 ≤ d.factorization p := by
          rw [← Nat.support_factorization] at hp
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have h2 := hle1 p
        rw [show d.factorization p = 1 by omega, pow_one]
      rw [hprod]
      exact (Finset.prod_dvd_prod_of_subset _ _ id fun p hp => by
        have hp' := Nat.mem_primeFactors.mp hp
        exact hdp p hp'.1 hp'.2.1).trans (rad_dvd hm)
  rw [hrad_eq, sum_squarefreeOn_eq_prod hS cWeight_one (fun a b hc => cWeight_mul_of_coprime hc)]
  rw [sWeight_eq_prod_primeFactors hm]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [cWeight_prime (hS p hp)]
  ring

/-- Uniform bound on `∑_{f ≤ N} cWeight f / f^(3/4)` via Euler product over primes. -/
lemma sum_cWeight_div_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ f ∈ Finset.Icc 1 N, cWeight f / ((f : ℝ) ^ ((3 : ℝ) / 4)) ≤ C := by
  have hsum : Summable (fun n : ℕ => (6 : ℝ) / ((n : ℝ) ^ ((7 : ℝ) / 4))) := by
    have h := summable_inv_nat_rpow (by norm_num : (1 : ℝ) < 7 / 4)
    simpa [div_eq_mul_inv] using h.mul_left 6
  refine ⟨Real.exp (∑' n : ℕ, (6 : ℝ) / ((n : ℝ) ^ ((7 : ℝ) / 4))), Real.exp_pos _, fun N => ?_⟩
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let g : ℕ → ℝ := fun f => cWeight f / ((f : ℝ) ^ ((3 : ℝ) / 4))
  have hg1 : g 1 = 1 := by simp [g, cWeight_one]
  have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b hc
    simp only [g, cWeight_mul_of_coprime hc, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  have hsub : (Finset.Icc 1 N).filter Squarefree ⊆ squarefreeOn S := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfIcc, hfsq⟩
    have hfpos : 1 ≤ f := (Finset.mem_Icc.mp hfIcc).1
    have hfN : f ≤ N := (Finset.mem_Icc.mp hfIcc).2
    rw [mem_squarefreeOn_iff hS]
    refine ⟨by omega, hfsq, fun p hp hpf => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hp⟩⟩
    exact ⟨hp.one_le, (Nat.le_of_dvd (by omega) hpf).trans hfN⟩
  have hstep1 : ∑ f ∈ Finset.Icc 1 N, g f = ∑ f ∈ (Finset.Icc 1 N).filter Squarefree, g f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hsq
    · rfl
    · simp [g, cWeight, hsq]
  rw [hstep1]
  calc ∑ f ∈ (Finset.Icc 1 N).filter Squarefree, g f
      ≤ ∑ f ∈ squarefreeOn S, g f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => div_nonneg (cWeight_nonneg f) (by positivity))
    _ = ∏ p ∈ S, (1 + g p) := sum_squarefreeOn_eq_prod hS hg1 hgmul
    _ ≤ Real.exp (∑ p ∈ S, g p) :=
        prod_one_add_le_exp_sum S (fun p _ => div_nonneg (cWeight_nonneg p) (by positivity))
    _ ≤ Real.exp (∑' n : ℕ, (6 : ℝ) / ((n : ℝ) ^ ((7 : ℝ) / 4))) := by
        apply Real.exp_le_exp.mpr
        have hle : ∑ p ∈ S, g p ≤ ∑ p ∈ S, (6 : ℝ) / ((p : ℝ) ^ ((7 : ℝ) / 4)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := hS p hp
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have hc := cWeight_prime_le hpp
          have hpow : (p : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) ^ ((7 : ℝ) / 4) := by
            have h1 : (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) ^ ((1 : ℝ) + 3 / 4) :=
              (Real.rpow_add hppos 1 (3 / 4)).symm
            rw [Real.rpow_one] at h1
            norm_num at h1
            exact h1
          calc g p = cWeight p / (p : ℝ) ^ ((3 : ℝ) / 4) := rfl
            _ ≤ (6 / (p : ℝ)) / (p : ℝ) ^ ((3 : ℝ) / 4) := div_le_div_of_nonneg_right hc (by positivity)
            _ = 6 / ((p : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 4)) := by rw [div_div]
            _ = 6 / (p : ℝ) ^ ((7 : ℝ) / 4) := by rw [hpow]
        exact hle.trans (hsum.sum_le_tsum S (fun n _ => by positivity))

/-! ### Section 4: Powerful-part density and convergent powerful sum -/

/-- Every powerful number `P` admits a positive `r` with `r² ∣ P` and `P ≤ r³`. -/
lemma exists_sq_dvd_of_isPowerful {P : ℕ} (hP : IsPowerful P) :
    ∃ r : ℕ, 1 ≤ r ∧ r ^ 2 ∣ P ∧ P ≤ r ^ 3 := by
  let r := ∏ p ∈ P.primeFactors, p ^ (P.factorization p / 2)
  have hr_pos : 1 ≤ r :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hPprod : P = ∏ p ∈ P.primeFactors, p ^ P.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hP.1).symm
  refine ⟨r, hr_pos, ?_, ?_⟩
  · conv_rhs => rw [hPprod]
    dsimp only [r]
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [← pow_mul]
    exact Nat.pow_dvd_pow p (by omega)
  · conv_lhs => rw [hPprod]
    dsimp only [r]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun p hp => ?_
    rw [← pow_mul]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ P := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ^ 2 ∣ P := hP.2 p hpp hpd
    have hge2 : 2 ≤ P.factorization p := by
      have hfac := (Nat.Prime.pow_dvd_iff_le_factorization hpp hP.1).mp hp2
      exact hfac
    exact Nat.pow_le_pow_right hpp.pos (by omega)

/-- Cardinality bound `#{n ∈ Icc 1 X : powerfulPart n > T} ≤ 2 X / T^(1/3)` for `T ≥ 1`. -/
lemma card_powerfulPart_gt_le (X : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (((Finset.Icc 1 X).filter (fun n => T < (powerfulPart n : ℝ))).card : ℝ) ≤
      2 * (X : ℝ) / T ^ ((1 : ℝ) / 3) := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hT13_pos : 0 < T ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hTpos _
  have hT13_ge1 : 1 ≤ T ^ ((1 : ℝ) / 3) := Real.one_le_rpow hT (by norm_num)
  let R₀ : ℕ := ⌊T ^ ((1 : ℝ) / 3)⌋₊
  have hR₀_ge1 : 1 ≤ R₀ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt := Nat.lt_floor_add_one (T ^ ((1 : ℝ) / 3))
    change T ^ ((1 : ℝ) / 3) < (R₀ : ℝ) + 1 at hlt
    rw [h0] at hlt; norm_num at hlt; linarith)
  have hsub :
      (Finset.Icc 1 X).filter (fun n => T < (powerfulPart n : ℝ)) ⊆
        (Finset.Icc (R₀ + 1) X).biUnion (fun r => (Finset.Icc 1 X).filter (fun n => r ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnT⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
    obtain ⟨r, hr1, hr2P, hPr3⟩ := exists_sq_dvd_of_isPowerful (isPowerful_powerfulPart n)
    have hP_dvd_n : powerfulPart n ∣ n := ⟨squarefreePart n, (powerfulPart_mul_squarefreePart (by omega)).symm⟩
    have hr2n : r ^ 2 ∣ n := hr2P.trans hP_dvd_n
    have hr_le_X : r ≤ X := by
      have : r ≤ r ^ 2 := by nlinarith
      exact this.trans ((Nat.le_of_dvd (by omega) hr2n).trans hnX)
    have hr_gt : T ^ ((1 : ℝ) / 3) < (r : ℝ) := by
      have h1 : T < ((r : ℝ) ^ 3) := lt_of_lt_of_le hnT (by exact_mod_cast hPr3)
      have h2 : T ^ ((1 : ℝ) / 3) < ((r : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow hTpos.le (by exact_mod_cast h1) (by norm_num)
      rw [← Real.rpow_mul (Nat.cast_nonneg r)] at h2
      norm_num at h2
      exact h2
    have hr_ge : R₀ + 1 ≤ r := by
      have hlt : (R₀ : ℝ) < (r : ℝ) := lt_of_le_of_lt (Nat.floor_le hT13_pos.le) hr_gt
      have : R₀ < r := by exact_mod_cast hlt
      omega
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_ge, hr_le_X⟩,
      Finset.mem_filter.mpr ⟨hnIcc, hr2n⟩⟩
  have hcard1 :
      (((Finset.Icc 1 X).filter (fun n => T < (powerfulPart n : ℝ))).card : ℝ) ≤
        ∑ r ∈ Finset.Icc (R₀ + 1) X,
          (((Finset.Icc 1 X).filter (fun n => r ^ 2 ∣ n)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hmult_card : ∀ r : ℕ, 1 ≤ r →
      (((Finset.Icc 1 X).filter (fun n => r ^ 2 ∣ n)).card : ℝ) ≤ (X : ℝ) / ((r : ℝ) ^ 2) := by
    intro r hr
    have hr2pos : 0 < r ^ 2 := by positivity
    have hinj : ((Finset.Icc 1 X).filter (fun n => r ^ 2 ∣ n)).card ≤ X / r ^ 2 := by
      have hmap : (Finset.Icc 1 X).filter (fun n => r ^ 2 ∣ n) ⊆
          (Finset.Icc 1 (X / r ^ 2)).image (fun m => r ^ 2 * m) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, k, rfl⟩
        rcases Finset.mem_Icc.mp hnIcc with ⟨h1, h2⟩
        have hk1 : 1 ≤ k := by nlinarith
        have hk2 : k ≤ X / r ^ 2 := (Nat.le_div_iff_mul_le hr2pos).mpr (by linarith)
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
      calc ((Finset.Icc 1 X).filter (fun n => r ^ 2 ∣ n)).card
          ≤ ((Finset.Icc 1 (X / r ^ 2)).image (fun m => r ^ 2 * m)).card := Finset.card_le_card hmap
        _ ≤ (Finset.Icc 1 (X / r ^ 2)).card := Finset.card_image_le
        _ = X / r ^ 2 := by simp
    calc (((Finset.Icc 1 X).filter (fun n => r ^ 2 ∣ n)).card : ℝ)
        ≤ ((X / r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hinj
      _ ≤ (X : ℝ) / ((r : ℝ) ^ 2) := by
          have := Nat.cast_div_le (m := X) (n := r ^ 2) (α := ℝ)
          simpa using this
  have htail : ∑ r ∈ Finset.Icc (R₀ + 1) X, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / (R₀ : ℝ) := by
    have htel : ∀ M : ℕ, R₀ ≤ M →
        ∑ r ∈ Finset.Icc (R₀ + 1) M, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / (R₀ : ℝ) - 1 / (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ k ih =>
        by_cases hk : R₀ ≤ k
        · have hIcc : Finset.Icc (R₀ + 1) (k + 1) = insert (k + 1) (Finset.Icc (R₀ + 1) k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
                1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            rw [this]
            refine one_div_le_one_div_of_le (mul_pos hkpos hk1pos) ?_
            push_cast; nlinarith
          linarith [ih hk]
        · have hEq : k + 1 = R₀ := by omega
          rw [hEq]
          have hEmpty : Finset.Icc (R₀ + 1) R₀ = ∅ := by
            ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hEmpty, Finset.sum_empty]; ring_nf; exact le_rfl
    by_cases hX : R₀ ≤ X
    · have h := htel X hX
      have hnn : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
      linarith
    · have hEmpty : Finset.Icc (R₀ + 1) X = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hEmpty, Finset.sum_empty]
      positivity
  have hR₀_inv : 1 / (R₀ : ℝ) ≤ 2 / T ^ ((1 : ℝ) / 3) := by
    have h1 : T ^ ((1 : ℝ) / 3) < (R₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (R₀ : ℝ) + 1 ≤ 2 * (R₀ : ℝ) := by
      have : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge1
      linarith
    have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀_ge1
    rw [div_le_div_iff₀ hR₀_pos hT13_pos]
    linarith
  calc (((Finset.Icc 1 X).filter (fun n => T < (powerfulPart n : ℝ))).card : ℝ)
      ≤ ∑ r ∈ Finset.Icc (R₀ + 1) X, (X : ℝ) / ((r : ℝ) ^ 2) :=
        hcard1.trans (Finset.sum_le_sum fun r hr => hmult_card r (by
          have := (Finset.mem_Icc.mp hr).1; omega))
    _ = (X : ℝ) * ∑ r ∈ Finset.Icc (R₀ + 1) X, (1 : ℝ) / ((r : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (X : ℝ) * (1 / (R₀ : ℝ)) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg X)
    _ ≤ (X : ℝ) * (2 / T ^ ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hR₀_inv (Nat.cast_nonneg X)
    _ = 2 * (X : ℝ) / T ^ ((1 : ℝ) / 3) := by ring

open Classical in
/-- Summability of `τ(P) * s(P) / P` over all powerful integers `P`. -/
lemma summable_powerful_tau_sWeight :
    Summable (fun P : ℕ => if IsPowerful P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0) := by
  -- Use `τ(P) * s(P) / P ≤ C * P^(-5/6)` via `τ(P) * s(P) ≤ ∏_{p^a ∥ P} (a+1)*4 ≤ C P^(1/6)`
  -- and every powerful `P = a² b³` with `b` squarefree, or even simpler: compare each powerful `P`
  -- with its prime-power factorization inside a convergent Euler product!
  have h_eu : ∀ p : ℕ, p.Prime →
      ∑' a : ℕ, ((a + 2 + 1 : ℕ) : ℝ) * sWeight p / ((p : ℝ) ^ (a + 2)) ≤ 36 / ((p : ℝ) ^ 2) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hs4 : sWeight p ≤ 4 := sWeight_prime_le_four hp
    have hgeom : Summable (fun a : ℕ => ((a + 3 : ℝ) * 4) * ((1 / (p : ℝ)) ^ a / (p : ℝ) ^ 2)) := by
      have h1 : Summable (fun a : ℕ => ((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a) := by
        have ha : Summable (fun a : ℕ => (a : ℝ) * (1 / 2 : ℝ) ^ a) := by
          have := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
          exact this.summable
        have hb : Summable (fun a : ℕ => (3 : ℝ) * (1 / 2 : ℝ) ^ a) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
        simpa [add_mul] using ha.add hb
      refine (h1.mul_left (4 / (p : ℝ) ^ 2)).of_nonneg_of_le (fun a => by positivity) (fun a => ?_)
      have hpow : (1 / (p : ℝ)) ^ a ≤ (1 / 2 : ℝ) ^ a :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) a
      have hnn : 0 ≤ ((a : ℝ) + 3) * (4 / (p : ℝ) ^ 2) := by positivity
      calc ((a : ℝ) + 3) * 4 * ((1 / (p : ℝ)) ^ a / (p : ℝ) ^ 2)
          = ((a : ℝ) + 3) * (4 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ a := by ring
        _ ≤ ((a : ℝ) + 3) * (4 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ a :=
            mul_le_mul_of_nonneg_left hpow hnn
        _ = 4 / (p : ℝ) ^ 2 * (((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a) := by ring
    have hterm_le : ∀ a : ℕ,
        ((a + 2 + 1 : ℕ) : ℝ) * sWeight p / ((p : ℝ) ^ (a + 2)) ≤
          4 / (p : ℝ) ^ 2 * (((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a) := by
      intro a
      have hpow : (1 / (p : ℝ)) ^ a ≤ (1 / 2 : ℝ) ^ a :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) a
      have hdiv : ((p : ℝ) ^ (a + 2))⁻¹ = (1 / (p : ℝ)) ^ a / (p : ℝ) ^ 2 := by
        rw [pow_add, one_div, inv_pow, mul_inv, div_eq_mul_inv]
      rw [div_eq_mul_inv, hdiv]
      push_cast
      have h1 : ((a : ℝ) + 2 + 1) * sWeight p ≤ ((a : ℝ) + 3) * 4 := by nlinarith
      calc ((a : ℝ) + 2 + 1) * sWeight p * ((1 / (p : ℝ)) ^ a / (p : ℝ) ^ 2)
          ≤ ((a : ℝ) + 3) * 4 * ((1 / (p : ℝ)) ^ a / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 / (p : ℝ) ^ 2 * (((a : ℝ) + 3) * (1 / (p : ℝ)) ^ a) := by ring
        _ ≤ 4 / (p : ℝ) ^ 2 * (((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a) := by
            gcongr
    have hval : ∑' a : ℕ, ((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a = 8 := by
      have ha := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      have hb := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 3
      have hab : HasSum (fun a : ℕ => ((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a)
          ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 + 3 * (1 - 1 / 2)⁻¹) := by
        simpa [add_mul] using ha.add hb
      rw [hab.tsum_eq]
      norm_num
    have hsum_rhs : Summable (fun a : ℕ => 4 / (p : ℝ) ^ 2 * (((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a)) := by
      have ha := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
      have hb := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 3
      exact (by simpa [add_mul] using ha.add hb : Summable fun a : ℕ => ((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a).mul_left _
    have hsum_lhs : Summable (fun a : ℕ => ((a + 2 + 1 : ℕ) : ℝ) * sWeight p / ((p : ℝ) ^ (a + 2))) :=
      hsum_rhs.of_nonneg_of_le (fun a => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg p)) (by positivity)) hterm_le
    calc ∑' a : ℕ, ((a + 2 + 1 : ℕ) : ℝ) * sWeight p / ((p : ℝ) ^ (a + 2))
        ≤ ∑' a : ℕ, 4 / (p : ℝ) ^ 2 * (((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a) :=
          hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
      _ = 4 / (p : ℝ) ^ 2 * ∑' a : ℕ, ((a : ℝ) + 3) * (1 / 2 : ℝ) ^ a := tsum_mul_left
      _ = 32 / (p : ℝ) ^ 2 := by rw [hval]; ring
      _ ≤ 36 / (p : ℝ) ^ 2 := by gcongr; norm_num
  -- Prove uniform partial-sum bound using `summable_of_sum_range_le`
  refine summable_of_sum_range_le (c := Real.exp 72)
    (fun P => by split_ifs; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P); exact le_rfl) ?_
  intro N
  let S := (Finset.range N).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  -- Every powerful P < N is uniquely determined by its prime-power factors supported on S,
  -- with exponents in `Icc 2 N` (since `2^a ≤ p^a ≤ P < N` implies `a ≤ N`).
  -- Map `f : P → (p ↦ P.factorization p)` into `S → Finset.Icc 0 N` where each value is `0` or `≥ 2`.
  let validExp (p : ℕ) : Finset ℕ := insert 0 (Finset.Icc 2 N)
  let box := Fintype.piFinset (fun p : S => validExp p.1)
  let evalF : ((p : S) → ℕ) → ℕ := fun e => ∏ p : S, p.1 ^ (e p)
  have hterm_prod : ∀ P : ℕ, IsPowerful P → P < N →
      (P.divisors.card : ℝ) * sWeight P / (P : ℝ) =
        ∏ p : S, if P.factorization p.1 = 0 then (1 : ℝ)
                 else ((P.factorization p.1 + 1 : ℕ) : ℝ) * sWeight p.1 / ((p.1 : ℝ) ^ P.factorization p.1) := by
    intro P hP hPN
    have hPsub : P.primeFactors ⊆ S := by
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP.1) hp'.2.1) hPN), hp'.1⟩
    have htau : (P.divisors.card : ℝ) = ∏ p ∈ P.primeFactors, ((P.factorization p + 1 : ℕ) : ℝ) := by
      have h := Nat.card_divisors hP.1
      rw [h, Nat.cast_prod]
    have hs : sWeight P = ∏ p ∈ P.primeFactors, sWeight p := by
      rw [sWeight_eq_prod_primeFactors hP.1]
      refine Finset.prod_congr rfl fun p hp => (sWeight_prime (Nat.prime_of_mem_primeFactors hp)).symm
    have hPval : (P : ℝ) = ∏ p ∈ P.primeFactors, (p : ℝ) ^ P.factorization p := by
      have h : ∏ p ∈ P.primeFactors, p ^ P.factorization p = P := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hP.1
      conv_lhs => rw [← h]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
    rw [htau, hs, hPval, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    symm
    rw [Finset.prod_coe_sort S (fun p => if P.factorization p = 0 then (1 : ℝ)
      else ((P.factorization p + 1 : ℕ) : ℝ) * sWeight p / ((p : ℝ) ^ P.factorization p))]
    rw [← Finset.prod_subset hPsub]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hne : P.factorization p ≠ 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.mem_support_iff.mp hp
      rw [ite_eq_right hne]
    · intro p _ hpnot
      have heq0 : P.factorization p = 0 := by
        rw [← Nat.support_factorization] at hpnot
        exact Finsupp.notMem_support_iff.mp hpnot
      rw [ite_eq_left heq0]
  let g_val (p a : ℕ) : ℝ :=
    if a = 0 then 1 else ((a + 1 : ℕ) : ℝ) * sWeight p / ((p : ℝ) ^ a)
  let toExp (P : ℕ) : (p : S) → ℕ := fun p => P.factorization p.1
  have hsum_le :
      ∑ P ∈ Finset.range N, (if IsPowerful P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0) ≤
        ∑ e ∈ box, ∏ p : S, g_val p.1 (e p) := by
    rw [← Finset.sum_filter]
    have hmap : ∀ P ∈ (Finset.range N).filter IsPowerful, toExp P ∈ box := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hPN, hPpow⟩
      rw [Finset.mem_range] at hPN
      rw [Fintype.mem_piFinset]
      intro p
      dsimp only [toExp, validExp]
      by_cases h0 : P.factorization p.1 = 0
      · rw [h0]; exact Finset.mem_insert_self 0 _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_Icc]
        have hp_prime : p.1.Prime := hS p.1 p.2
        have hpd : p.1 ∣ P := (hp_prime.dvd_iff_one_le_factorization hPpow.1).mpr (Nat.pos_of_ne_zero h0)
        have hp2 : p.1 ^ 2 ∣ P := hPpow.2 p.1 hp_prime hpd
        have hge2 : 2 ≤ P.factorization p.1 :=
          (hp_prime.pow_dvd_iff_le_factorization hPpow.1).mp hp2
        have hleN : P.factorization p.1 ≤ N := by
          have hpow_dvd : p.1 ^ P.factorization p.1 ∣ P := Nat.ordProj_dvd P p.1
          have hpow_le : p.1 ^ P.factorization p.1 ≤ P :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero hPpow.1) hpow_dvd
          have h2le : P.factorization p.1 < 2 ^ P.factorization p.1 := Nat.lt_two_pow_self
          have h2pow : 2 ^ P.factorization p.1 ≤ p.1 ^ P.factorization p.1 :=
            Nat.pow_le_pow_left hp_prime.two_le _
          omega
        exact ⟨hge2, hleN⟩
    have hinj : Set.InjOn toExp ((Finset.range N).filter IsPowerful : Set ℕ) := by
      intro P₁ hP₁ P₂ hP₂ heq
      rcases Finset.mem_filter.mp hP₁ with ⟨h1N, h1P⟩
      rcases Finset.mem_filter.mp hP₂ with ⟨h2N, h2P⟩
      rw [Finset.mem_range] at h1N h2N
      have hfac_eq : P₁.factorization = P₂.factorization := by
        ext p
        by_cases hp : p ∈ S
        · exact congrFun heq ⟨p, hp⟩
        · have h1 : P₁.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ P₁.primeFactors := by
              rw [← Nat.support_factorization]
              exact Finsupp.mem_support_iff.mpr hne
            have hp' := Nat.mem_primeFactors.mp hmem
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h1P.1) hp'.2.1) h1N), hp'.1⟩)
          have h2 : P₂.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ P₂.primeFactors := by
              rw [← Nat.support_factorization]
              exact Finsupp.mem_support_iff.mpr hne
            have hp' := Nat.mem_primeFactors.mp hmem
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h2P.1) hp'.2.1) h2N), hp'.1⟩)
          rw [h1, h2]
      have h1 := Nat.prod_factorization_pow_eq_self h1P.1
      have h2 := Nat.prod_factorization_pow_eq_self h2P.1
      rw [← h1, ← h2, hfac_eq]
    have hsum_img :
        ∑ P ∈ (Finset.range N).filter IsPowerful, (P.divisors.card : ℝ) * sWeight P / (P : ℝ) =
          ∑ e ∈ ((Finset.range N).filter IsPowerful).image toExp, ∏ p : S, g_val p.1 (e p) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun P hP => ?_
      rcases Finset.mem_filter.mp hP with ⟨hPN, hPpow⟩
      exact hterm_prod P hPpow (Finset.mem_range.mp hPN)
    rw [hsum_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) ?_
    intro e _ _
    refine Finset.prod_nonneg fun p _ => ?_
    dsimp only [g_val]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg p.1)) (by positivity)
  have hbox_prod :
      ∑ e ∈ box, ∏ p : S, g_val p.1 (e p) =
        ∏ p : S, ∑ a ∈ validExp p.1, g_val p.1 a := by
    simpa [box] using (Finset.prod_univ_sum (fun p : S => validExp p.1)
      (fun (p : S) (a : ℕ) => g_val p.1 a)).symm
  have hfactor : ∀ p : S, ∑ a ∈ validExp p.1, g_val p.1 a ≤ 1 + 36 / ((p.1 : ℝ) ^ 2) := by
    intro p
    dsimp only [validExp]
    rw [Finset.sum_insert (by simp)]
    have hg0 : g_val p.1 0 = 1 := by simp [g_val]
    rw [hg0]
    have hshift :
        ∑ a ∈ Finset.Icc 2 N, g_val p.1 a =
          ∑ k ∈ Finset.range (N - 1), ((k + 2 + 1 : ℕ) : ℝ) * sWeight p.1 / ((p.1 : ℝ) ^ (k + 2)) := by
      refine Finset.sum_nbij' (fun a => a - 2) (fun k => k + 2) ?_ ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a ha; rw [Finset.mem_Icc] at ha; omega
      · intro k _; omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        dsimp only [g_val]
        rw [ite_eq_right (by omega), show a - 2 + 2 = a by omega]
    rw [hshift]
    have hpp := hS p.1 p.2
    have hsum_nn : Summable (fun k : ℕ => ((k + 2 + 1 : ℕ) : ℝ) * sWeight p.1 / ((p.1 : ℝ) ^ (k + 2))) := by
      have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpp.two_le
      have ha := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
      have hb := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 3
      have hdom : Summable (fun k : ℕ => 4 / (p.1 : ℝ) ^ 2 * (((k : ℝ) + 3) * (1 / 2 : ℝ) ^ k)) :=
        (by simpa [add_mul] using ha.add hb : Summable fun k : ℕ => ((k : ℝ) + 3) * (1 / 2 : ℝ) ^ k).mul_left _
      refine hdom.of_nonneg_of_le (fun k => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg _)) (by positivity)) (fun k => ?_)
      have hpow : (1 / (p.1 : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) k
      have hdiv : ((p.1 : ℝ) ^ (k + 2))⁻¹ = (1 / (p.1 : ℝ)) ^ k / (p.1 : ℝ) ^ 2 := by
        rw [pow_add, one_div, inv_pow, mul_inv, div_eq_mul_inv]
      rw [div_eq_mul_inv, hdiv]
      push_cast
      have hs4 := sWeight_prime_le_four hpp
      have h1 : ((k : ℝ) + 2 + 1) * sWeight p.1 ≤ ((k : ℝ) + 3) * 4 := by nlinarith
      calc ((k : ℝ) + 2 + 1) * sWeight p.1 * ((1 / (p.1 : ℝ)) ^ k / (p.1 : ℝ) ^ 2)
          ≤ ((k : ℝ) + 3) * 4 * ((1 / (p.1 : ℝ)) ^ k / (p.1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 / (p.1 : ℝ) ^ 2 * (((k : ℝ) + 3) * (1 / (p.1 : ℝ)) ^ k) := by ring
        _ ≤ 4 / (p.1 : ℝ) ^ 2 * (((k : ℝ) + 3) * (1 / 2 : ℝ) ^ k) := by gcongr
    have hle := hsum_nn.sum_le_tsum (Finset.range (N - 1))
      (fun k _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg _)) (by positivity))
    linarith [h_eu p.1 hpp]
  calc ∑ P ∈ Finset.range N, (if IsPowerful P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0)
      ≤ ∏ p : S, ∑ a ∈ validExp p.1, g_val p.1 a := hsum_le.trans_eq hbox_prod
    _ ≤ ∏ p : S, (1 + 36 / ((p.1 : ℝ) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p _ => hfactor p)
        refine Finset.sum_nonneg fun a _ => ?_
        dsimp only [g_val]; split_ifs
        · exact zero_le_one
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg _)) (by positivity)
    _ = ∏ p ∈ S, (1 + 36 / ((p : ℝ) ^ 2)) := Finset.prod_coe_sort S (fun p => 1 + 36 / ((p : ℝ) ^ 2))
    _ ≤ Real.exp (∑ p ∈ S, 36 / ((p : ℝ) ^ 2)) :=
        prod_one_add_le_exp_sum S (fun _ _ => by positivity)
    _ ≤ Real.exp 72 := by
        apply Real.exp_le_exp.mpr
        have hSsub : S ⊆ Finset.Icc 1 N := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1
          exact Finset.mem_Icc.mpr ⟨h2.one_le, h1.le⟩
        calc ∑ p ∈ S, (36 : ℝ) / ((p : ℝ) ^ 2)
            ≤ ∑ n ∈ Finset.Icc 1 N, (36 : ℝ) / ((n : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => by positivity)
          _ = 36 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 36 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (by norm_num)
          _ = 72 := by norm_num

open Classical in
/-- Total mass constant `C_pow = ∑'_{P powerful} τ(P) s(P) / P < ∞`. -/
noncomputable def powerfulSumConst : ℝ :=
  ∑' P : ℕ, if IsPowerful P then (P.divisors.card : ℝ) * sWeight P / (P : ℝ) else 0

open Classical in
lemma powerfulSum_le_const (S : Finset ℕ) :
    ∑ P ∈ S.filter IsPowerful, (P.divisors.card : ℝ) * sWeight P / (P : ℝ) ≤ powerfulSumConst := by
  rw [Finset.sum_filter]
  exact summable_powerful_tau_sWeight.sum_le_tsum S (fun P _ => by
    split_ifs
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sWeight_nonneg P)) (Nat.cast_nonneg P)
    · exact le_rfl)

/-! ### Section 5: Divisor moments `∑ τ(n)²`, `∑ τ(n)⁴`, pointwise `τ(n) ≤ C_η n^η`, rough counts -/

/-- The `k`-fold divisor function `τ_k(n)` defined recursively by Dirichlet convolution with `1`. -/
def tauK : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, tauK k d

lemma tauK_zero_right (k : ℕ) : tauK k 0 = 0 := by
  cases k with
  | zero => simp [tauK]
  | succ k => simp [tauK]

lemma tauK_one (k : ℕ) : tauK k 1 = 1 := by
  induction k with
  | zero => simp [tauK]
  | succ k ih => simp [tauK, ih]

lemma tauK_one_eq (n : ℕ) (hn : n ≠ 0) : tauK 1 n = 1 := by
  simp only [tauK]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Nat.one_mem_divisors.mpr hn) h

lemma tauK_two_eq (n : ℕ) : tauK 2 n = n.divisors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tauK]
  · simp only [tauK]
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact tauK_one_eq d (Nat.pos_of_mem_divisors hd).ne'

lemma tauK_mul_of_coprime (k : ℕ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    tauK k (a * b) = tauK k a * tauK k b := by
  induction k generalizing a b with
  | zero =>
    simp only [tauK]
    by_cases ha : a = 1
    · subst ha; simp
    · by_cases hb : b = 1
      · subst hb; simp
      · have hab : a * b ≠ 1 := by
          intro h
          exact ha (Nat.eq_one_of_mul_eq_one_right h)
        simp [ha, hb, hab]
  | succ k ih =>
    simp only [tauK]
    rw [sum_divisors_mul_of_coprime hcop]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact ih ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hd))

lemma tauK_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    tauK (k + 1) (p ^ a) = Nat.choose (a + k) k := by
  induction k generalizing a with
  | zero =>
    rw [tauK_one_eq _ (pow_ne_zero a hp.ne_zero), Nat.choose_zero_right]
  | succ k ih =>
    change ∑ d ∈ (p ^ a).divisors, tauK (k + 1) d = Nat.choose (a + (k + 1)) (k + 1)
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h1 : ∑ x ∈ Finset.range (a + 1), tauK (k + 1) (p ^ x) =
        ∑ x ∈ Finset.range (a + 1), Nat.choose (x + k) k :=
      Finset.sum_congr rfl fun x _ => ih x
    rw [h1]
    clear h1
    induction a with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, add_comm]
      have hEq1 : m + 1 + k = m + k + 1 := by omega
      have hEq2 : m + (k + 1) = m + k + 1 := by omega
      have hEq3 : m + 1 + (k + 1) = (m + k + 1) + 1 := by omega
      rw [hEq1, hEq2, hEq3]
      exact (Nat.choose_succ_succ (m + k + 1) k).symm

/-- Key binomial inequality: `choose (a + r - 1) (r - 1) * choose (a + s - 1) (s - 1) ≤ choose (a + r*s - 1) (r*s - 1)`. -/
lemma choose_mul_le_choose_prod (r s a : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nat.choose (a + (r - 1)) (r - 1) * Nat.choose (a + (s - 1)) (s - 1) ≤
      Nat.choose (a + (r * s - 1)) (r * s - 1) := by
  induction a with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ k : ℕ, (m + 1) * Nat.choose (m + 1 + k) k = (m + 1 + k) * Nat.choose (m + k) k := by
      intro k
      have h := Nat.add_one_mul_choose_eq (m + k) m
      have h1 : Nat.choose (m + 1 + k) k = Nat.choose (m + 1 + k) (m + 1) := by
        have := Nat.choose_symm_add (a := m + 1) (b := k)
        simpa [add_comm] using this.symm
      have h2 : Nat.choose (m + k) k = Nat.choose (m + k) m := by
        have := Nat.choose_symm_add (a := m) (b := k)
        simpa [add_comm] using this.symm
      rw [h1, h2]
      have h3 : m + k + 1 = m + 1 + k := by omega
      rw [← h3, mul_comm (m + 1), ← h]
    have hlin : (m + r) * (m + s) ≤ (m + 1) * (m + r * s) := by
      have hsub : (m + r) * (m + s) + m * ((r - 1) * (s - 1)) = (m + 1) * (m + r * s) := by
        zify [hr, hs]; ring
      omega
    have hmul : (m + 1) * ((m + 1) * (Nat.choose (m + 1 + (r - 1)) (r - 1) *
        Nat.choose (m + 1 + (s - 1)) (s - 1))) ≤
        (m + 1) * ((m + 1) * Nat.choose (m + 1 + (r * s - 1)) (r * s - 1)) := by
      have hL : (m + 1) * ((m + 1) * (Nat.choose (m + 1 + (r - 1)) (r - 1) *
          Nat.choose (m + 1 + (s - 1)) (s - 1))) =
          ((m + 1) * Nat.choose (m + 1 + (r - 1)) (r - 1)) *
          ((m + 1) * Nat.choose (m + 1 + (s - 1)) (s - 1)) := by ring
      rw [hL, hstep (r - 1), hstep (s - 1)]
      have hR : (m + 1) * ((m + 1) * Nat.choose (m + 1 + (r * s - 1)) (r * s - 1)) =
          ((m + 1) * (m + 1 + (r * s - 1))) * Nat.choose (m + (r * s - 1)) (r * s - 1) := by
        rw [hstep (r * s - 1)]; ring
      rw [hR]
      have h1 : m + 1 + (r - 1) = m + r := by omega
      have h2 : m + 1 + (s - 1) = m + s := by omega
      have h3 : m + 1 + (r * s - 1) = m + r * s := by
        have hrs : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      rw [h1, h2, h3]
      calc (m + r) * Nat.choose (m + (r - 1)) (r - 1) * ((m + s) * Nat.choose (m + (s - 1)) (s - 1))
          = ((m + r) * (m + s)) * (Nat.choose (m + (r - 1)) (r - 1) * Nat.choose (m + (s - 1)) (s - 1)) := by ring
        _ ≤ ((m + 1) * (m + r * s)) * Nat.choose (m + (r * s - 1)) (r * s - 1) :=
            Nat.mul_le_mul hlin ih
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)) (Nat.succ_pos m)

/-- Pointwise multiplicativity inequality `τ_r(n) * τ_s(n) ≤ τ_{r*s}(n)` for `r, s ≥ 1`. -/
lemma tauK_mul_le (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) :
    tauK r n * tauK s n ≤ tauK (r * s) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tauK_zero_right]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hmult_gen : ∀ (k : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      tauK k (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, tauK k (p ^ n.factorization p) := by
    intro k S hS
    induction S using Finset.induction_on with
    | empty => simp [tauK_one]
    | @insert a U ha ih =>
      have ha_prime := hS a (Finset.mem_insert_self a U)
      have hU_prime : ∀ p ∈ U, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ U, p ^ n.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact ((Nat.coprime_primes ha_prime (hU_prime p hp)).mpr hne).pow _ _
      rw [tauK_mul_of_coprime k hcop, ih hU_prime]
  have hmult : ∀ k : ℕ, tauK k n = ∏ p ∈ n.primeFactors, tauK k (p ^ n.factorization p) := by
    intro k
    conv_lhs => rw [← hprod]
    exact hmult_gen k n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hmult r, hmult s, hmult (r * s), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hrs : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : tauK r (p ^ n.factorization p) = Nat.choose (n.factorization p + (r - 1)) (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    exact tauK_prime_pow (r - 1) hpp _
  have h2 : tauK s (p ^ n.factorization p) = Nat.choose (n.factorization p + (s - 1)) (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    exact tauK_prime_pow (s - 1) hpp _
  have h3 : tauK (r * s) (p ^ n.factorization p) = Nat.choose (n.factorization p + (r * s - 1)) (r * s - 1) := by
    conv_lhs => rw [show r * s = (r * s - 1) + 1 by omega]
    exact tauK_prime_pow (r * s - 1) hpp _
  rw [h1, h2, h3]
  exact choose_mul_le_choose_prod r s _ hr hs

lemma divisors_card_sq_le_tauK4 (n : ℕ) :
    n.divisors.card ^ 2 ≤ tauK 4 n := by
  rw [sq, ← tauK_two_eq n]
  exact tauK_mul_le 2 2 (by decide) (by decide) n

lemma divisors_card_pow_four_le_tauK16 (n : ℕ) :
    n.divisors.card ^ 4 ≤ tauK 16 n := by
  have h1 : n.divisors.card ^ 4 = (n.divisors.card ^ 2) * (n.divisors.card ^ 2) := by ring
  rw [h1]
  exact (Nat.mul_le_mul (divisors_card_sq_le_tauK4 n) (divisors_card_sq_le_tauK4 n)).trans
    (tauK_mul_le 4 4 (by decide) (by decide) n)

/-- Elementary divisor-sum moment: `∑_{1 ≤ n ≤ N} τ_k(n) ≤ N (1 + log N)^(k - 1)` for `k ≥ 1`, `N ≥ 1`. -/
lemma sum_tauK_le (k : ℕ) (hk : 1 ≤ k) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (tauK k n : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero =>
    intro N hN
    have h0 : (0 + 1 - 1 : ℕ) = 0 := rfl
    rw [h0, pow_zero, mul_one]
    have h1 : ∑ n ∈ Finset.Icc 1 N, (tauK 1 n : ℝ) = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [tauK_one_eq n hn0]
    rw [h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have : N + 1 - 1 = N := by omega
    rw [this]
  | succ m ih =>
    intro N hN
    have hswap :
        ∑ n ∈ Finset.Icc 1 N, (tauK (m + 2) n : ℝ) =
          ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tauK (m + 1) d : ℝ) := by
      have h1 : ∀ n ∈ Finset.Icc 1 N, (tauK (m + 2) n : ℝ) =
          ∑ d ∈ n.divisors, (tauK (m + 1) d : ℝ) := by
        intro n _; simp [tauK]
      rw [Finset.sum_congr rfl h1]
      have hbi :
          ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (tauK (m + 1) d : ℝ) =
            ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors), (tauK (m + 1) p.2 : ℝ) := by
        rw [Finset.sum_sigma]
      have hbi2 :
          ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tauK (m + 1) d : ℝ) =
            ∑ p ∈ (Finset.Icc 1 N).sigma (fun q => Finset.Icc 1 (N / q)), (tauK (m + 1) p.2 : ℝ) := by
        rw [Finset.sum_sigma]
      rw [hbi, hbi2]
      refine Finset.sum_nbij' (fun p => ⟨p.1 / p.2, p.2⟩) (fun p => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_Icc.mp hp1 with ⟨h1n, hnN⟩
        have hdvd := Nat.dvd_of_mem_divisors hp2
        have hdpos := Nat.pos_of_mem_divisors hp2
        have hqpos : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
        have hqN : p.1 / p.2 ≤ N := (Nat.div_le_self p.1 p.2).trans hnN
        have hmul : (p.1 / p.2) * p.2 = p.1 := Nat.div_mul_cancel hdvd
        have hd_le : p.2 ≤ N / (p.1 / p.2) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmul]; exact hnN)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hqN⟩, Finset.mem_Icc.mpr ⟨hdpos, hd_le⟩⟩
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_Icc.mp hp1 with ⟨hq1, hqN⟩
        rcases Finset.mem_Icc.mp hp2 with ⟨hd1, hdNq⟩
        have hmulN : p.1 * p.2 ≤ N := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < p.1)).mp hdNq
          linarith
        have hmul1 : 1 ≤ p.1 * p.2 := by nlinarith
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmul1, hmulN⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_left p.2 p.1, Nat.one_le_iff_ne_zero.mp hmul1⟩⟩
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
        ext
        · exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hp2)
        · rfl
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
        have hdpos : 0 < p.2 := (Finset.mem_Icc.mp hp2).1
        ext
        · exact Nat.mul_div_cancel p.1 hdpos
        · rfl
      · intro _ _; rfl
    rw [hswap]
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hinner : ∀ q ∈ Finset.Icc 1 N,
        ∑ d ∈ Finset.Icc 1 (N / q), (tauK (m + 1) d : ℝ) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ m := by
      intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqN⟩
      have hdiv_pos : 1 ≤ N / q := Nat.div_pos hqN (by omega)
      have hih := ih (by omega) (N / q) hdiv_pos
      have hsubm : m + 1 - 1 = m := by omega
      rw [hsubm] at hih
      have hdiv_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
      have hlog_le : Real.log ((N / q : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hdiv_pos) (by exact_mod_cast Nat.div_le_self N q)
      have hpow_le : (1 + Real.log ((N / q : ℕ) : ℝ)) ^ m ≤ (1 + Real.log (N : ℝ)) ^ m :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hdiv_pos : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ))])
          (by linarith) m
      calc ∑ d ∈ Finset.Icc 1 (N / q), (tauK (m + 1) d : ℝ)
          ≤ ((N / q : ℕ) : ℝ) * (1 + Real.log ((N / q : ℕ) : ℝ)) ^ m := hih
        _ ≤ ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ m :=
            mul_le_mul hdiv_le hpow_le (by positivity) (by positivity)
    calc ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tauK (m + 1) d : ℝ)
        ≤ ∑ q ∈ Finset.Icc 1 N, ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ m :=
          Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ m * ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ m * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log N hN) (by positivity)
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (m + 2 - 1) := by
          have hsub : m + 2 - 1 = m + 1 := by omega
          rw [hsub]; ring

lemma sum_divisors_card_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 2) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  calc ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc 1 N, (tauK 4 n : ℝ) :=
        Finset.sum_le_sum fun n _ => by exact_mod_cast divisors_card_sq_le_tauK4 n
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := sum_tauK_le 4 (by decide) N hN

lemma sum_divisors_card_pow_four_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 4) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 15 := by
  calc ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ 4)
      ≤ ∑ n ∈ Finset.Icc 1 N, (tauK 16 n : ℝ) :=
        Finset.sum_le_sum fun n _ => by exact_mod_cast divisors_card_pow_four_le_tauK16 n
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 15 := sum_tauK_le 16 (by decide) N hN

/-- Classical divisor bound `τ(n) ≤ C_η n^η` for every `η > 0`. -/
lemma exists_divisors_card_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / η))
  -- For any prime `p` and `a ≥ 1`, `(a + 1) / p^(a η) ≤ 1` when `p ≥ 2^(1/η)`,
  -- and bounded by `1 + 1 / (η log 2)` for all primes `p ≥ 2`.
  have hprime_bound : ∀ p : ℕ, p.Prime → ∀ a : ℕ, 1 ≤ a →
      ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((a : ℝ) * η)) ≤
        if p ≤ P₀ then 1 + 1 / (η * Real.log 2) else 1 := by
    intro p hp a ha
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    split_ifs with hle
    · -- `(a + 1) ≤ (1 + 1/(η log 2)) * 2^(a η) ≤ (1 + 1/(η log 2)) * p^(a η)`
      have hexp : 1 + (a : ℝ) * (η * Real.log 2) ≤ Real.exp ((a : ℝ) * (η * Real.log 2)) := by
        linarith [Real.add_one_le_exp ((a : ℝ) * (η * Real.log 2))]
      have h2pow : Real.exp ((a : ℝ) * (η * Real.log 2)) = (2 : ℝ) ^ ((a : ℝ) * η) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hle_p : (2 : ℝ) ^ ((a : ℝ) * η) ≤ (p : ℝ) ^ ((a : ℝ) * η) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hppos _)]
      have hmul : ((a + 1 : ℕ) : ℝ) ≤ (1 + 1 / (η * Real.log 2)) * (1 + (a : ℝ) * (η * Real.log 2)) := by
        push_cast
        have hpos' : 0 < η * Real.log 2 := mul_pos hη hlog2
        have : (1 + 1 / (η * Real.log 2)) * (1 + (a : ℝ) * (η * Real.log 2)) - ((a : ℝ) + 1) =
            (a : ℝ) * (η * Real.log 2) + 1 / (η * Real.log 2) := by
          field_simp; ring
        have hnn : 0 ≤ (a : ℝ) * (η * Real.log 2) + 1 / (η * Real.log 2) := by positivity
        linarith
      calc ((a + 1 : ℕ) : ℝ)
          ≤ (1 + 1 / (η * Real.log 2)) * (1 + (a : ℝ) * (η * Real.log 2)) := hmul
        _ ≤ (1 + 1 / (η * Real.log 2)) * (p : ℝ) ^ ((a : ℝ) * η) :=
            mul_le_mul_of_nonneg_left (hexp.trans (h2pow.le.trans hle_p)) (by positivity)
    · -- `p > P₀ ≥ 2^(1/η)`, so `p^η ≥ 2`, hence `p^(a η) ≥ 2^a ≥ a + 1`.
      push Not at hle
      have h2_le_pη : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        have h1 : (2 : ℝ) ^ (1 / η) ≤ (P₀ : ℝ) := Nat.le_ceil _
        have h2 : (P₀ : ℝ) < (p : ℝ) := by exact_mod_cast hle
        have h3 : ((2 : ℝ) ^ (1 / η)) ^ η ≤ (p : ℝ) ^ η :=
          Real.rpow_le_rpow (by positivity) (h1.trans h2.le) hη.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne',
          Real.rpow_one] at h3
        exact h3
      have hpow : ((2 : ℝ) ^ a) ≤ (p : ℝ) ^ ((a : ℝ) * η) := by
        rw [mul_comm, Real.rpow_mul hppos.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) h2_le_pη a
      have ha2 : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        exact_mod_cast (Nat.lt_two_pow_self (n := a) : a < 2 ^ a)
      rw [div_le_one (Real.rpow_pos_of_pos hppos _)]
      exact ha2.trans hpow
  let M : ℝ := 1 + 1 / (η * Real.log 2)
  have hM1 : 1 ≤ M := by
    have : 0 < 1 / (η * Real.log 2) := div_pos one_pos (mul_pos hη (Real.log_pos one_lt_two))
    linarith
  refine ⟨M ^ (P₀ + 1), by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have htau : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_rpow : (n : ℝ) ^ η = ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * η) := by
    have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    conv_lhs => rw [← hprod, Nat.cast_prod]
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) η), htau, hn_rpow,
    ← Finset.prod_div_distrib]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((n.factorization p : ℝ) * η)
      ≤ ∏ p ∈ n.primeFactors, (if p ≤ P₀ then M else 1) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hfac : 1 ≤ n.factorization p := by
          rw [← Nat.support_factorization] at hp
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        exact hprime_bound p hpp _ hfac
    _ = ∏ _p ∈ n.primeFactors.filter (fun p => p ≤ P₀), M := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = M ^ ((n.primeFactors.filter (fun p => p ≤ P₀)).card) := Finset.prod_const M
    _ ≤ M ^ (P₀ + 1) := by
        refine pow_le_pow_right₀ hM1 ?_
        have hsub : n.primeFactors.filter (fun p => p ≤ P₀) ⊆ Finset.range (P₀ + 1) := by
          intro p hp
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        exact (Finset.card_le_card hsub).trans (by simp)

/-- If `n ≥ 1` is `u`-rough with `u > 1`, then `u ^ (#n.primeFactors) ≤ n` and hence
`#(rad n).divisors = 2 ^ (#n.primeFactors) ≤ 2 ^ ⌊log n / log u⌋`. -/
lemma rad_divisors_card_le_of_isRough {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 1 < u)
    (hrough : IsRough u n) :
    ((rad n).divisors.card : ℝ) ≤ (2 : ℝ) ^ (Real.log (n : ℝ) / Real.log u) := by
  have hn0 : n ≠ 0 := by omega
  have hcard_rad : (rad n).divisors.card = 2 ^ n.primeFactors.card := by
    have h := Nat.card_divisors (rad_ne_zero n)
    rw [h]
    have hpf : (rad n).primeFactors = n.primeFactors := by
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, rad_ne_zero, not_false_eq_true, and_true, hn0]
      exact ⟨fun ⟨hp, hpr⟩ => ⟨hp, ((prime_dvd_rad_iff hp).mp hpr).1⟩,
        fun ⟨hp, hpn⟩ => ⟨hp, (prime_dvd_rad_iff hp).mpr ⟨hpn, hn0⟩⟩⟩
    rw [hpf]
    have hfac : ∀ p ∈ n.primeFactors, (rad n).factorization p = 1 := by
      intro p hp
      have h1 : 1 ≤ (rad n).factorization p := by
        rw [← hpf, ← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have h2 := (Nat.squarefree_iff_factorization_le_one (rad_ne_zero n)).mp (rad_squarefree n) p
      omega
    calc ∏ p ∈ n.primeFactors, ((rad n).factorization p + 1)
        = ∏ _p ∈ n.primeFactors, 2 := Finset.prod_congr rfl fun p hp => by rw [hfac p hp]
      _ = 2 ^ n.primeFactors.card := Finset.prod_const 2
  have hu_pow : u ^ n.primeFactors.card ≤ (n : ℝ) := by
    have hrad_le : (rad n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) (rad_dvd hn0)
    have hprod_ge : u ^ n.primeFactors.card ≤ (rad n : ℝ) := by
      unfold rad
      rw [Nat.cast_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun p hp => ?_
      have hp' := Nat.mem_primeFactors.mp hp
      exact (hrough p hp'.1 hp'.2.1).le
    exact hprod_ge.trans hrad_le
  have hlog_u : 0 < Real.log u := Real.log_pos hu
  have homega_le : (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log u := by
    rw [le_div_iff₀ hlog_u]
    have h1 := Real.log_le_log (pow_pos (by linarith) _) hu_pow
    rwa [Real.log_pow] at h1
  rw [hcard_rad, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) homega_le

/-! ### Section 6: Elementary Mertens-3 lower bound (no PNT required!) -/

/-- Every integer `1 ≤ n ≤ N` is `N`-smooth, giving the completely elementary lower bound
`log(N + 1) ≤ ∑_{n=1}^N 1/n ≤ ∏_{p ≤ N} (1 - 1/p)⁻¹`. -/
lemma log_le_prod_inv_one_sub_prime (u : ℝ) (hu : 1 ≤ u) :
    Real.log (u + 1) / 2 ≤
      ∏ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let N := ⌊u⌋₊
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt := Nat.lt_floor_add_one u
    change u < (N : ℝ) + 1 at hlt
    rw [h0] at hlt; norm_num at hlt; linarith)
  have hgeom : ∀ p ∈ S, ∑ a ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ a) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hpp := hS p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hsum_eq : ∑ a ∈ Finset.range (N + 1), (1 : ℝ) / ((p : ℝ) ^ a) =
        ∑ a ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ a :=
      Finset.sum_congr rfl fun a _ => by rw [one_div, inv_pow]
    rw [hsum_eq]
    have hgs := hasSum_geometric_of_lt_one (by positivity) hinv_lt
    exact hgs.summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity) |>.trans_eq hgs.tsum_eq
  let box := Fintype.piFinset (fun _ : S => Finset.range (N + 1))
  let toExp (n : ℕ) : (p : S) → ℕ := fun p => n.factorization p.1
  have hmap : ∀ n ∈ Finset.Icc 1 N, toExp n ∈ box := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    dsimp only [toExp]
    have hpp := hS p.1 p.2
    have hpow_le : p.1 ^ n.factorization p.1 ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
    have hlt : n.factorization p.1 < 2 ^ n.factorization p.1 := Nat.lt_two_pow_self
    have h2le : 2 ^ n.factorization p.1 ≤ p.1 ^ n.factorization p.1 :=
      Nat.pow_le_pow_left hpp.two_le _
    omega
  have hinj : Set.InjOn toExp (Finset.Icc 1 N : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ heq
    rcases Finset.mem_Icc.mp h₁ with ⟨h11, h1N⟩
    rcases Finset.mem_Icc.mp h₂ with ⟨h21, h2N⟩
    have hfac : n₁.factorization = n₂.factorization := by
      ext p
      by_cases hp : p ∈ S
      · exact congrFun heq ⟨p, hp⟩
      · have hzero : ∀ n : ℕ, 1 ≤ n → n ≤ N → n.factorization p = 0 := by
          intro n hn1 hnN
          by_contra hne
          have hmem : p ∈ n.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
          have hp' := Nat.mem_primeFactors.mp hmem
          exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨hp'.1.one_le, (Nat.le_of_dvd (by omega) hp'.2.1).trans hnN⟩, hp'.1⟩)
        rw [hzero n₁ h11 h1N, hzero n₂ h21 h2N]
    rw [← Nat.prod_factorization_pow_eq_self (by omega : n₁ ≠ 0),
        ← Nat.prod_factorization_pow_eq_self (by omega : n₂ ≠ 0), hfac]
  have hval : ∀ n ∈ Finset.Icc 1 N,
      (1 : ℝ) / (n : ℝ) = ∏ p : S, (1 : ℝ) / ((p.1 : ℝ) ^ (toExp n p)) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hsub : n.primeFactors ⊆ S := by
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hp'.1.one_le, (Nat.le_of_dvd (by omega) hp'.2.1).trans hnN⟩, hp'.1⟩
    have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      have h : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
      conv_lhs => rw [← h]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
    rw [hprod, one_div, ← Finset.prod_inv_distrib]
    symm
    rw [Finset.prod_coe_sort S (fun p => (1 : ℝ) / ((p : ℝ) ^ n.factorization p))]
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun p _ => by simp [one_div]
    · intro p _ hpnot
      have h0 : n.factorization p = 0 := by
        rw [← Nat.support_factorization] at hpnot
        exact Finsupp.notMem_support_iff.mp hpnot
      simp [h0]
  have hharm_le : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)
        = ∑ e ∈ (Finset.Icc 1 N).image toExp, ∏ p : S, (1 : ℝ) / ((p.1 : ℝ) ^ (e p)) := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl hval
      _ ≤ ∑ e ∈ box, ∏ p : S, (1 : ℝ) / ((p.1 : ℝ) ^ (e p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ p : S, ∑ a ∈ Finset.range (N + 1), (1 : ℝ) / ((p.1 : ℝ) ^ a) := by
          simpa [box] using (Finset.prod_univ_sum (fun _ : S => Finset.range (N + 1))
            (fun (p : S) (a : ℕ) => (1 : ℝ) / ((p.1 : ℝ) ^ a))).symm
      _ ≤ ∏ p : S, (1 - (p.1 : ℝ)⁻¹)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (fun p _ => hgeom p.1 p.2)
      _ = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := Finset.prod_coe_sort S (fun p => (1 - (p : ℝ)⁻¹)⁻¹)
  -- Compare `log (u + 1) / 2 ≤ log (N + 1)` (since `u < N + 1` implies `u + 1 ≤ (N + 1)²` for `N ≥ 1`).
  have hlog_half : Real.log (u + 1) / 2 ≤ Real.log ((N : ℝ) + 1) := by
    have hu_lt : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
    have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hsq : u + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    have h := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  exact hlog_half.trans ((log_succ_le_sum_inv_Icc N).trans hharm_le)

lemma log_two_mul_le_four_prod_inv_one_sub_prime (u : ℝ) (hu : 1 ≤ u) :
    Real.log (2 * u) / 4 ≤
      ∏ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h := log_le_prod_inv_one_sub_prime u hu
  have h2u : 2 * u ≤ (u + 1) ^ 2 := by nlinarith
  have hlog : Real.log (2 * u) ≤ 2 * Real.log (u + 1) := by
    have := Real.log_le_log (by linarith) h2u
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  linarith

end TruncatedMangoldtHolder

