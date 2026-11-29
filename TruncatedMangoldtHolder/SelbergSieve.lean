import Mathlib
import TruncatedMangoldtHolder.Defs
import TruncatedMangoldtHolder.ArithTools
import TruncatedMangoldtHolder.PrimeCosineBound
import TruncatedMangoldtHolder.HingeKernel

/-!
# Self-Contained Selberg Upper-Bound Sieve and Bilinear Factorization Lemma

This file proves a complete, self-contained Selberg upper-bound sieve (for general multiplicative
sieve dimension `ν(p) ∈ {1, 2}`), together with the three consequences needed by our main theorems:

* `two_form_rough_count_bound`: upper bound for the number of integers `n ∈ [N₁, N₂]` with
  `k₁ ∣ n`, `(n / k₁)` `u₁`-rough, `k₂ ∣ (n + h)`, and `((n + h) / k₂)` `u₂`-rough.
* `one_form_rough_count_bound` and `one_form_rough_s_sum_bin`: upper bound for the number of
  `u`-rough integers in an interval `[A, B]` and the `s(m)/m`-weighted sum over `u`-rough integers
  in a multiplicative bin `[A, B]` (`A ≤ B ≤ 4 A`).
* `SieveLabel`, `labelMass`, `MajorizesOn`, and `bilinear_label_bound`: the **Bilinear
  Factorization Lemma**, which decouples the two shifted endpoints `n` and `n + h` whenever each
  endpoint weight is majorized by a finite family of `(k, u, w)` divisibility-and-roughness labels.
-/

open scoped BigOperators
open Classical

namespace TruncatedMangoldtHolder

private lemma mem_squarefreeOn_pf {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {m : ℕ} :
    m ∈ squarefreeOn P ↔ Squarefree m ∧ m.primeFactors ⊆ P := by
  rw [mem_squarefreeOn_iff hP]
  constructor
  · rintro ⟨_, hsq, hpf⟩
    exact ⟨hsq, fun p hp => hpf p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  · rintro ⟨hsq, hpf⟩
    exact ⟨hsq.ne_zero, hsq, fun p hp hpm => hpf (Nat.mem_primeFactors.mpr ⟨hp, hpm, hsq.ne_zero⟩)⟩

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    nlinarith

private lemma prod_le_prod_of_subset_of_one_le_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf_nn : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf_nn
  have h2 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real _ _ fun i hi =>
    hf1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  exact le_mul_of_one_le_left h1 h2

/-! ### Section 1: CRT residue-class counting for squarefree moduli -/

/-- Exact residue-class counting in `range N`: for `m ≥ 1` and any subset `R ⊆ ZMod m`,
the number of `t ∈ range N` with `(t : ZMod m) ∈ R` differs from `N * |R| / m` by at most `|R|`. -/
lemma card_filter_zmod_sub_main_le (N m : ℕ) (hm : 1 ≤ m) (R : Finset (ZMod m)) :
    |((((Finset.range N).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card : ℝ) -
      (N : ℝ) * (R.card : ℝ) / (m : ℝ))| ≤ (R.card : ℝ) := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : 0 < m := by omega
  -- Count in any complete block `[a, a + m)` is exact: `R.card`.
  have hblock : ∀ a : ℕ,
      ((Finset.Ico a (a + m)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card = R.card := by
    intro a
    refine Finset.card_bij (fun t _ => (t : ZMod m)) ?_ ?_ ?_
    · intro t ht; exact (Finset.mem_filter.mp ht).2
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp ht₁).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp ht₂).1
      have hmod : t₁ ≡ t₂ [MOD m] := (ZMod.natCast_eq_natCast_iff t₁ t₂ m).mp heq
      have hdvd : (m : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : k = 0 := by
        have hlt : -(m : ℤ) < (t₁ : ℤ) - (t₂ : ℤ) ∧ (t₁ : ℤ) - (t₂ : ℤ) < (m : ℤ) := by omega
        rw [hk] at hlt
        nlinarith
      subst hk0; simp at hk; omega
    · intro r hr
      let t0 : ℕ := a + ((r - (a : ZMod m)).val)
      have hlt : (r - (a : ZMod m)).val < m := ZMod.val_lt _
      refine ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · dsimp only [t0]
        rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
        exact hr
      · dsimp only [t0]
        rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
  -- Count in any partial block `[a, a + r)` with `r < m` is `≤ R.card`.
  have hpart : ∀ a r : ℕ, r < m →
      ((Finset.Ico a (a + r)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card ≤ R.card := by
    intro a r hr
    calc ((Finset.Ico a (a + r)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card
        ≤ ((Finset.Ico a (a + m)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))
      _ = R.card := hblock a
  -- Induction on `q = N / m` gives `q * R.card ≤ count ≤ (q + 1) * R.card`.
  have hfull : ∀ q : ℕ,
      ((Finset.range (q * m)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card = q * R.card := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.range ((q + 1) * m) = Finset.range (q * m) ∪ Finset.Ico (q * m) (q * m + m) := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; ring_nf; omega
      have hdisj : Disjoint (Finset.range (q * m)) (Finset.Ico (q * m) (q * m + m)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
      rw [ih, hblock (q * m)]
      ring
  set q := N / m
  set r := N % m
  have hN_eq : N = q * m + r := (Nat.div_add_mod' N m).symm
  have hr_lt : r < m := Nat.mod_lt N hm_pos
  have hsplit : Finset.range N = Finset.range (q * m) ∪ Finset.Ico (q * m) (q * m + r) := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (q * m)) (Finset.Ico (q * m) (q * m + r)) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hcard_eq : ((Finset.range N).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card =
      q * R.card + ((Finset.Ico (q * m) (q * m + r)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj), hfull q]
  have hrem_le : ((Finset.Ico (q * m) (q * m + r)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card ≤ R.card :=
    hpart (q * m) r hr_lt
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hN_real : (N : ℝ) * (R.card : ℝ) / (m : ℝ) = (q : ℝ) * (R.card : ℝ) + ((r : ℝ) / (m : ℝ)) * (R.card : ℝ) := by
    have h1 : (N : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hN_eq
    rw [h1, add_mul, add_div, mul_right_comm (q : ℝ) (m : ℝ), mul_div_cancel_right₀ _ hmR.ne', mul_div_right_comm]
  have hrat_nn : 0 ≤ (r : ℝ) / (m : ℝ) := by positivity
  have hrat_le1 : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hr_lt.le)
  rw [hcard_eq, Nat.cast_add, Nat.cast_mul, hN_real]
  rw [abs_le]
  have hrem_R : (((Finset.Ico (q * m) (q * m + r)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card : ℝ) ≤ (R.card : ℝ) := by
    exact_mod_cast hrem_le
  have hrem_nn : (0 : ℝ) ≤ (((Finset.Ico (q * m) (q * m + r)).filter (fun t : ℕ => (t : ZMod m) ∈ R)).card : ℝ) :=
    Nat.cast_nonneg _
  constructor <;> nlinarith

/-- For a squarefree modulus `m` whose prime factors all lie in `P`, the CRT set of solutions
`{t ∈ ZMod m : ∀ p ∈ m.primeFactors, (t : ZMod p) ∈ E p}` has cardinality `∏ p ∈ m.primeFactors, (E p).card`. -/
lemma card_zmod_crt_filter {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (p : ℕ) → Finset (ZMod p)) {m : ℕ} [NeZero m] (hm : m ∈ squarefreeOn P) :
    (Finset.univ.filter (fun x : ZMod m => ∀ p ∈ m.primeFactors, (x.val : ZMod p) ∈ E p)).card =
      ∏ p ∈ m.primeFactors, (E p).card := by
  suffices h : ∀ (k m : ℕ) [NeZero m], m ∈ squarefreeOn P → m.primeFactors.card = k →
      (Finset.univ.filter (fun x : ZMod m => ∀ p ∈ m.primeFactors, (x.val : ZMod p) ∈ E p)).card =
        ∏ p ∈ m.primeFactors, (E p).card from h m.primeFactors.card m hm rfl
  intro k
  induction k with
  | zero =>
    intro m _ hm hcard
    rcases (mem_squarefreeOn_pf hP).mp hm with ⟨hm_sq, _⟩
    have hm0 : m ≠ 0 := hm_sq.ne_zero
    have hm1 : m = 1 := by
      by_contra hne
      have hgt1 : 1 < m := by omega
      have := (Nat.nonempty_primeFactors.mpr hgt1).card_pos
      omega
    subst hm1
    simp
  | succ k ih =>
    intro m _ hm hcard
    rcases (mem_squarefreeOn_pf hP).mp hm with ⟨hm_sq, hm_pf⟩
    have hm0 : m ≠ 0 := hm_sq.ne_zero
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨m', rfl⟩ := Nat.dvd_of_mem_primeFactors hp_mem
    have hm'0 : m' ≠ 0 := right_ne_zero_of_mul hm0
    have hcop : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr fun hdvd =>
      hp.not_isUnit (hm_sq p (mul_dvd_mul_left p hdvd))
    have hm'_sq : Squarefree m' := hm_sq.squarefree_of_dvd (dvd_mul_left m' p)
    have hpf : (p * m').primeFactors = insert p m'.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hm'0, hp.primeFactors]; ext q; simp
    have hp_not_mem : p ∉ m'.primeFactors := fun h =>
      hp.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mem_primeFactors h)
    have hm'_mem : m' ∈ squarefreeOn P :=
      (mem_squarefreeOn_pf hP).mpr ⟨hm'_sq, fun q hq => hm_pf (by rw [hpf]; exact Finset.mem_insert_of_mem hq)⟩
    have hcard' : m'.primeFactors.card = k := by
      rw [hpf, Finset.card_insert_of_notMem hp_not_mem] at hcard; omega
    have : NeZero (p * m') := ⟨hm0⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero m' := ⟨hm'0⟩
    rw [hpf, Finset.prod_insert hp_not_mem, ← ih m' hm'_mem hcard']
    -- Biject via `ZMod.chineseRemainder hcop : ZMod (p * m') ≃+* ZMod p × ZMod m'`!
    let e := ZMod.chineseRemainder hcop
    have hbij :
        (Finset.univ.filter (fun x : ZMod (p * m') =>
          ∀ q ∈ insert p m'.primeFactors, (x.val : ZMod q) ∈ E q)).card =
        (E p ×ˢ Finset.univ.filter (fun y : ZMod m' =>
          ∀ q ∈ m'.primeFactors, (y.val : ZMod q) ∈ E q)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        have hcond := (Finset.mem_filter.mp hx).2
        have hcast : e x = ((x.val : ZMod p), (x.val : ZMod m')) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          rw [map_natCast]; rfl
        have hp_cast : (e x).1 = (x.val : ZMod p) := congrArg Prod.fst hcast
        have hm'_cast : ∀ q ∈ m'.primeFactors, ((e x).2.val : ZMod q) = (x.val : ZMod q) := by
          intro q hq
          have hqdvd : q ∣ m' := Nat.dvd_of_mem_primeFactors hq
          have h2 : (e x).2 = (x.val : ZMod m') := congrArg Prod.snd hcast
          rw [h2, ZMod.val_natCast]
          have hdiv : x.val = m' * (x.val / m') + x.val % m' := (Nat.div_add_mod x.val m').symm
          have hm'_zero : (m' : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m' q).mpr hqdvd
          conv_rhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, hm'_zero, zero_mul, zero_add]
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rw [hp_cast]; exact hcond p (Finset.mem_insert_self p _)
        · intro q hq; rw [hm'_cast q hq]; exact hcond q (Finset.mem_insert_of_mem hq)
      · intro x₁ _ x₂ _ heq; exact e.injective heq
      · intro pair hpair
        rcases Finset.mem_product.mp hpair with ⟨hp_mem_E, hy_mem⟩
        have hy_cond := (Finset.mem_filter.mp hy_mem).2
        refine ⟨e.symm pair, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply pair⟩
        intro q hq
        have hx := e.apply_symm_apply pair
        have hcast : e (e.symm pair) = (((e.symm pair).val : ZMod p), ((e.symm pair).val : ZMod m')) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (e.symm pair)]
          rw [map_natCast]; rfl
        rcases Finset.mem_insert.mp hq with rfl | hqm'
        · have hp_cast : (e (e.symm pair)).1 = ((e.symm pair).val : ZMod q) := congrArg Prod.fst hcast
          rw [← hp_cast, hx]; exact hp_mem_E
        · have hqdvd : q ∣ m' := Nat.dvd_of_mem_primeFactors hqm'
          have h2 : (e (e.symm pair)).2 = ((e.symm pair).val : ZMod m') := congrArg Prod.snd hcast
          have hmod : (pair.2.val : ZMod q) = ((e.symm pair).val : ZMod q) := by
            conv_lhs => rw [← hx, h2, ZMod.val_natCast]
            have hdiv : (e.symm pair).val = m' * ((e.symm pair).val / m') + (e.symm pair).val % m' :=
              (Nat.div_add_mod _ m').symm
            have hm'_zero : (m' : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m' q).mpr hqdvd
            conv_rhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, hm'_zero, zero_mul, zero_add]
          rw [← hmod]
          exact hy_cond q hqm'
    rw [hbij, Finset.card_product]

/-- Counting `t ∈ range N` satisfying `∀ p ∈ m.primeFactors, (t : ZMod p) ∈ E p` via CRT. -/
lemma card_filter_crt_sub_main_le (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (p : ℕ) → Finset (ZMod p)) {m : ℕ} (hm : m ∈ squarefreeOn P) :
    |((((Finset.range N).filter (fun t : ℕ => ∀ p ∈ m.primeFactors, (t : ZMod p) ∈ E p)).card : ℝ) -
      (N : ℝ) * ((∏ p ∈ m.primeFactors, ((E p).card : ℝ)) / (m : ℝ)))| ≤
      ∏ p ∈ m.primeFactors, ((E p).card : ℝ) := by
  rcases (mem_squarefreeOn_pf hP).mp hm with ⟨hm_sq, _⟩
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_sq.ne_zero
  have : NeZero m := ⟨hm_sq.ne_zero⟩
  let R : Finset (ZMod m) := Finset.univ.filter (fun x : ZMod m => ∀ p ∈ m.primeFactors, (x.val : ZMod p) ∈ E p)
  have hR_card : R.card = ∏ p ∈ m.primeFactors, (E p).card := card_zmod_crt_filter hP E hm
  have hfilt_eq :
      (Finset.range N).filter (fun t : ℕ => ∀ p ∈ m.primeFactors, (t : ZMod p) ∈ E p) =
      (Finset.range N).filter (fun t : ℕ => (t : ZMod m) ∈ R) := by
    ext t
    simp only [Finset.mem_filter, R, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hcast : (((t : ZMod m).val : ℕ) : ZMod p) = (t : ZMod p) := by
      rw [ZMod.val_natCast]
      have hdiv : t = m * (t / m) + t % m := (Nat.div_add_mod t m).symm
      have hm_zero : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpdvd
      conv_rhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, hm_zero, zero_mul, zero_add]
    rw [hcast]
  rw [hfilt_eq]
  have hbound := card_filter_zmod_sub_main_le N m hm1 R
  rw [hR_card, Nat.cast_prod] at hbound
  simpa only [mul_div_assoc] using hbound

/-! ### Section 2: Abstract Selberg upper-bound sieve -/

/-- Multiplicative divisor sum `∑_{a ∣ d} ∏_{p ∈ a.primeFactors} f p = ∏_{p ∈ d.primeFactors} (1 + f p)`
for any squarefree `d`. -/
lemma sum_divisors_prod_primeFactors {d : ℕ} (hd : Squarefree d) (f : ℕ → ℝ) :
    ∑ a ∈ d.divisors, (∏ p ∈ a.primeFactors, f p) = ∏ p ∈ d.primeFactors, (1 + f p) := by
  have hd_eq : d.divisors = squarefreeOn d.primeFactors := by
    ext a
    rw [mem_squarefreeOn_pf (fun _ hp => Nat.prime_of_mem_primeFactors hp), Nat.mem_divisors]
    constructor
    · rintro ⟨had, hd0⟩
      refine ⟨hd.squarefree_of_dvd had, fun p hp => ?_⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans had, hd0⟩
    · rintro ⟨hasq, hapf⟩
      refine ⟨?_, hd.ne_zero⟩
      have h1 : a = ∏ p ∈ a.primeFactors, p := by
        have := Nat.prod_primeFactors_of_squarefree hasq; exact this.symm
      have h2 : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
      rw [h1, h2]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hapf
  rw [hd_eq]
  refine (sum_squarefreeOn_eq_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (f := fun a => ∏ p ∈ a.primeFactors, f p) (by simp) (fun a b hcop => ?_)).trans ?_
  · by_cases ha : a = 0
    · subst ha; simp only [zero_mul, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
      -- Wait: `a = 0` and `Coprime 0 b` implies `b = 1`!
      have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
      subst hb1; simp
    · by_cases hb : b = 0
      · subst hb
        have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
        subst ha1; simp
      · have hdisj : Disjoint a.primeFactors b.primeFactors := by
          rw [Finset.disjoint_left]; intro p hpa hpb
          have hp := Nat.prime_of_mem_primeFactors hpa
          have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
          rw [hcop.gcd_eq_one] at hdvd; exact hp.not_dvd_one hdvd
        rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Nat.prime_of_mem_primeFactors hp).primeFactors, Finset.prod_singleton]

/-- **Abstract Selberg Upper-Bound Sieve:**
Let `P` be a finite set of primes, `E p ⊆ ZMod p` a forbidden residue set of size `1 ≤ |E p| < p`
for each `p ∈ P`, and `D ≥ 1` a sieve level. Let `𝒟 = {d ∈ squarefreeOn P | d ≤ D}`,
`ω(d) = ∏_{p ∣ d} |E p|`, `g(d) = ∏_{p ∣ d} (|E p| / (p - |E p|))`, and `S = ∑_{d ∈ 𝒟} g(d)`.
Then for every `N : ℕ`,
`#{t ∈ range N : ∀ p ∈ P, (t : ZMod p) ∉ E p} ≤ N / S + (∑_{d ∈ 𝒟} ω(d))²`. -/
theorem selberg_upper_bound (N D : ℕ) (hD : 1 ≤ D)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (p : ℕ) → Finset (ZMod p))
    (hE_pos : ∀ p ∈ P, 1 ≤ (E p).card)
    (hE_lt : ∀ p ∈ P, (E p).card < p) :
    let 𝒟 : Finset ℕ := (squarefreeOn P).filter (fun d => d ≤ D)
    let ω : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, ((E p).card : ℝ)
    let g : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (((E p).card : ℝ) / ((p : ℝ) - ((E p).card : ℝ)))
    let S : ℝ := ∑ d ∈ 𝒟, g d
    (((Finset.range N).filter (fun t : ℕ => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card : ℝ) ≤
      (N : ℝ) / S + (∑ d ∈ 𝒟, ω d) ^ 2 := by
  intro 𝒟 ω g S
  -- Basic positivity & multiplicativity properties of `ω` and `g` on `squarefreeOn P`.
  have h1_mem_sq : (1 : ℕ) ∈ squarefreeOn P := (mem_squarefreeOn_pf hP).mpr ⟨squarefree_one, by simp⟩
  have h1_mem_D : (1 : ℕ) ∈ 𝒟 := Finset.mem_filter.mpr ⟨h1_mem_sq, hD⟩
  have hg_pos : ∀ d ∈ squarefreeOn P, 0 < g d := by
    intro d hd
    have hpf := ((mem_squarefreeOn_pf hP).mp hd).2
    refine Finset.prod_pos fun p hp => ?_
    have hpP := hpf hp
    have h1 : (0 : ℝ) < ((E p).card : ℝ) := by exact_mod_cast hE_pos p hpP
    have h2 : (0 : ℝ) < (p : ℝ) - ((E p).card : ℝ) := by
      have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p hpP
      linarith
    exact div_pos h1 h2
  have hω_pos : ∀ d ∈ squarefreeOn P, 0 < ω d := by
    intro d hd
    have hpf := ((mem_squarefreeOn_pf hP).mp hd).2
    refine Finset.prod_pos fun p hp => by exact_mod_cast hE_pos p (hpf hp)
  have hω_ge1 : ∀ d ∈ squarefreeOn P, 1 ≤ ω d := by
    intro d hd
    have hpf := ((mem_squarefreeOn_pf hP).mp hd).2
    refine one_le_prod_real _ _ fun p hp => by exact_mod_cast hE_pos p (hpf hp)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by simp [g] : (0 : ℝ) < g 1)
      (Finset.single_le_sum (fun d hd => (hg_pos d (Finset.mem_filter.mp hd).1).le) h1_mem_D)
  have hg_mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b ha hb hcop
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]; intro p hpa hpb
      have hp := Nat.prime_of_mem_primeFactors hpa
      have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hcop.gcd_eq_one] at hdvd; exact hp.not_dvd_one hdvd
    dsimp only [g]; rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
  have hω_mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → ω (a * b) = ω a * ω b := by
    intro a b ha hb hcop
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]; intro p hpa hpb
      have hp := Nat.prime_of_mem_primeFactors hpa
      have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hcop.gcd_eq_one] at hdvd; exact hp.not_dvd_one hdvd
    dsimp only [ω]; rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
  -- Define the optimal Selberg weights `lam d` for `d ∈ 𝒟`.
  let lam : ℕ → ℝ := fun d =>
    (ArithmeticFunction.moebius d : ℝ) / S * ((d : ℝ) / ω d) *
      ∑ m ∈ 𝒟.filter (fun m => d ∣ m), g m
  have hlam1 : lam 1 = 1 := by
    dsimp only [lam, ω]
    have hfilt : 𝒟.filter (fun m => 1 ∣ m) = 𝒟 := by ext m; simp
    rw [hfilt, ArithmeticFunction.moebius_apply_one, Nat.primeFactors_one, Finset.prod_empty]
    simp only [Int.cast_one, Nat.cast_one, div_one, mul_one]
    exact one_div_mul_cancel hS_pos.ne'
  -- Miracle 2: for every `a ∈ 𝒟`, `∑_{d ∈ 𝒟, a ∣ d} lam d * (ω d / d) = μ(a) g(a) / S`.
  have hdiag_inner : ∀ a ∈ 𝒟,
      ∑ d ∈ 𝒟.filter (fun d => a ∣ d), lam d * (ω d / (d : ℝ)) =
        (ArithmeticFunction.moebius a : ℝ) * g a / S := by
    intro a ha
    have ha_sq : Squarefree a := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp ha).1).1
    have hterm : ∀ d ∈ 𝒟.filter (fun d => a ∣ d),
        lam d * (ω d / (d : ℝ)) =
          (1 / S) * ∑ m ∈ 𝒟.filter (fun m => d ∣ m), (ArithmeticFunction.moebius d : ℝ) * g m := by
      intro d hd
      have hd_sq := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero ((mem_squarefreeOn_pf hP).mp hd_sq.1).1.ne_zero
      have hωd := (hω_pos d hd_sq.1).ne'
      dsimp only [lam]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      field_simp [hS_pos.ne', hd_pos.ne', hωd]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    -- Swap sums over `d` and `m`: `∑_{d ∈ 𝒟, a ∣ d} ∑_{m ∈ 𝒟, d ∣ m} μ(d) g(m) = ∑_{m ∈ 𝒟, a ∣ m} g(m) ∑_{d : a ∣ d ∧ d ∣ m} μ(d)`.
    have hswap :
        ∑ d ∈ 𝒟.filter (fun d => a ∣ d), ∑ m ∈ 𝒟.filter (fun m => d ∣ m), (ArithmeticFunction.moebius d : ℝ) * g m =
        ∑ m ∈ 𝒟.filter (fun m => a ∣ m), g m *
          ∑ d ∈ m.divisors.filter (fun d => a ∣ d), (ArithmeticFunction.moebius d : ℝ) := by
      have h1 : ∀ d ∈ 𝒟.filter (fun d => a ∣ d),
          ∑ m ∈ 𝒟.filter (fun m => d ∣ m), (ArithmeticFunction.moebius d : ℝ) * g m =
          ∑ m ∈ 𝒟.filter (fun m => a ∣ m), if d ∣ m then (ArithmeticFunction.moebius d : ℝ) * g m else 0 := by
        intro d hd
        have had : a ∣ d := (Finset.mem_filter.mp hd).2
        rw [← Finset.sum_filter]
        congr 1; ext m; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, hdm⟩ => ⟨⟨hm, had.trans hdm⟩, hdm⟩, fun ⟨⟨hm, _⟩, hdm⟩ => ⟨hm, hdm⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmD := (Finset.mem_filter.mp hm).1
      have hm_sq : Squarefree m := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hmD).1).1
      have hm_pf := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hmD).1).2
      have hm_le : m ≤ D := (Finset.mem_filter.mp hmD).2
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hset : (𝒟.filter (fun d => a ∣ d)).filter (fun d => d ∣ m) = m.divisors.filter (fun d => a ∣ d) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, had⟩, hdm⟩; exact ⟨⟨hdm, hm_sq.ne_zero⟩, had⟩
        · rintro ⟨⟨hdm, _⟩, had⟩
          refine ⟨⟨Finset.mem_filter.mpr ⟨(mem_squarefreeOn_pf hP).mpr ⟨hm_sq.squarefree_of_dvd hdm, fun p hp => ?_⟩,
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_sq.ne_zero) hdm).trans hm_le⟩, had⟩, hdm⟩
          exact hm_pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans hdm, hm_sq.ne_zero⟩)
      rw [hset]
      refine Finset.sum_congr rfl fun d _ => mul_comm _ _
    rw [hswap]
    -- For `m ∈ 𝒟` with `a ∣ m`, `∑_{d ∣ m, a ∣ d} μ(d) = μ(a) * 1_{m = a}`!
    have hinner : ∀ m ∈ 𝒟.filter (fun m => a ∣ m),
        g m * (∑ d ∈ m.divisors.filter (fun d => a ∣ d), (ArithmeticFunction.moebius d : ℝ)) =
          if m = a then (ArithmeticFunction.moebius a : ℝ) * g a else 0 := by
      intro m hm
      have ham : a ∣ m := (Finset.mem_filter.mp hm).2
      have hm_sq : Squarefree m := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
      obtain ⟨r, rfl⟩ := ham
      have ha0 : a ≠ 0 := ha_sq.ne_zero
      have hr0 : r ≠ 0 := right_ne_zero_of_mul hm_sq.ne_zero
      have hcop : Nat.Coprime a r := Nat.coprime_of_squarefree_mul hm_sq
      have hbij : ∑ d ∈ (a * r).divisors.filter (fun d => a ∣ d), (ArithmeticFunction.moebius d : ℝ) =
          (ArithmeticFunction.moebius a : ℝ) * ∑ c ∈ r.divisors, (ArithmeticFunction.moebius c : ℝ) := by
        have hmap : (a * r).divisors.filter (fun d => a ∣ d) = r.divisors.image (fun c => a * c) := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
          constructor
          · rintro ⟨⟨hdar, _⟩, ⟨c, rfl⟩⟩
            exact ⟨c, ⟨(mul_dvd_mul_iff_left ha0).mp hdar, hr0⟩, rfl⟩
          · rintro ⟨c, ⟨hcr, _⟩, rfl⟩
            exact ⟨⟨mul_dvd_mul_left a hcr, mul_ne_zero ha0 hr0⟩, dvd_mul_right a c⟩
        rw [hmap, Finset.sum_image (fun c₁ _ c₂ _ h => mul_left_cancel₀ ha0 h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcop_ac : Nat.Coprime a c := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ac]; push_cast; rfl
      rw [hbij]
      by_cases hr1 : r = 1
      · subst hr1; simp [mul_comm]
      · have hr_gt1 : 1 < r := by omega
        have hne : a * r ≠ a := by
          intro h; have := mul_left_cancel₀ ha0 (h.trans (mul_one a).symm); exact hr1 this
        rw [ite_eq_right hne, sum_moebius_real_eq_zero hr_gt1, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ a]
    have ha_in : a ∈ 𝒟.filter (fun m => a ∣ m) := Finset.mem_filter.mpr ⟨ha, dvd_refl a⟩
    rw [ite_eq_left ha_in]
    ring
  -- Miracle 3: `|lam d| ≤ 1` for every `d ∈ 𝒟`!
  have hlam_le1 : ∀ d ∈ 𝒟, |lam d| ≤ 1 := by
    intro d hd
    have hd_sq_mem := (Finset.mem_filter.mp hd).1
    have hd_sq : Squarefree d := ((mem_squarefreeOn_pf hP).mp hd_sq_mem).1
    have hd_pf := ((mem_squarefreeOn_pf hP).mp hd_sq_mem).2
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    -- Key identity: `(d / ω d) * g d = ∑_{b ∣ d} g b`!
    have hdg_eq : ((d : ℝ) / ω d) * g d = ∑ b ∈ d.divisors, g b := by
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
      have hLHS : ((d : ℝ) / ω d) * g d = ∏ p ∈ d.primeFactors, (1 + ((E p).card : ℝ) / ((p : ℝ) - ((E p).card : ℝ))) := by
        rw [hd_prod]
        dsimp only [ω, g]
        rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpP := hd_pf hp
        have hEp : ((E p).card : ℝ) ≠ 0 := by exact_mod_cast (by have := hE_pos p hpP; omega : (E p).card ≠ 0)
        have hsub : (p : ℝ) - ((E p).card : ℝ) ≠ 0 := by
          have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p hpP
          linarith
        field_simp [hEp, hsub]
        ring
      rw [hLHS, ← sum_divisors_prod_primeFactors hd_sq]
    -- Rewrite `∑_{m ∈ 𝒟, d ∣ m} g m = g d * ∑_{r ∈ 𝒟, r ≤ D / d, Coprime r d} g r`.
    let R_d : Finset ℕ := 𝒟.filter (fun r => d * r ≤ D ∧ Nat.Coprime d r)
    have hsum_m : ∑ m ∈ 𝒟.filter (fun m => d ∣ m), g m = g d * ∑ r ∈ R_d, g r := by
      have hmap : 𝒟.filter (fun m => d ∣ m) = R_d.image (fun r => d * r) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_image, R_d, 𝒟]
        constructor
        · rintro ⟨⟨hm_sq_mem, hmD⟩, ⟨r, rfl⟩⟩
          have hmr_sq : Squarefree (d * r) := ((mem_squarefreeOn_pf hP).mp hm_sq_mem).1
          have hmr_pf := ((mem_squarefreeOn_pf hP).mp hm_sq_mem).2
          have hcop : Nat.Coprime d r := Nat.coprime_of_squarefree_mul hmr_sq
          have hr_sq : Squarefree r := hmr_sq.squarefree_of_dvd (dvd_mul_left r d)
          have hr_pf : r.primeFactors ⊆ P := fun p hp =>
            hmr_pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left r d), hmr_sq.ne_zero⟩)
          have hrD : r ≤ D := (Nat.le_mul_of_pos_left r hd_pos).trans hmD
          exact ⟨r, ⟨⟨(mem_squarefreeOn_pf hP).mpr ⟨hr_sq, hr_pf⟩, hrD⟩, hmD, hcop⟩, rfl⟩
        · rintro ⟨r, ⟨⟨hr_sq_mem, _⟩, hdrD, hcop⟩, rfl⟩
          have hr_sq : Squarefree r := ((mem_squarefreeOn_pf hP).mp hr_sq_mem).1
          have hr_pf := ((mem_squarefreeOn_pf hP).mp hr_sq_mem).2
          have hdr_sq : Squarefree (d * r) := (Nat.squarefree_mul hcop).mpr ⟨hd_sq, hr_sq⟩
          have hdr_pf : (d * r).primeFactors ⊆ P := by
            rw [Nat.primeFactors_mul hd0 hr_sq.ne_zero]
            exact Finset.union_subset hd_pf hr_pf
          exact ⟨⟨(mem_squarefreeOn_pf hP).mpr ⟨hdr_sq, hdr_pf⟩, hdrD⟩, dvd_mul_right d r⟩
      rw [hmap, Finset.sum_image (fun r₁ _ r₂ _ h => mul_left_cancel₀ hd0 h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_mem := (Finset.mem_filter.mp hr).1
      have hr0 : r ≠ 0 := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hr_mem).1).1.ne_zero
      exact hg_mul d r hd0 hr0 (Finset.mem_filter.mp hr).2.2
    -- Now `((d / ω d) * ∑_{m ∈ 𝒟, d ∣ m} g m) = (∑_{b ∣ d} g b) * (∑_{r ∈ R_d} g r) = ∑_{(b, r)} g(b * r) ≤ S`!
    have hprod_le_S : ((d : ℝ) / ω d) * (∑ m ∈ 𝒟.filter (fun m => d ∣ m), g m) ≤ S := by
      rw [hsum_m, ← mul_assoc, hdg_eq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hval : ∀ x ∈ d.divisors ×ˢ R_d, g x.1 * g x.2 = g (x.1 * x.2) := by
        intro x hx
        rcases Finset.mem_product.mp hx with ⟨hb, hr⟩
        have hb0 : x.1 ≠ 0 := (Nat.pos_of_mem_divisors hb).ne'
        have hr0 : x.2 ≠ 0 := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1.ne_zero
        have hcop : Nat.Coprime x.1 x.2 := (Finset.mem_filter.mp hr).2.2.coprime_dvd_left (Nat.dvd_of_mem_divisors hb)
        exact (hg_mul x.1 x.2 hb0 hr0 hcop).symm
      rw [Finset.sum_congr rfl hval]
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ R_d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        dsimp only at heq
        rcases Finset.mem_product.mp hx₁ with ⟨hb1, hr1⟩
        rcases Finset.mem_product.mp hx₂ with ⟨hb2, hr2⟩
        have hcop1 : Nat.Coprime d x₁.2 := (Finset.mem_filter.mp hr1).2.2
        have hcop2 : Nat.Coprime d x₂.2 := (Finset.mem_filter.mp hr2).2.2
        have hg1 : Nat.gcd (x₁.1 * x₁.2) d = x₁.1 := by
          rw [hcop1.symm.gcd_mul_right_cancel x₁.1, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hb1)]
        have hg2 : Nat.gcd (x₂.1 * x₂.2) d = x₂.1 := by
          rw [hcop2.symm.gcd_mul_right_cancel x₂.1, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hb2)]
        have h1eq : x₁.1 = x₂.1 := by rw [← hg1, ← hg2, heq]
        have hb1_0 : x₁.1 ≠ 0 := (Nat.pos_of_mem_divisors hb1).ne'
        have h2eq : x₁.2 = x₂.2 := mul_left_cancel₀ hb1_0 (by rwa [← h1eq] at heq)
        exact Prod.ext h1eq h2eq
      have hsub : (d.divisors ×ˢ R_d).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ 𝒟 := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨⟨b, r⟩, hbr, rfl⟩
        rcases Finset.mem_product.mp hbr with ⟨hb, hr⟩
        have hbd : b ∣ d := Nat.dvd_of_mem_divisors hb
        have hb_le : b ≤ d := Nat.le_of_dvd hd_pos hbd
        have hr_sq_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hr_sq := ((mem_squarefreeOn_pf hP).mp hr_sq_mem).1
        have hr_pf := ((mem_squarefreeOn_pf hP).mp hr_sq_mem).2
        have hdrD := (Finset.mem_filter.mp hr).2.1
        have hcop_dr := (Finset.mem_filter.mp hr).2.2
        have hcop_br : Nat.Coprime b r := hcop_dr.coprime_dvd_left hbd
        have hb_sq : Squarefree b := hd_sq.squarefree_of_dvd hbd
        have hb_pf : b.primeFactors ⊆ P := fun p hp =>
          hd_pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans hbd, hd0⟩)
        refine Finset.mem_filter.mpr ⟨(mem_squarefreeOn_pf hP).mpr
          ⟨(Nat.squarefree_mul hcop_br).mpr ⟨hb_sq, hr_sq⟩, ?_⟩,
          (Nat.mul_le_mul_right r hb_le).trans hdrD⟩
        rw [Nat.primeFactors_mul hb_sq.ne_zero hr_sq.ne_zero]
        exact Finset.union_subset hb_pf hr_pf
      rw [← Finset.sum_image (f := g) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => (hg_pos n (Finset.mem_filter.mp hn).1).le)
    have hμ_abs : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hnn : 0 ≤ ((d : ℝ) / ω d) * ∑ m ∈ 𝒟.filter (fun m => d ∣ m), g m :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg d) (hω_pos d hd_sq_mem).le)
        (Finset.sum_nonneg fun m hm => (hg_pos m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).le)
    dsimp only [lam]
    rw [mul_assoc, abs_mul, abs_div, abs_of_pos hS_pos, abs_of_nonneg hnn]
    calc |(ArithmeticFunction.moebius d : ℝ)| / S * (((d : ℝ) / ω d) * ∑ m ∈ 𝒟.filter (fun m => d ∣ m), g m)
        ≤ (1 / S) * S := mul_le_mul (div_le_div_of_nonneg_right hμ_abs hS_pos.le) hprod_le_S hnn (div_nonneg zero_le_one hS_pos.le)
      _ = 1 := one_div_mul_cancel hS_pos.ne'
  -- Step 1: Indicator inequality `1_{∀ p ∈ P, t ∉ E p} ≤ (∑_{d ∈ 𝒟, P_d(t)} lam d)²`.
  let cond (d t : ℕ) : Prop := ∀ p ∈ d.primeFactors, (t : ZMod p) ∈ E p
  have hind : (((Finset.range N).filter (fun t : ℕ => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card : ℝ) ≤
      ∑ t ∈ Finset.range N, (∑ d ∈ 𝒟, if cond d t then lam d else 0) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : ∀ p ∈ P, (t : ZMod p) ∉ E p
    · rw [ite_eq_left ht, Nat.cast_one]
      have hsum_eq : ∑ d ∈ 𝒟, (if cond d t then lam d else 0) = 1 := by
        have honly1 : ∀ d ∈ 𝒟, (if cond d t then lam d else 0) = if d = 1 then lam 1 else 0 := by
          intro d hd
          by_cases hd1 : d = 1
          · subst hd1
            have hc1 : cond 1 t := by intro p hp; simp at hp
            rw [ite_eq_left hc1, ite_eq_left rfl]
          · have hnotc : ¬ cond d t := by
              intro hc
              have hd_sq_mem := (Finset.mem_filter.mp hd).1
              have hd0 := ((mem_squarefreeOn_pf hP).mp hd_sq_mem).1.ne_zero
              have hd_gt1 : 1 < d := by omega
              obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hd_gt1
              exact ht p (((mem_squarefreeOn_pf hP).mp hd_sq_mem).2 hp) (hc p hp)
            rw [ite_eq_right hnotc, ite_eq_right hd1]
        rw [Finset.sum_congr rfl honly1, Finset.sum_ite_eq' 𝒟 1, ite_eq_left h1_mem_D, hlam1]
      rw [hsum_eq, one_pow]
    · rw [ite_eq_right ht, Nat.cast_zero]
      exact sq_nonneg _
  -- Step 2: Expand the square and swap with `∑ t ∈ range N`.
  have hexpand :
      ∑ t ∈ Finset.range N, (∑ d ∈ 𝒟, if cond d t then lam d else 0) ^ 2 =
      ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ *
        (((Finset.range N).filter (fun t => cond (Nat.lcm d₁ d₂) t)).card : ℝ) := by
    have hsq_t : ∀ t ∈ Finset.range N,
        (∑ d ∈ 𝒟, if cond d t then lam d else 0) ^ 2 =
        ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * (if cond (Nat.lcm d₁ d₂) t then (1 : ℝ) else 0) := by
      intro t _
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd1_0 : d₁ ≠ 0 := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₁).1).1.ne_zero
      have hd2_0 : d₂ ≠ 0 := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₂).1).1.ne_zero
      have hlcm_pf : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_union, Nat.lcm_ne_zero hd1_0 hd2_0, ne_eq, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hp, hdvd⟩
          have hdvd_mul : p ∣ d₁ * d₂ := hdvd.trans (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
          rcases hp.dvd_mul.mp hdvd_mul with h1 | h2
          · exact Or.inl ⟨hp, h1, hd1_0⟩
          · exact Or.inr ⟨hp, h2, hd2_0⟩
        · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
          · exact ⟨hp, h1.trans (Nat.dvd_lcm_left d₁ d₂)⟩
          · exact ⟨hp, h2.trans (Nat.dvd_lcm_right d₁ d₂)⟩
      have hcond_iff : cond (Nat.lcm d₁ d₂) t ↔ cond d₁ t ∧ cond d₂ t := by
        dsimp only [cond]; rw [hlcm_pf]; simp [or_imp, forall_and]
      by_cases h1 : cond d₁ t <;> by_cases h2 : cond d₂ t
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hcond_iff.mpr ⟨h1, h2⟩), mul_one]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hcond_iff.mp h).2), mul_zero, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hcond_iff.mp h).1), zero_mul, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hcond_iff.mp h).1), zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hsq_t, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  -- Step 3: Apply CRT counting to each `lcm d₁ d₂`!
  have hlcm_mem : ∀ d₁ ∈ 𝒟, ∀ d₂ ∈ 𝒟, Nat.lcm d₁ d₂ ∈ squarefreeOn P := by
    intro d₁ hd₁ d₂ hd₂
    rcases (mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₁).1 with ⟨h1sq, h1pf⟩
    rcases (mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₂).1 with ⟨h2sq, h2pf⟩
    have hsq_lcm : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hsq_dvd
      have h1 : p ^ 2 ∣ Nat.lcm d₁ d₂ := by simpa [sq] using hsq_dvd
      -- For prime `p`, `p² ∣ lcm d₁ d₂` implies `p² ∣ d₁` or `p² ∣ d₂` via `factorization`!
      have hfac := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.lcm_ne_zero h1sq.ne_zero h2sq.ne_zero)).mp h1
      rw [Nat.factorization_lcm h1sq.ne_zero h2sq.ne_zero, Finsupp.sup_apply] at hfac
      rcases le_max_iff.mp hfac with h | h
      · exact hp.not_isUnit (h1sq p (by simpa [sq] using (Nat.Prime.pow_dvd_iff_le_factorization hp h1sq.ne_zero).mpr h))
      · exact hp.not_isUnit (h2sq p (by simpa [sq] using (Nat.Prime.pow_dvd_iff_le_factorization hp h2sq.ne_zero).mpr h))
    refine (mem_squarefreeOn_pf hP).mpr ⟨hsq_lcm, fun p hp => ?_⟩
    have hdvd_mul : p ∣ d₁ * d₂ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
    rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp hdvd_mul with h | h
    · exact h1pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, h1sq.ne_zero⟩)
    · exact h2pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, h2sq.ne_zero⟩)
  have hcrt_split :
      ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ *
        (((Finset.range N).filter (fun t => cond (Nat.lcm d₁ d₂) t)).card : ℝ) ≤
      (N : ℝ) * (∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))) +
      ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂) := by
    have h1 : ∀ d₁ ∈ 𝒟, ∀ d₂ ∈ 𝒟,
        lam d₁ * lam d₂ * (((Finset.range N).filter (fun t => cond (Nat.lcm d₁ d₂) t)).card : ℝ) ≤
        (N : ℝ) * (lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))) +
        |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂) := by
      intro d₁ hd₁ d₂ hd₂
      have hbound := card_filter_crt_sub_main_le N hP E (hlcm_mem d₁ hd₁ d₂ hd₂)
      set c_val := (((Finset.range N).filter (fun t => cond (Nat.lcm d₁ d₂) t)).card : ℝ)
      set m_val := (N : ℝ) * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))
      have hbound' : |c_val - m_val| ≤ ω (Nat.lcm d₁ d₂) := by
        convert hbound using 2
      have hdiff : |lam d₁ * lam d₂ * (c_val - m_val)| ≤ |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left hbound' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hle := (le_abs_self _).trans hdiff
      dsimp only [m_val] at hle
      linarith
    calc ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ *
            (((Finset.range N).filter (fun t => cond (Nat.lcm d₁ d₂) t)).card : ℝ)
        ≤ ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟,
            ((N : ℝ) * (lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))) +
             |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂)) :=
          Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => h1 d₁ hd₁ d₂ hd₂
      _ = (N : ℝ) * (∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))) +
          ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Step 4: Exact diagonalization of the main term to `1 / S`!
  have hmain_eq :
      ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) = 1 / S := by
    -- Identity: `ω(lcm d₁ d₂) / lcm d₁ d₂ = (ω d₁ / d₁) * (ω d₂ / d₂) * ∑_{a ∣ gcd d₁ d₂} (1 / g a)`.
    have hdiag_term : ∀ d₁ ∈ 𝒟, ∀ d₂ ∈ 𝒟,
        ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ) =
          (ω d₁ / (d₁ : ℝ)) * (ω d₂ / (d₂ : ℝ)) *
            ∑ a ∈ 𝒟, if a ∣ d₁ ∧ a ∣ d₂ then (1 / g a) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd1_sq_mem := (Finset.mem_filter.mp hd₁).1
      have hd2_sq_mem := (Finset.mem_filter.mp hd₂).1
      have hd1_sq := ((mem_squarefreeOn_pf hP).mp hd1_sq_mem).1
      have hd2_sq := ((mem_squarefreeOn_pf hP).mp hd2_sq_mem).1
      have hd1_pf := ((mem_squarefreeOn_pf hP).mp hd1_sq_mem).2
      have hd1_0 : d₁ ≠ 0 := hd1_sq.ne_zero
      have hd2_0 : d₂ ≠ 0 := hd2_sq.ne_zero
      set k := Nat.gcd d₁ d₂
      have hk_dvd1 : k ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
      have hk_dvd2 : k ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
      have hk_sq : Squarefree k := hd1_sq.squarefree_of_dvd hk_dvd1
      have hk0 : k ≠ 0 := hk_sq.ne_zero
      have hk_pf : k.primeFactors ⊆ P := fun p hp =>
        hd1_pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans hk_dvd1, hd1_0⟩)
      have hk_mem : k ∈ squarefreeOn P := (mem_squarefreeOn_pf hP).mpr ⟨hk_sq, hk_pf⟩
      -- `lcm d₁ d₂ * gcd d₁ d₂ = d₁ * d₂` and `ω(lcm d₁ d₂) * ω(gcd d₁ d₂) = ω d₁ * ω d₂`!
      have hω_lcm : ω (Nat.lcm d₁ d₂) * ω k = ω d₁ * ω d₂ := by
        obtain ⟨r₁, hr1⟩ := hk_dvd1
        obtain ⟨r₂, hr2⟩ := hk_dvd2
        have hcop_k1 : Nat.Coprime k r₁ := Nat.coprime_of_squarefree_mul (hr1 ▸ hd1_sq)
        have hcop_k2 : Nat.Coprime k r₂ := Nat.coprime_of_squarefree_mul (hr2 ▸ hd2_sq)
        have hr1_0 : r₁ ≠ 0 := right_ne_zero_of_mul (hr1 ▸ hd1_0)
        have hr2_0 : r₂ ≠ 0 := right_ne_zero_of_mul (hr2 ▸ hd2_0)
        have hcop_12 : Nat.Coprime r₁ r₂ := by
          have hg := Nat.gcd_mul_left k r₁ r₂
          rw [← hr1, ← hr2] at hg
          have : k = k * Nat.gcd r₁ r₂ := hg
          exact mul_left_cancel₀ hk0 (this.symm.trans (mul_one k).symm)
        have hlcm_eq : Nat.lcm d₁ d₂ = k * r₁ * r₂ := by
          have h1 := Nat.gcd_mul_lcm d₁ d₂
          have h2 : k * Nat.lcm d₁ d₂ = k * (k * r₁ * r₂) := by
            calc k * Nat.lcm d₁ d₂ = d₁ * d₂ := h1
              _ = (k * r₁) * (k * r₂) := by rw [hr1, hr2]
              _ = k * (k * r₁ * r₂) := by ring
          exact mul_left_cancel₀ hk0 h2
        rw [hlcm_eq, hr1, hr2]
        rw [hω_mul (k * r₁) r₂ (mul_ne_zero hk0 hr1_0) hr2_0 (hcop_k2.mul_left hcop_12),
            hω_mul k r₁ hk0 hr1_0 hcop_k1, hω_mul k r₂ hk0 hr2_0 hcop_k2]
        ring
      have hratio : ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ) =
          (ω d₁ / (d₁ : ℝ)) * (ω d₂ / (d₂ : ℝ)) * ((k : ℝ) / ω k) := by
        have hgl : (k : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
        have hlcm0 : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hd1_0 hd2_0
        have hd1R : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd1_0
        have hd2R : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd2_0
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        have hωk : ω k ≠ 0 := (hω_pos k hk_mem).ne'
        field_simp [hlcm0, hd1R, hd2R, hkR, hωk]
        calc ω (Nat.lcm d₁ d₂) * (d₁ : ℝ) * (d₂ : ℝ) * ω k
            = (ω (Nat.lcm d₁ d₂) * ω k) * ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
          _ = (ω d₁ * ω d₂) * ((k : ℝ) * (Nat.lcm d₁ d₂ : ℝ)) := by rw [hω_lcm, hgl]
          _ = (Nat.lcm d₁ d₂ : ℝ) * ω d₁ * ω d₂ * (k : ℝ) := by ring
      -- Expand `k / ω k = ∑_{a ∣ k} (1 / g a)`!
      have hk_exp : (k : ℝ) / ω k = ∑ a ∈ k.divisors, (1 / g a) := by
        have hk_prod : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk_sq]
        have hLHS : (k : ℝ) / ω k = ∏ p ∈ k.primeFactors, (1 + ((p : ℝ) - ((E p).card : ℝ)) / ((E p).card : ℝ)) := by
          rw [hk_prod]; dsimp only [ω]; rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hEp : ((E p).card : ℝ) ≠ 0 := by exact_mod_cast (by have := hE_pos p (hk_pf hp); omega : (E p).card ≠ 0)
          field_simp [hEp]; ring
        rw [hLHS, ← sum_divisors_prod_primeFactors hk_sq]
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only [g]
        rw [one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p _ => (inv_div _ _).symm
      -- Match `k.divisors` with `𝒟.filter (fun a => a ∣ d₁ ∧ a ∣ d₂)`!
      have hset_eq : 𝒟.filter (fun a => a ∣ d₁ ∧ a ∣ d₂) = k.divisors := by
        ext a
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨_, ha1, ha2⟩; exact ⟨Nat.dvd_gcd ha1 ha2, hk0⟩
        · rintro ⟨hak, _⟩
          have ha1 : a ∣ d₁ := hak.trans hk_dvd1
          have ha2 : a ∣ d₂ := hak.trans hk_dvd2
          refine ⟨Finset.mem_filter.mpr ⟨(mem_squarefreeOn_pf hP).mpr ⟨hk_sq.squarefree_of_dvd hak, fun p hp => ?_⟩,
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hd1_0) ha1).trans (Finset.mem_filter.mp hd₁).2⟩, ha1, ha2⟩
          exact hk_pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans hak, hk0⟩)
      rw [hratio, hk_exp, ← hset_eq, Finset.sum_filter]
    -- Now plug `hdiag_term` in and swap `∑ a ∈ 𝒟` to the outside!
    have hrew :
        ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) =
        ∑ a ∈ 𝒟, (1 / g a) * (∑ d ∈ 𝒟.filter (fun d => a ∣ d), lam d * (ω d / (d : ℝ))) ^ 2 := by
      have h1 : ∀ d₁ ∈ 𝒟, ∀ d₂ ∈ 𝒟,
          lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) =
          ∑ a ∈ 𝒟, (1 / g a) *
            ((if a ∣ d₁ then lam d₁ * (ω d₁ / (d₁ : ℝ)) else 0) *
             (if a ∣ d₂ then lam d₂ * (ω d₂ / (d₂ : ℝ)) else 0)) := by
        intro d₁ hd₁ d₂ hd₂
        rw [hdiag_term d₁ hd₁ d₂ hd₂, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha1 : a ∣ d₁ <;> by_cases ha2 : a ∣ d₂
        · rw [ite_eq_left ⟨ha1, ha2⟩, ite_eq_left ha1, ite_eq_left ha2]; ring
        · rw [ite_eq_right (fun h => ha2 h.2), ite_eq_left ha1, ite_eq_right ha2]; ring
        · rw [ite_eq_right (fun h => ha1 h.1), ite_eq_right ha1]; ring
        · rw [ite_eq_right (fun h => ha1 h.1), ite_eq_right ha1]; ring
      calc ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))
          = ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, ∑ a ∈ 𝒟, (1 / g a) *
              ((if a ∣ d₁ then lam d₁ * (ω d₁ / (d₁ : ℝ)) else 0) *
               (if a ∣ d₂ then lam d₂ * (ω d₂ / (d₂ : ℝ)) else 0)) :=
            Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => h1 d₁ hd₁ d₂ hd₂
        _ = ∑ a ∈ 𝒟, ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, (1 / g a) *
              ((if a ∣ d₁ then lam d₁ * (ω d₁ / (d₁ : ℝ)) else 0) *
               (if a ∣ d₂ then lam d₂ * (ω d₂ / (d₂ : ℝ)) else 0)) := by
            conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ a ∈ 𝒟, (1 / g a) * (∑ d ∈ 𝒟.filter (fun d => a ∣ d), lam d * (ω d / (d : ℝ))) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [sq, Finset.sum_filter (s := 𝒟), Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum]
    rw [hrew]
    have hterm_a : ∀ a ∈ 𝒟,
        (1 / g a) * (∑ d ∈ 𝒟.filter (fun d => a ∣ d), lam d * (ω d / (d : ℝ))) ^ 2 =
          g a / S ^ 2 := by
      intro a ha
      rw [hdiag_inner a ha]
      have ha_sq := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp ha).1).1
      have hμ2 : (ArithmeticFunction.moebius a : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree ha_sq]
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hga := (hg_pos a (Finset.mem_filter.mp ha).1).ne'
      field_simp [hga, hS_pos.ne']
      exact hμ2
    rw [Finset.sum_congr rfl hterm_a, ← Finset.sum_div]
    change S / S ^ 2 = 1 / S
    field_simp [hS_pos.ne']
  -- Step 5: Error term bound `≤ (∑ d ∈ 𝒟, ω d)²`!
  have herr_le : ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂) ≤
      (∑ d ∈ 𝒟, ω d) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
    have hω_lcm_le : ω (Nat.lcm d₁ d₂) ≤ ω d₁ * ω d₂ := by
      have h1 := hω_ge1 (Nat.gcd d₁ d₂) (by
        have hd1_sq_mem := (Finset.mem_filter.mp hd₁).1
        have hd1_sq := ((mem_squarefreeOn_pf hP).mp hd1_sq_mem).1
        have hd1_pf := ((mem_squarefreeOn_pf hP).mp hd1_sq_mem).2
        have hk_dvd1 := Nat.gcd_dvd_left d₁ d₂
        exact (mem_squarefreeOn_pf hP).mpr ⟨hd1_sq.squarefree_of_dvd hk_dvd1, fun p hp =>
          hd1_pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans hk_dvd1, hd1_sq.ne_zero⟩)⟩)
      -- Reuse `ω (lcm d₁ d₂) * ω (gcd d₁ d₂) = ω d₁ * ω d₂` via prime-factor subset!
      have hd1_0 : d₁ ≠ 0 := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₁).1).1.ne_zero
      have hd2_0 : d₂ ≠ 0 := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₂).1).1.ne_zero
      have hsub : (Nat.lcm d₁ d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
        intro p hp
        have hdvd_mul : p ∣ d₁ * d₂ := (Nat.dvd_of_mem_primeFactors hp).trans
          (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
        rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp hdvd_mul with h | h
        · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hd1_0⟩)
        · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hd2_0⟩)
      have h1prod : ω (Nat.lcm d₁ d₂) ≤ ∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, ((E p).card : ℝ) := by
        dsimp only [ω]
        refine prod_le_prod_of_subset_of_one_le_real hsub _ (fun _ _ => Nat.cast_nonneg _) fun p hp _ => ?_
        have hpP : p ∈ P := by
          rcases Finset.mem_union.mp hp with h | h
          · exact ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₁).1).2 h
          · exact ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₂).1).2 h
        exact_mod_cast hE_pos p hpP
      have h2prod : (∏ p ∈ d₁.primeFactors ∪ d₂.primeFactors, ((E p).card : ℝ)) *
          (∏ p ∈ d₁.primeFactors ∩ d₂.primeFactors, ((E p).card : ℝ)) = ω d₁ * ω d₂ :=
        Finset.prod_union_inter
      have hinter_ge1 : 1 ≤ ∏ p ∈ d₁.primeFactors ∩ d₂.primeFactors, ((E p).card : ℝ) :=
        one_le_prod_real _ _ fun p hp => by
          have hpP := ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd₁).1).2 (Finset.mem_inter.mp hp).1
          exact_mod_cast hE_pos p hpP
      nlinarith [hω_pos (Nat.lcm d₁ d₂) (hlcm_mem d₁ hd₁ d₂ hd₂)]
    have h1 := hlam_le1 d₁ hd₁
    have h2 := hlam_le1 d₂ hd₂
    have hprod1 : |lam d₁| * |lam d₂| ≤ 1 := by
      calc |lam d₁| * |lam d₂| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂)
        ≤ 1 * (ω d₁ * ω d₂) := mul_le_mul hprod1 hω_lcm_le (hω_pos _ (hlcm_mem d₁ hd₁ d₂ hd₂)).le zero_le_one
      _ = ω d₁ * ω d₂ := one_mul _
  -- Combine all steps!
  calc (((Finset.range N).filter (fun t : ℕ => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card : ℝ)
      ≤ ∑ t ∈ Finset.range N, (∑ d ∈ 𝒟, if cond d t then lam d else 0) ^ 2 := hind
    _ = ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ *
          (((Finset.range N).filter (fun t => cond (Nat.lcm d₁ d₂) t)).card : ℝ) := hexpand
    _ ≤ (N : ℝ) * (∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * (ω (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))) +
        ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, |lam d₁| * |lam d₂| * ω (Nat.lcm d₁ d₂) := hcrt_split
    _ ≤ (N : ℝ) * (1 / S) + (∑ d ∈ 𝒟, ω d) ^ 2 := by rw [hmain_eq]; linarith
    _ = (N : ℝ) / S + (∑ d ∈ 𝒟, ω d) ^ 2 := by ring

/-! ### Section 3: Lower bound on the Selberg denominator `S` & error bound -/

/-- For `D ≥ 1`, `∑_{d ∈ Icc 1 D} τ(d) ≤ D * (1 + log D)`. -/
lemma sum_divisors_card_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
  have hswap : ∑ d ∈ Finset.Icc 1 D, d.divisors.card = ∑ a ∈ Finset.Icc 1 D, D / a := by
    have h1 : ∀ d ∈ Finset.Icc 1 D, d.divisors.card = ∑ a ∈ Finset.Icc 1 D, if a ∣ d then 1 else 0 := by
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hdD := (Finset.mem_Icc.mp hd).2
      rw [← Finset.card_filter]
      congr 1; ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨had, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos had (by omega), (Nat.le_of_dvd (by omega) had).trans hdD⟩, had⟩,
        fun ⟨_, had⟩ => ⟨had, by omega⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 := (Finset.mem_Icc.mp ha).1
    rw [← Finset.card_filter]
    have hbij : ((Finset.Icc 1 D).filter (fun d => a ∣ d)) = (Finset.Icc 1 (D / a)).image (fun q => a * q) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd1, hdD⟩, ⟨q, rfl⟩⟩
        refine ⟨q, ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hdD)⟩, rfl⟩
        by_contra hq0; push Not at hq0; have hq' : q = 0 := by omega
        subst hq'; simp at hd1
      · rintro ⟨q, ⟨hq1, hqD⟩, rfl⟩
        have hmul : a * q ≤ D := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hqD
        exact ⟨⟨by nlinarith, hmul⟩, dvd_mul_right a q⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (by omega) h), Nat.card_Icc]
    simp
  have hcast : (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ)) = ∑ a ∈ Finset.Icc 1 D, ((D / a : ℕ) : ℝ) := by
    exact_mod_cast hswap
  rw [hcast]
  calc ∑ a ∈ Finset.Icc 1 D, ((D / a : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 D, (D : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum fun a ha => Nat.cast_div_le
    _ = (D : ℝ) * ∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log D hD) (Nat.cast_nonneg D)

/-- Quantitative Selberg upper-bound sieve when `|E p| ≤ 2` for all `p ∈ P` and all `p ∈ P` satisfy
`3 ≤ p ≤ z` (or `|E p| = 1` for `p = 2`):
There exists an absolute constant `C_sieve ≥ 2` such that whenever `N ≥ C_sieve * (max z 2)^100`,
`#{t ∈ range N : ∀ p ∈ P, t ∉ E p} ≤ 4 * N / G` where `G = ∏_{p ∈ P} (1 - |E p| / p)⁻¹`. -/
lemma selberg_quantitative_bound :
    ∃ C_sieve : ℝ, 2 ≤ C_sieve ∧
      ∀ (N : ℕ) (z : ℝ) (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
        (E : (p : ℕ) → Finset (ZMod p)),
        (∀ p ∈ P, 1 ≤ (E p).card) →
        (∀ p ∈ P, (E p).card < p) →
        (∀ p ∈ P, (E p).card ≤ 2) →
        (∀ p ∈ P, (p : ℝ) ≤ z) →
        C_sieve * (max z 2) ^ 100 ≤ (N : ℝ) →
        (((Finset.range N).filter (fun t : ℕ => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card : ℝ) ≤
          4 * (N : ℝ) / (∏ p ∈ P, (1 - ((E p).card : ℝ) / (p : ℝ))⁻¹) := by
  obtain ⟨C₁, hC₁, hM1⟩ := mertens_first_upper
  -- Pick `C_sieve` large enough so that `D = ⌊N^(1/5)⌋₊` satisfies:
  -- (i) `log D ≥ 12 * (log (max z 2) + C₁)`,
  -- (ii) `D² (1 + log D)² ≤ N / G`, where `G ≤ ∏_{p ≤ max z 2} (1 - 2/p)⁻¹ ≤ (max z 2)^4`!
  -- Actually `G = ∏_{p ∈ P} (1 - |E p|/p)⁻¹ ≤ ∏_{p ∈ P} p ≤ (max z 2) ^ |P|`? Wait:
  -- EVEN BETTER: `G = ∏_{p ∈ P} (1 + |E p| / (p - |E p|)) ≤ exp(∑_{p ∈ P} 6 / p) ≤ exp(6 * (log(log z) + C₂)) ≤ C' * (log z)^6`!
  -- Using `mertens_second_interval` (or elementary `∏_{p ≤ z} (1 + 6/p) ≤ exp(6 * (1 + log z)) = e^6 * z^6`!):
  -- Elementary bound: `∑_{p ≤ z} 6 / p ≤ 6 * ∑_{n ≤ z} 1 / n ≤ 6 * (1 + log z)`, so `G ≤ exp(6) * z^6`!!
  -- Then `D² (1 + log D)² * G ≤ N^(2/5) * (1 + log N)² * e^6 * z^6 ≤ N^(2/5 + 1/10 + 6/100) = N^(0.56) ≤ N`!!
  -- That uses ZERO Mertens-2, just `sum_inv_Icc_le_one_add_log`!
  let C_sieve : ℝ := Real.exp (200 * (C₁ + 10))
  have hCs_ge : 2 ≤ C_sieve := by
    have h1 := Real.add_one_le_exp (200 * (C₁ + 10))
    dsimp only [C_sieve]; linarith
  refine ⟨C_sieve, hCs_ge, fun N z P hP E hE_pos hE_lt hE_le2 hPz hN_ge => ?_⟩
  set Z := max z 2
  have hZ2 : 2 ≤ Z := le_max_right z 2
  have hZpos : 0 < Z := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogZ_ge : Real.log 2 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ2
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  let D : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 5)⌋₊
  have hN15_ge : Real.exp (40 * (C₁ + 10)) * Z ^ 20 ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_ge (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [Real.mul_rpow (Real.exp_pos _).le (pow_nonneg hZpos.le 100)] at h1
    have h2 : C_sieve ^ ((1 : ℝ) / 5) = Real.exp (40 * (C₁ + 10)) := by
      dsimp only [C_sieve]; rw [← Real.exp_mul]; congr 1; ring
    have h3 : (Z ^ 100) ^ ((1 : ℝ) / 5) = Z ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]; norm_num
    rwa [h2, h3] at h1
  have hD_ge2 : 2 ≤ D := by
    have h4 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : (1 : ℝ) ≤ Real.exp (40 * (C₁ + 10)) := Real.one_le_exp (by linarith)
      have h2 : (2 : ℝ) ≤ Z ^ 20 := by
        have : (2 : ℝ) ≤ Z := hZ2
        calc (2 : ℝ) ≤ Z := this
          _ = Z ^ 1 := (pow_one Z).symm
          _ ≤ Z ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    exact Nat.le_floor h4
  have hD_ge1 : 1 ≤ D := by omega
  have hD_R_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (D : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 5))
    have hD2R : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge2
    linarith
  have hD_R_le : (D : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hlogD_ge : 12 * (Real.log Z + C₁) ≤ Real.log (D : ℝ) := by
    have h1 : Real.exp (20 * (C₁ + 1)) * Z ^ 20 ≤ (D : ℝ) := by
      have hexp_half : Real.exp (20 * (C₁ + 1)) ≤ (1 / 2 : ℝ) * Real.exp (40 * (C₁ + 10)) := by
        have h2le : (2 : ℝ) ≤ Real.exp (20 * C₁ + 380) := by
          have := Real.add_one_le_exp (20 * C₁ + 380); linarith
        have hprod : Real.exp (20 * (C₁ + 1)) * Real.exp (20 * C₁ + 380) = Real.exp (40 * (C₁ + 10)) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (20 * (C₁ + 1))]
      calc Real.exp (20 * (C₁ + 1)) * Z ^ 20
          ≤ ((1 / 2 : ℝ) * Real.exp (40 * (C₁ + 10))) * Z ^ 20 := by gcongr
        _ = (1 / 2 : ℝ) * (Real.exp (40 * (C₁ + 10)) * Z ^ 20) := by ring
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5) := by gcongr
        _ ≤ (D : ℝ) := hD_R_ge
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hZpos 20).ne', Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  -- Apply `selberg_upper_bound` at level `D`!
  have hselb := selberg_upper_bound N D hD_ge1 hP E hE_pos hE_lt
  set 𝒟 : Finset ℕ := (squarefreeOn P).filter (fun d => d ≤ D)
  set ω : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, ((E p).card : ℝ)
  set g : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (((E p).card : ℝ) / ((p : ℝ) - ((E p).card : ℝ)))
  set S : ℝ := ∑ d ∈ 𝒟, g d
  set G : ℝ := ∏ p ∈ P, (1 - ((E p).card : ℝ) / (p : ℝ))⁻¹
  have hG_eq_prod : G = ∏ p ∈ P, (1 + g p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpP := hP p hp
    dsimp only [g]
    rw [hpP.primeFactors, Finset.prod_singleton]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
    have hsub : (p : ℝ) - ((E p).card : ℝ) ≠ 0 := by
      have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p hp
      linarith
    field_simp [hpR, hsub]; ring
  have hG_pos : 0 < G := by
    rw [hG_eq_prod]
    refine Finset.prod_pos fun p hp => ?_
    have hsub : 0 < (p : ℝ) - ((E p).card : ℝ) := by
      have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p hp
      linarith
    dsimp only [g]; rw [(hP p hp).primeFactors, Finset.prod_singleton]
    have : 0 ≤ ((E p).card : ℝ) / ((p : ℝ) - ((E p).card : ℝ)) := by positivity
    linarith
  -- Step A: `S ≥ G / 2` by Markov on `log d` + `sum_squarefreeOn_mul_log_eq`!
  have hS_ge : G / 2 ≤ S := by
    have hg1 : g 1 = 1 := by simp [g]
    have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
      intro a b hcop
      by_cases ha : a = 0
      · subst ha; have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
        subst hb1; simp [g]
      · by_cases hb : b = 0
        · subst hb; have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
          subst ha1; simp [g]
        · have hdisj : Disjoint a.primeFactors b.primeFactors := by
            rw [Finset.disjoint_left]; intro p hpa hpb
            have hp := Nat.prime_of_mem_primeFactors hpa
            have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
            rw [hcop.gcd_eq_one] at hdvd; exact hp.not_dvd_one hdvd
          dsimp only [g]; rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
    have hgnn_P : ∀ p ∈ P, 0 ≤ g p := fun p hp => by
      have hsub : 0 < (p : ℝ) - ((E p).card : ℝ) := by
        have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p hp
        linarith
      dsimp only [g]; rw [(hP p hp).primeFactors, Finset.prod_singleton]; positivity
    have hG_sum : ∑ d ∈ squarefreeOn P, g d = G := by
      rw [hG_eq_prod]; exact sum_squarefreeOn_eq_prod hP hg1 hgmul
    have hsplit : ∑ d ∈ squarefreeOn P, g d = S + ∑ d ∈ (squarefreeOn P).filter (fun d => ¬ d ≤ D), g d :=
      (Finset.sum_filter_add_sum_filter_not (squarefreeOn P) (fun d => d ≤ D) g).symm
    have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
    have htail : ∑ d ∈ (squarefreeOn P).filter (fun d => ¬ d ≤ D), g d ≤
        (1 / Real.log (D : ℝ)) * ∑ d ∈ squarefreeOn P, g d * Real.log (d : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ d ∈ (squarefreeOn P).filter (fun d => ¬ d ≤ D), g d
          ≤ ∑ d ∈ (squarefreeOn P).filter (fun d => ¬ d ≤ D), (1 / Real.log (D : ℝ)) * (g d * Real.log (d : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_sq_mem := (Finset.mem_filter.mp hd).1
            have hd_gt : D < d := by have := (Finset.mem_filter.mp hd).2; omega
            have hgd_nn : 0 ≤ g d := by
              have hpf := ((mem_squarefreeOn_pf hP).mp hd_sq_mem).2
              refine Finset.prod_nonneg fun p hp => ?_
              have hsub : 0 < (p : ℝ) - ((E p).card : ℝ) := by
                have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p (hpf hp)
                linarith
              positivity
            have hlog_ge : 1 ≤ Real.log (d : ℝ) / Real.log (D : ℝ) :=
              (one_le_div hlogD_pos).mpr (Real.log_le_log (by exact_mod_cast hD_ge1) (by exact_mod_cast hd_gt.le))
            calc g d ≤ g d * (Real.log (d : ℝ) / Real.log (D : ℝ)) := le_mul_of_one_le_right hgd_nn hlog_ge
              _ = (1 / Real.log (D : ℝ)) * (g d * Real.log (d : ℝ)) := by ring
        _ ≤ ∑ d ∈ squarefreeOn P, (1 / Real.log (D : ℝ)) * (g d * Real.log (d : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ => ?_
            have hd1 : 1 ≤ d := Nat.pos_of_ne_zero ((mem_squarefreeOn_pf hP).mp hd).1.ne_zero
            have hgd_nn : 0 ≤ g d := by
              have hpf := ((mem_squarefreeOn_pf hP).mp hd).2
              refine Finset.prod_nonneg fun p hp => ?_
              have hsub : 0 < (p : ℝ) - ((E p).card : ℝ) := by
                have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p (hpf hp)
                linarith
              positivity
            exact mul_nonneg (by positivity) (mul_nonneg hgd_nn (Real.log_nonneg (by exact_mod_cast hd1)))
    -- Bound `∑_{p ∈ P} g p * log p ≤ 6 * (log Z + C₁)`.
    have hgp_le : ∀ p ∈ P, g p ≤ 6 / (p : ℝ) := by
      intro p hp
      have hpP := hP p hp
      dsimp only [g]; rw [hpP.primeFactors, Finset.prod_singleton]
      have hEp_le2 := hE_le2 p hp
      have hEp_lt := hE_lt p hp
      by_cases hp2 : p = 2
      · subst hp2
        have hE1 : (E 2).card = 1 := by have := hE_pos 2 hp; omega
        rw [hE1]; norm_num
      · have hp3 : 3 ≤ p := by have := hpP.two_le; omega
        have hp_sub : (p : ℝ) / 3 ≤ (p : ℝ) - ((E p).card : ℝ) := by
          have h1 : ((E p).card : ℝ) ≤ 2 := by exact_mod_cast hEp_le2
          have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          linarith
        have hsub_pos : 0 < (p : ℝ) - ((E p).card : ℝ) := by
          have : (0 : ℝ) < (p : ℝ) / 3 := by positivity
          linarith
        calc ((E p).card : ℝ) / ((p : ℝ) - ((E p).card : ℝ))
            ≤ 2 / ((p : ℝ) / 3) := div_le_div₀ (by norm_num) (by exact_mod_cast hEp_le2) (by positivity) hp_sub
          _ = 6 / (p : ℝ) := by ring
    have hsum_log : ∑ p ∈ P, g p * Real.log (p : ℝ) ≤ 6 * (Real.log Z + C₁) := by
      have hsub : P ⊆ (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hP p hp).one_le, Nat.le_floor ((hPz p hp).trans (le_max_left z 2))⟩, hP p hp⟩
      calc ∑ p ∈ P, g p * Real.log (p : ℝ)
          ≤ ∑ p ∈ P, 6 * (Real.log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlognn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)
            calc g p * Real.log (p : ℝ) ≤ (6 / (p : ℝ)) * Real.log (p : ℝ) :=
                  mul_le_mul_of_nonneg_right (hgp_le p hp) hlognn
              _ = 6 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        _ = 6 * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 6 * ∑ p ∈ (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p))
              (by norm_num)
        _ ≤ 6 * (Real.log Z + C₁) := mul_le_mul_of_nonneg_left (hM1 Z hZ2) (by norm_num)
    have hdiff_bound := sum_squarefreeOn_mul_log_eq hP hg1 hgnn_P hgmul
    rw [← hG_eq_prod] at hdiff_bound
    have htail2 : ∑ d ∈ (squarefreeOn P).filter (fun d => ¬ d ≤ D), g d ≤ G / 2 := by
      calc ∑ d ∈ (squarefreeOn P).filter (fun d => ¬ d ≤ D), g d
          ≤ (1 / Real.log (D : ℝ)) * (G * ∑ p ∈ P, g p * Real.log (p : ℝ)) :=
            htail.trans (mul_le_mul_of_nonneg_left hdiff_bound (by positivity))
        _ ≤ (1 / Real.log (D : ℝ)) * (G * (6 * (Real.log Z + C₁))) := by gcongr
        _ = G * (6 * (Real.log Z + C₁) / Real.log (D : ℝ)) := by ring
        _ ≤ G * (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hG_pos.le
            rw [div_le_iff₀ hlogD_pos]
            linarith
        _ = G / 2 := by ring
    linarith [hG_sum, hsplit, htail2]
  -- Step B: Bound `G ≤ Real.exp 6 * Z ^ 6` and `(∑ d ∈ 𝒟, ω d)² ≤ 2 * N / G`!
  have hG_upper : G ≤ Real.exp 6 * Z ^ 6 := by
    rw [hG_eq_prod]
    have hgp_le : ∀ p ∈ P, g p ≤ 6 / (p : ℝ) := by
      intro p hp
      have hpP := hP p hp
      dsimp only [g]; rw [hpP.primeFactors, Finset.prod_singleton]
      by_cases hp2 : p = 2
      · subst hp2
        have hE1 : (E 2).card = 1 := by have := hE_pos 2 hp; have := hE_lt 2 hp; omega
        rw [hE1]; norm_num
      · have hp3 : 3 ≤ p := by have := hpP.two_le; omega
        have hp_sub : (p : ℝ) / 3 ≤ (p : ℝ) - ((E p).card : ℝ) := by
          have h1 : ((E p).card : ℝ) ≤ 2 := by exact_mod_cast hE_le2 p hp
          have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          linarith
        calc ((E p).card : ℝ) / ((p : ℝ) - ((E p).card : ℝ))
            ≤ 2 / ((p : ℝ) / 3) := div_le_div₀ (by norm_num) (by exact_mod_cast hE_le2 p hp) (by positivity) hp_sub
          _ = 6 / (p : ℝ) := by ring
    have hsub : P ⊆ Finset.Icc 1 ⌊Z⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hP p hp).one_le, Nat.le_floor ((hPz p hp).trans (le_max_left z 2))⟩
    have hsum6 : ∑ p ∈ P, g p ≤ 6 * (1 + Real.log Z) := by
      calc ∑ p ∈ P, g p
          ≤ ∑ p ∈ P, 6 * (1 / (p : ℝ)) := Finset.sum_le_sum fun p hp => by rw [mul_one_div]; exact hgp_le p hp
        _ = 6 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 6 * ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (n : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by norm_num)
        _ ≤ 6 * (1 + Real.log (⌊Z⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log ⌊Z⌋₊ (Nat.le_floor (by norm_num; linarith))) (by norm_num)
        _ ≤ 6 * (1 + Real.log Z) := by
            have hfl1 : (1 : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ Z)
            have hlog_le : Real.log (⌊Z⌋₊ : ℝ) ≤ Real.log Z := Real.log_le_log (by linarith) (Nat.floor_le hZpos.le)
            linarith
    calc ∏ p ∈ P, (1 + g p)
        ≤ Real.exp (∑ p ∈ P, g p) := prod_one_add_le_exp_sum P fun p hp => by
          have hsub : 0 < (p : ℝ) - ((E p).card : ℝ) := by
            have : ((E p).card : ℝ) < (p : ℝ) := by exact_mod_cast hE_lt p hp
            linarith
          dsimp only [g]; rw [(hP p hp).primeFactors, Finset.prod_singleton]; positivity
      _ ≤ Real.exp (6 * (1 + Real.log Z)) := Real.exp_le_exp.mpr hsum6
      _ = Real.exp 6 * Real.exp (((6 : ℕ) : ℝ) * Real.log Z) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      _ = Real.exp 6 * Z ^ 6 := by rw [Real.exp_nat_mul, Real.exp_log hZpos]
  have herr_le : (∑ d ∈ 𝒟, ω d) ^ 2 ≤ 2 * (N : ℝ) / G := by
    have hω_le_tau : ∀ d ∈ 𝒟, ω d ≤ (d.divisors.card : ℝ) := by
      intro d hd
      have hd_sq_mem := (Finset.mem_filter.mp hd).1
      have hd_sq := ((mem_squarefreeOn_pf hP).mp hd_sq_mem).1
      have hd_pf := ((mem_squarefreeOn_pf hP).mp hd_sq_mem).2
      have htau : d.divisors.card = ∏ p ∈ d.primeFactors, 2 := by
        rw [Nat.card_divisors hd_sq.ne_zero]
        refine Finset.prod_congr rfl fun p hp => ?_
        have h1 : d.factorization p = 1 := by
          have hge : 1 ≤ d.factorization p := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hd_sq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
          have hle : d.factorization p ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ d.factorization p := by omega
            have hdvd2 : p ^ 2 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors hp) hd_sq.ne_zero).mpr h2
            exact (Nat.prime_of_mem_primeFactors hp).not_isUnit (hd_sq p (by simpa [sq] using hdvd2))
          omega
        omega
      rw [htau, Nat.cast_prod]
      dsimp only [ω]
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
      exact_mod_cast hE_le2 p (hd_pf hp)
    have hD_sub : 𝒟 ⊆ Finset.Icc 1 D := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((mem_squarefreeOn_pf hP).mp (Finset.mem_filter.mp hd).1).1.ne_zero,
        (Finset.mem_filter.mp hd).2⟩
    have hsum_ω : ∑ d ∈ 𝒟, ω d ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
      calc ∑ d ∈ 𝒟, ω d
          ≤ ∑ d ∈ 𝒟, (d.divisors.card : ℝ) := Finset.sum_le_sum hω_le_tau
        _ ≤ ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hD_sub (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := sum_divisors_card_le D hD_ge1
    -- `1 + log D ≤ 10 * D^(1/4)` (since `log D = 4 log(D^(1/4)) ≤ 4 D^(1/4)` and `1 ≤ D^(1/4)`).
    have hlogD_rpow : 1 + Real.log (D : ℝ) ≤ 5 * (D : ℝ) ^ ((1 : ℝ) / 4) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
      have h1 : Real.log ((D : ℝ) ^ ((1 : ℝ) / 4)) ≤ (D : ℝ) ^ ((1 : ℝ) / 4) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hD_pos _)).trans (by linarith)
      rw [Real.log_rpow hD_pos] at h1
      have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by exact_mod_cast hD_ge1) (by norm_num)
      linarith
    have hsq_le : (∑ d ∈ 𝒟, ω d) ^ 2 ≤ 25 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsum_nn : 0 ≤ ∑ d ∈ 𝒟, ω d := Finset.sum_nonneg fun d hd => by
        refine Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
      have h1 : ∑ d ∈ 𝒟, ω d ≤ 5 * (D : ℝ) ^ ((5 : ℝ) / 4) := by
        calc ∑ d ∈ 𝒟, ω d ≤ (D : ℝ) * (5 * (D : ℝ) ^ ((1 : ℝ) / 4)) :=
              hsum_ω.trans (mul_le_mul_of_nonneg_left hlogD_rpow hD_pos.le)
          _ = 5 * ((D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 4)) := by rw [Real.rpow_one]; ring
          _ = 5 * (D : ℝ) ^ ((5 : ℝ) / 4) := by rw [← Real.rpow_add hD_pos]; norm_num
      have h2 : (D : ℝ) ^ ((5 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        calc (D : ℝ) ^ ((5 : ℝ) / 4)
            ≤ ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ ((5 : ℝ) / 4) := Real.rpow_le_rpow hD_pos.le hD_R_le (by norm_num)
          _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul hN_pos_R.le]; norm_num
      calc (∑ d ∈ 𝒟, ω d) ^ 2
          ≤ (5 * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ hsum_nn (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) 2
        _ = 25 * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
        _ = 25 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos_R.le]; norm_num
    -- Now `25 * N^(1/2) * G ≤ 2 * N` because `N^(1/2) ≥ C_sieve^(1/2) * Z^50 ≥ 25 * e^6 * Z^6`!
    rw [le_div_iff₀ hG_pos]
    have hN12 : 25 * Real.exp 6 * Z ^ 6 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hN_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (Real.exp_pos _).le (pow_nonneg hZpos.le 100)] at h1
      have h2 : C_sieve ^ ((1 : ℝ) / 2) = Real.exp (100 * (C₁ + 10)) := by
        dsimp only [C_sieve]; rw [← Real.exp_mul]; congr 1; ring
      have h3 : (Z ^ 100) ^ ((1 : ℝ) / 2) = Z ^ 50 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]; norm_num
      rw [h2, h3] at h1
      have hexp : 25 * Real.exp 6 ≤ Real.exp (100 * (C₁ + 10)) := by
        have h25 : (25 : ℝ) ≤ Real.exp (100 * C₁ + 994) := by
          have := Real.add_one_le_exp (100 * C₁ + 994); linarith
        calc 25 * Real.exp 6 ≤ Real.exp (100 * C₁ + 994) * Real.exp 6 := by gcongr
          _ = Real.exp (100 * (C₁ + 10)) := by rw [← Real.exp_add]; congr 1; ring
      have hZpow : Z ^ 6 ≤ Z ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact (mul_le_mul hexp hZpow (pow_nonneg hZpos.le 6) (Real.exp_pos _).le).trans h1
    have hN_split : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos_R]; norm_num
    calc (∑ d ∈ 𝒟, ω d) ^ 2 * G
        ≤ (25 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (Real.exp 6 * Z ^ 6) :=
          mul_le_mul hsq_le hG_upper hG_pos.le (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) * (25 * Real.exp 6 * Z ^ 6) := by ring
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
      _ = (N : ℝ) := hN_split
      _ ≤ 2 * (N : ℝ) := by linarith
  -- Combine `N / S ≤ 2 * N / G` and `err ≤ 2 * N / G`!
  have hmain_le : (N : ℝ) / S ≤ 2 * (N : ℝ) / G := by
    calc (N : ℝ) / S ≤ (N : ℝ) / (G / 2) := div_le_div_of_nonneg_left hN_pos_R.le (by linarith) hS_ge
      _ = 2 * (N : ℝ) / G := by ring
  calc (((Finset.range N).filter (fun t : ℕ => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card : ℝ)
      ≤ (N : ℝ) / S + (∑ d ∈ 𝒟, ω d) ^ 2 := hselb
    _ ≤ 2 * (N : ℝ) / G + 2 * (N : ℝ) / G := add_le_add hmain_le herr_le
    _ = 4 * (N : ℝ) / G := by ring

/-! ### Section 4: One-form and two-form rough count bounds -/

/-- **One-Form Rough Count Bound:**
There exist absolute constants `C_sieve ≥ 2` and `C_one > 0` such that for any integers `A ≤ B`,
any roughness threshold `u ≥ 1`, if `C_sieve * (max u 2)^100 ≤ (B - A + 1 : ℝ)`, then
`#{m ∈ Icc A B : IsRough u m} ≤ C_one * (B - A + 1) / log(2 u)`. -/
theorem one_form_rough_count_bound :
    ∃ C_sieve : ℝ, 2 ≤ C_sieve ∧ ∃ C_one : ℝ, 0 < C_one ∧
      ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → A ≤ B →
        C_sieve * (max u 2) ^ 100 ≤ ((B - A + 1 : ℕ) : ℝ) →
        (((Finset.Icc A B).filter (fun m => IsRough u m)).card : ℝ) ≤
          C_one * ((B - A + 1 : ℕ) : ℝ) / Real.log (2 * u) := by
  obtain ⟨C_sieve, hCs, hSelb⟩ := selberg_quantitative_bound
  refine ⟨C_sieve, hCs, 16, by norm_num, fun A B u hu hAB hlen => ?_⟩
  set N := B - A + 1
  set P := (Finset.Icc 2 ⌊u⌋₊).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  -- For `t ∈ range N`, `m = A + t` avoids `p ∣ (A + t) ↔ (t : ZMod p) = -(A : ZMod p)`.
  let E : (p : ℕ) → Finset (ZMod p) := fun p => {-(A : ZMod p)}
  have hE_card : ∀ p, (E p).card = 1 := fun p => Finset.card_singleton _
  -- Reindex `Icc A B` to `range N` via `m = A + t`.
  have hcard_le :
      ((Finset.Icc A B).filter (fun m => IsRough u m)).card ≤
      ((Finset.range N).filter (fun t => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card := by
    refine Finset.card_le_card_of_injOn (fun m => m - A) ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmR⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hAm, hmB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [N]; omega), ?_⟩
      intro p hp hmem
      have hpP := hP p hp
      have hp_le : (p : ℝ) ≤ u :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊u⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      rw [Finset.mem_singleton] at hmem
      have hzero : ((m : ℕ) : ZMod p) = 0 := by
        have hm_eq : m = A + (m - A) := by omega
        conv_lhs => rw [hm_eq, Nat.cast_add, hmem]
        ring
      have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hzero
      exact not_lt.mpr hp_le (hmR p hpP hdvd)
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
      dsimp only at heq; omega
  have hselb_app := hSelb N u P hP E
    (fun p _ => by rw [hE_card])
    (fun p hp => by rw [hE_card]; exact (hP p hp).one_lt)
    (fun p _ => by rw [hE_card]; norm_num)
    (fun p hp => (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊u⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith)))
    hlen
  -- Lower bound `∏ p ∈ P, (1 - 1 / p)⁻¹ ≥ (1/4) * log(2 u)` by `log_two_mul_le_four_prod_inv_one_sub_prime`!
  have hP_eq : P = (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime := by
    ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h2, hu'⟩, hp⟩ => ⟨⟨by omega, hu'⟩, hp⟩, fun ⟨⟨_, hu'⟩, hp⟩ => ⟨⟨hp.two_le, hu'⟩, hp⟩⟩
  have hG_ge : Real.log (2 * u) / 4 ≤ ∏ p ∈ P, (1 - ((E p).card : ℝ) / (p : ℝ))⁻¹ := by
    have h1 := log_two_mul_le_four_prod_inv_one_sub_prime u hu
    rw [← hP_eq] at h1
    have hrew : ∏ p ∈ P, (1 - ((E p).card : ℝ) / (p : ℝ))⁻¹ = ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ :=
      Finset.prod_congr rfl fun p _ => by rw [hE_card, Nat.cast_one, one_div]
    rw [hrew]; linarith
  have hlog_pos : 0 < Real.log (2 * u) := Real.log_pos (by linarith)
  calc (((Finset.Icc A B).filter (fun m => IsRough u m)).card : ℝ)
      ≤ (((Finset.range N).filter (fun t => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ 4 * (N : ℝ) / (∏ p ∈ P, (1 - ((E p).card : ℝ) / (p : ℝ))⁻¹) := hselb_app
    _ ≤ 4 * (N : ℝ) / (Real.log (2 * u) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hG_ge
    _ = 16 * (N : ℝ) / Real.log (2 * u) := by ring

/-- **One-Form Weighted Rough Bin Sum:**
There exist absolute constants `C_bin_thr ≥ 2` and `C_bin > 0` such that for any `u ≥ 1` and
`A ≥ C_bin_thr * (max u 2)^200` and `A ≤ B ≤ 4 A` (`A, B : ℕ`),
`∑_{m ∈ Icc A B, IsRough u m} s(m) / m ≤ C_bin / log(2 u)`. -/
theorem one_form_rough_s_sum_bin :
    ∃ C_bin_thr : ℝ, 2 ≤ C_bin_thr ∧ ∃ C_bin : ℝ, 0 < C_bin ∧
      ∀ (A B : ℕ) (u : ℝ), 1 ≤ u → 1 ≤ A → A ≤ B → B ≤ 4 * A →
        C_bin_thr * (max u 2) ^ 200 ≤ (A : ℝ) →
        ∑ m ∈ (Finset.Icc A B).filter (fun m => IsRough u m), sWeight m / (m : ℝ) ≤
          C_bin / Real.log (2 * u) := by
  obtain ⟨C_sieve, hCs, C_one, hC_one, hOne⟩ := one_form_rough_count_bound
  obtain ⟨Cc, hCc, hCsum⟩ := sum_cWeight_div_rpow_le
  let C_bin_thr : ℝ := max (C_sieve ^ 2) 16
  let C_bin : ℝ := (4 * C_one + 5) * Cc
  refine ⟨C_bin_thr, by dsimp only [C_bin_thr]; norm_num, C_bin, by dsimp only [C_bin]; positivity,
    fun A B u hu hA1 hAB hB4 hA_ge => ?_⟩
  set S := (Finset.Icc A B).filter (fun m => IsRough u m)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
  -- Expand `sWeight m = ∑ f ∈ m.divisors, cWeight f` and swap sums over `m ∈ S` and `f ∈ Icc 1 B`!
  have hswap : ∑ m ∈ S, sWeight m / (m : ℝ) ≤
      (1 / (A : ℝ)) * ∑ f ∈ Finset.Icc 1 B, cWeight f *
        (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) := by
    have h1 : ∑ m ∈ S, sWeight m / (m : ℝ) ≤ (1 / (A : ℝ)) * ∑ m ∈ S, sWeight m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hAm : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sWeight_nonneg m) hApos hAm
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 : ∀ m ∈ S, sWeight m = ∑ f ∈ Finset.Icc 1 B, if f ∣ m then cWeight f else 0 := by
      intro m hm
      have hmIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hm0 : m ≠ 0 := by omega
      rw [sWeight_eq_sum_cWeight hm0, ← Finset.sum_filter]
      congr 1; ext f
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hfm, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hfm (by omega), (Nat.le_of_dvd (by omega) hfm).trans hmIcc.2⟩, hfm⟩,
        fun ⟨_, hfm⟩ => ⟨hfm, hm0⟩⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun f _ => ?_)
    have hfilt : (Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m) = S.filter (fun m => f ∣ m) := by
      ext m; simp only [S, Finset.mem_filter]; tauto
    rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  -- Split `f ∈ Icc 1 B` at `F := ⌊Real.sqrt (A : ℝ)⌋₊`!
  set F := ⌊Real.sqrt (A : ℝ)⌋₊
  have hF_le : (F : ℝ) ≤ Real.sqrt (A : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hF_gt : Real.sqrt (A : ℝ) - 1 < (F : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt (A : ℝ))]
  have hsqrtA_ge : C_sieve * (max u 2) ^ 100 ≤ Real.sqrt (A : ℝ) := by
    have h1 : (C_sieve * (max u 2) ^ 100) ^ 2 ≤ (A : ℝ) := by
      calc (C_sieve * (max u 2) ^ 100) ^ 2
          = C_sieve ^ 2 * (max u 2) ^ 200 := by ring
        _ ≤ C_bin_thr * (max u 2) ^ 200 := by gcongr; exact le_max_left _ _
        _ ≤ (A : ℝ) := hA_ge
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  -- Bound low `f ≤ F` via `one_form_rough_count_bound` on `r ∈ Icc ⌈A/f⌉ ⌊B/f⌋`!
  have hlow_f : ∀ f ∈ (Finset.Icc 1 B).filter (fun f => f ≤ F),
      (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) ≤
        4 * C_one * ((A : ℝ) / (f : ℝ)) / Real.log (2 * u) := by
    intro f hf
    have hf1 : 1 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    have hfF : f ≤ F := (Finset.mem_filter.mp hf).2
    have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
    have hf_le_sqrt : (f : ℝ) ≤ Real.sqrt (A : ℝ) := (by exact_mod_cast hfF : (f : ℝ) ≤ (F : ℝ)).trans hF_le
    set R_hi := 4 * A / f
    have hR_hi_ge : (3 : ℝ) * ((A : ℝ) / (f : ℝ)) ≤ (R_hi : ℝ) := by
      have hdiv : 4 * A / f * f + 4 * A % f = 4 * A := Nat.div_add_mod' (4 * A) f
      have hmod : 4 * A % f < f := Nat.mod_lt _ (by omega)
      have hAf_ge : (1 : ℝ) ≤ (A : ℝ) / (f : ℝ) := by
        rw [one_le_div hf_pos]
        have hsq : Real.sqrt (A : ℝ) ≤ (A : ℝ) := by
          have : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hA1)
          nlinarith [Real.sq_sqrt hApos.le]
        exact hf_le_sqrt.trans hsq
      have hreal : (R_hi : ℝ) * (f : ℝ) + ((4 * A % f : ℕ) : ℝ) = 4 * (A : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((4 * A % f : ℕ) : ℝ) < (f : ℝ) := by exact_mod_cast hmod
      rw [one_le_div hf_pos] at hAf_ge
      rw [← mul_div_assoc, div_le_iff₀ hf_pos]
      nlinarith
    have hR_hi_ge1 : 1 ≤ R_hi := by
      have : (1 : ℝ) ≤ (R_hi : ℝ) := by
        have hAf_ge : (1 : ℝ) ≤ (A : ℝ) / (f : ℝ) := by
          rw [one_le_div hf_pos]
          have : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hA1)
          exact hf_le_sqrt.trans (by nlinarith [Real.sq_sqrt hApos.le])
        linarith
      exact_mod_cast this
    have hR_hi_le : (R_hi : ℝ) ≤ 4 * ((A : ℝ) / (f : ℝ)) := by
      have h1 : ((4 * A / f : ℕ) : ℝ) ≤ ((4 * A : ℕ) : ℝ) / (f : ℝ) := Nat.cast_div_le
      simpa [R_hi, mul_div_assoc] using h1
    have hR_len : C_sieve * (max u 2) ^ 100 ≤ ((R_hi - 1 + 1 : ℕ) : ℝ) := by
      have heq : R_hi - 1 + 1 = R_hi := by omega
      rw [heq]
      have hAf_ge_sqrt : Real.sqrt (A : ℝ) ≤ (A : ℝ) / (f : ℝ) := by
        rw [le_div_iff₀ hf_pos]
        calc Real.sqrt (A : ℝ) * (f : ℝ) ≤ Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ) :=
              mul_le_mul_of_nonneg_left hf_le_sqrt (Real.sqrt_nonneg _)
          _ = (A : ℝ) := Real.mul_self_sqrt hApos.le
      linarith
    have hcard_inj :
        ((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card ≤
        ((Finset.Icc 1 R_hi).filter (fun r => IsRough u r)).card := by
      refine Finset.card_le_card_of_injOn (fun m => m / f) ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmR, hfm⟩
        rcases Finset.mem_Icc.mp hmIcc with ⟨hAm, hmB⟩
        obtain ⟨r, rfl⟩ := hfm
        have hdiv : f * r / f = r := Nat.mul_div_right r (by omega)
        dsimp only
        rw [hdiv]
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, isRough_of_dvd (dvd_mul_left r f) hmR⟩
        · by_contra hr0; push Not at hr0; have hr' : r = 0 := by omega
          subst hr'; simp at hAm; omega
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmB.trans hB4)
      · intro m₁ hm₁ m₂ hm₂ heq
        have hd1 := (Finset.mem_filter.mp hm₁).2.2
        have hd2 := (Finset.mem_filter.mp hm₂).2.2
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    have h1 := hOne 1 R_hi u hu hR_hi_ge1 hR_len
    have heq : R_hi - 1 + 1 = R_hi := by omega
    rw [heq] at h1
    have hlog_pos : 0 < Real.log (2 * u) := Real.log_pos (by linarith)
    calc (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ)
        ≤ (((Finset.Icc 1 R_hi).filter (fun r => IsRough u r)).card : ℝ) := by exact_mod_cast hcard_inj
      _ ≤ C_one * (R_hi : ℝ) / Real.log (2 * u) := h1
      _ ≤ C_one * (4 * ((A : ℝ) / (f : ℝ))) / Real.log (2 * u) := by gcongr
      _ = 4 * C_one * ((A : ℝ) / (f : ℝ)) / Real.log (2 * u) := by ring
  -- Bound high `f > F` trivially: `#{m ∈ Icc A B : f ∣ m} ≤ 4 * A / f`, and `f = f^(3/4) * f^(1/4)` with `f^(1/4) ≥ log(2 * u)`!
  have hhigh_f : ∀ f ∈ (Finset.Icc 1 B).filter (fun f => ¬ f ≤ F),
      (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) ≤
        5 * (A : ℝ) / ((f : ℝ) ^ ((3 : ℝ) / 4) * Real.log (2 * u)) := by
    intro f hf
    have hf1 : 1 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
    have hf_gt : F < f := by have := (Finset.mem_filter.mp hf).2; omega
    have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
    have hf_ge_sqrt : Real.sqrt (A : ℝ) ≤ (f : ℝ) := by
      have h1 : (F : ℝ) + 1 ≤ (f : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hf_gt
      linarith
    have htriv : (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) ≤ 4 * (A : ℝ) / (f : ℝ) := by
      have hcard_le : ((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card ≤ 4 * A / f := by
        have hsub : (Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m) ⊆
            (Finset.Icc 1 (4 * A / f)).image (fun r => f * r) := by
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmIcc, _, ⟨r, rfl⟩⟩
          rcases Finset.mem_Icc.mp hmIcc with ⟨hAm, hmB⟩
          refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmB.trans hB4)⟩, rfl⟩
          by_contra hr0; push Not at hr0; have hr' : r = 0 := by omega
          subst hr'; simp at hAm; omega
        calc ((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card
            ≤ ((Finset.Icc 1 (4 * A / f)).image (fun r => f * r)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (4 * A / f)).card := Finset.card_image_le
          _ = 4 * A / f := by rw [Nat.card_Icc]; simp
      calc (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ)
          ≤ ((4 * A / f : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ((4 * A : ℕ) : ℝ) / (f : ℝ) := Nat.cast_div_le
        _ = 4 * (A : ℝ) / (f : ℝ) := by push_cast; ring
    -- Since `f ≥ √A ≥ 2 * (max u 2)^100`, we have `f^(1/4) ≥ (max u 2)^25 ≥ 2 * u ≥ log(2 * u)`!
    have hf14_ge : Real.log (2 * u) ≤ (f : ℝ) ^ ((1 : ℝ) / 4) := by
      have hlog_le : Real.log (2 * u) ≤ 2 * u := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2u_le : 2 * u ≤ (max u 2) ^ 25 := by
        have hm2 : 2 ≤ max u 2 := le_max_right u 2
        have hmu : u ≤ max u 2 := le_max_left u 2
        have hpow : (max u 2) ^ 2 ≤ (max u 2) ^ 25 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith
      have hpow_le_f14 : (max u 2) ^ 25 ≤ (f : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (max u 2) ^ 100 ≤ (f : ℝ) := by
          have h2 : (max u 2) ^ 100 ≤ C_sieve * (max u 2) ^ 100 :=
            le_mul_of_one_le_left (by positivity) (by linarith)
          exact h2.trans (hsqrtA_ge.trans hf_ge_sqrt)
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h3 : ((max u 2) ^ 100) ^ ((1 : ℝ) / 4) = (max u 2) ^ 25 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max u 2)]; norm_num
        rwa [h3] at h2
      linarith
    have hlog_pos : 0 < Real.log (2 * u) := Real.log_pos (by linarith)
    have hf_split : (f : ℝ) = (f : ℝ) ^ ((3 : ℝ) / 4) * (f : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hf_pos]; norm_num
    calc (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ)
        ≤ 4 * (A : ℝ) / (f : ℝ) := htriv
      _ = 4 * (A : ℝ) / ((f : ℝ) ^ ((3 : ℝ) / 4) * (f : ℝ) ^ ((1 : ℝ) / 4)) := by conv_lhs => rw [hf_split]
      _ ≤ 4 * (A : ℝ) / ((f : ℝ) ^ ((3 : ℝ) / 4) * Real.log (2 * u)) := by gcongr
      _ ≤ 5 * (A : ℝ) / ((f : ℝ) ^ ((3 : ℝ) / 4) * Real.log (2 * u)) := by gcongr; norm_num
  -- Sum low and high parts!
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 B) (fun f => f ≤ F)
    (fun f => cWeight f * (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ))).symm
  have hlog_pos : 0 < Real.log (2 * u) := Real.log_pos (by linarith)
  have hlow_sum :
      (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => f ≤ F),
        cWeight f * (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) ≤
      4 * C_one * Cc / Real.log (2 * u) := by
    calc (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => f ≤ F),
            cWeight f * (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ)
        ≤ (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => f ≤ F),
            cWeight f * (4 * C_one * ((A : ℝ) / (f : ℝ)) / Real.log (2 * u)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f hf =>
            mul_le_mul_of_nonneg_left (hlow_f f hf) (cWeight_nonneg f)) (by positivity)
      _ = (4 * C_one / Real.log (2 * u)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => f ≤ F), cWeight f / (f : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => by field_simp [hApos.ne']
      _ ≤ (4 * C_one / Real.log (2 * u)) * ∑ f ∈ Finset.Icc 1 B, cWeight f / (f : ℝ) ^ ((3 : ℝ) / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ f ∈ (Finset.Icc 1 B).filter (fun f => f ≤ F), cWeight f / (f : ℝ)
              ≤ ∑ f ∈ Finset.Icc 1 B, cWeight f / (f : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f _ _ =>
                  div_nonneg (cWeight_nonneg f) (Nat.cast_nonneg f)
            _ ≤ ∑ f ∈ Finset.Icc 1 B, cWeight f / (f : ℝ) ^ ((3 : ℝ) / 4) := by
                refine Finset.sum_le_sum fun f hf => ?_
                have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hf).1
                have hle : (f : ℝ) ^ ((3 : ℝ) / 4) ≤ (f : ℝ) := by
                  simpa using Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
                exact div_le_div_of_nonneg_left (cWeight_nonneg f) (Real.rpow_pos_of_pos (by linarith) _) hle
      _ ≤ (4 * C_one / Real.log (2 * u)) * Cc :=
          mul_le_mul_of_nonneg_left (hCsum B) (by positivity)
      _ = 4 * C_one * Cc / Real.log (2 * u) := by ring
  have hhigh_sum :
      (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => ¬ f ≤ F),
        cWeight f * (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) ≤
      5 * Cc / Real.log (2 * u) := by
    calc (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => ¬ f ≤ F),
            cWeight f * (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ)
        ≤ (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => ¬ f ≤ F),
            cWeight f * (5 * (A : ℝ) / ((f : ℝ) ^ ((3 : ℝ) / 4) * Real.log (2 * u))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f hf =>
            mul_le_mul_of_nonneg_left (hhigh_f f hf) (cWeight_nonneg f)) (by positivity)
      _ = (5 / Real.log (2 * u)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => ¬ f ≤ F),
            cWeight f / (f : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => by field_simp [hApos.ne']
      _ ≤ (5 / Real.log (2 * u)) * ∑ f ∈ Finset.Icc 1 B, cWeight f / (f : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f _ _ =>
            div_nonneg (cWeight_nonneg f) (Real.rpow_nonneg (Nat.cast_nonneg f) _)) (by positivity)
      _ ≤ (5 / Real.log (2 * u)) * Cc := mul_le_mul_of_nonneg_left (hCsum B) (by positivity)
      _ = 5 * Cc / Real.log (2 * u) := by ring
  calc ∑ m ∈ S, sWeight m / (m : ℝ)
      ≤ (1 / (A : ℝ)) * ∑ f ∈ Finset.Icc 1 B, cWeight f *
          (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) := hswap
    _ = (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => f ≤ F),
          cWeight f * (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) +
        (1 / (A : ℝ)) * ∑ f ∈ (Finset.Icc 1 B).filter (fun f => ¬ f ≤ F),
          cWeight f * (((Finset.Icc A B).filter (fun m => IsRough u m ∧ f ∣ m)).card : ℝ) := by
        rw [hsplit, mul_add]
    _ ≤ 4 * C_one * Cc / Real.log (2 * u) + 5 * Cc / Real.log (2 * u) := add_le_add hlow_sum hhigh_sum
    _ = C_bin / Real.log (2 * u) := by dsimp only [C_bin]; ring

/-- **Two-Form Shifted Rough Count Bound:**
There exists an absolute constant `C_two_thr ≥ 2` such that for any nonzero integer shift `h ≠ 0`,
any integers `N₁ ≤ N₂` with `∀ n ∈ Icc N₁ N₂, 0 < (n : ℤ) + h`, any moduli `k₁, k₂ ≥ 1`,
and any roughness cutoffs `u₁, u₂ ≥ 1`:
if `C_two_thr * (k₁ * k₂ : ℝ) * (max (max u₁ u₂) 2)^100 ≤ (N₂ - N₁ + 1 : ℝ)`, then
`#{n ∈ Icc N₁ N₂ : k₁ ∣ n ∧ IsRough u₁ (n / k₁) ∧ k₂ ∣ ((n : ℤ) + h).toNat ∧ IsRough u₂ (((n : ℤ) + h).toNat / k₂)}`
`≤ 128 * |h| * s(2 * |h|) * ((N₂ - N₁ + 1 : ℕ) : ℝ) * (s(k₁) / (k₁ * log(2 u₁))) * (s(k₂) / (k₂ * log(2 u₂)))`. -/
theorem two_form_rough_count_bound :
    ∃ C_two_thr : ℝ, 2 ≤ C_two_thr ∧
      ∀ (h : ℤ), h ≠ 0 →
      ∀ (N₁ N₂ k₁ k₂ : ℕ) (u₁ u₂ : ℝ),
        N₁ ≤ N₂ → 1 ≤ k₁ → 1 ≤ k₂ → 1 ≤ u₁ → 1 ≤ u₂ →
        (∀ n ∈ Finset.Icc N₁ N₂, 0 < (n : ℤ) + h) →
        C_two_thr * ((k₁ : ℝ) * (k₂ : ℝ)) * (max (max u₁ u₂) 2) ^ 100 ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) →
        (((Finset.Icc N₁ N₂).filter (fun n =>
          k₁ ∣ n ∧ IsRough u₁ (n / k₁) ∧
          k₂ ∣ ((n : ℤ) + h).toNat ∧ IsRough u₂ (((n : ℤ) + h).toNat / k₂))).card : ℝ) ≤
        128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
          (sWeight k₁ / ((k₁ : ℝ) * Real.log (2 * u₁))) *
          (sWeight k₂ / ((k₂ : ℝ) * Real.log (2 * u₂))) := by
  obtain ⟨C_sieve, hCs, hSelb⟩ := selberg_quantitative_bound
  refine ⟨2 * C_sieve, by linarith, fun h hh N₁ N₂ k₁ k₂ u₁ u₂ hN12 hk1 hk2 hu1 hu2 hpos_shift hlen => ?_⟩
  set S_sol := (Finset.Icc N₁ N₂).filter (fun n =>
    k₁ ∣ n ∧ IsRough u₁ (n / k₁) ∧
    k₂ ∣ ((n : ℤ) + h).toNat ∧ IsRough u₂ (((n : ℤ) + h).toNat / k₂))
  have hlog1_pos : 0 < Real.log (2 * u₁) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log (2 * u₂) := Real.log_pos (by linarith)
  have hrhs_nn : 0 ≤ 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
      (sWeight k₁ / ((k₁ : ℝ) * Real.log (2 * u₁))) *
      (sWeight k₂ / ((k₂ : ℝ) * Real.log (2 * u₂))) := by
    have hs0 := sWeight_nonneg (2 * h.natAbs)
    have hs1 := sWeight_nonneg k₁
    have hs2 := sWeight_nonneg k₂
    positivity
  by_cases hEmpty : S_sol = ∅
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]; exact hrhs_nn
  · have hNe : S_sol.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    -- Let `n₀ = S_sol.min' hNe` be the smallest solution in `[N₁, N₂]`!
    set n₀ := S_sol.min' hNe
    have hn₀_mem : n₀ ∈ S_sol := Finset.min'_mem S_sol hNe
    rcases Finset.mem_filter.mp hn₀_mem with ⟨hn₀_Icc, hk1_n₀, _, hk2_n₀h, _⟩
    set L := Nat.lcm k₁ k₂
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hL_le_mul : L ≤ k₁ * k₂ :=
      Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd (dvd_mul_right k₁ k₂) (dvd_mul_left k₂ k₁))
    -- `gcd k₁ k₂ ∣ h.natAbs`, hence `gcd k₁ k₂ ≤ h.natAbs`, hence `1 / L ≤ h.natAbs / (k₁ * k₂)`!
    have hgcd_dvd_h : Nat.gcd k₁ k₂ ∣ h.natAbs := by
      set g := Nat.gcd k₁ k₂
      have hg1 : (g : ℤ) ∣ (n₀ : ℤ) := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left k₁ k₂).trans hk1_n₀)
      have hg2 : (g : ℤ) ∣ (n₀ : ℤ) + h := by
        have h1 := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right k₁ k₂).trans hk2_n₀h)
        have hpos := hpos_shift n₀ hn₀_Icc
        rwa [Int.toNat_of_nonneg hpos.le] at h1
      have hgh : (g : ℤ) ∣ h := by
        have := dvd_sub hg2 hg1; simpa using this
      exact Int.natCast_dvd.mp hgh
    have hgcd_le_h : Nat.gcd k₁ k₂ ≤ h.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hh) hgcd_dvd_h
    -- Every `n ∈ S_sol` writes `n = n₀ + L * t` with `t ∈ range V` where `V = (N₂ - N₁) / L + 1`.
    set V := (N₂ - N₁) / L + 1
    have hV_le : (V : ℝ) ≤ 2 * ((N₂ - N₁ + 1 : ℕ) : ℝ) / (L : ℝ) := by
      have h1 : (((N₂ - N₁) / L : ℕ) : ℝ) ≤ ((N₂ - N₁ : ℕ) : ℝ) / (L : ℝ) := Nat.cast_div_le
      have hL_le_N : (L : ℝ) ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) := by
        have h1' : (L : ℝ) ≤ (k₁ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hL_le_mul
        have h2' : (1 : ℝ) ≤ 2 * C_sieve * (max (max u₁ u₂) 2) ^ 100 := by
          have : (2 : ℝ) ≤ max (max u₁ u₂) 2 := le_max_right _ _
          have : (1 : ℝ) ≤ (max (max u₁ u₂) 2) ^ 100 := one_le_pow₀ (by linarith)
          nlinarith
        have hk12_nn : (0 : ℝ) ≤ (k₁ : ℝ) * (k₂ : ℝ) := by positivity
        nlinarith
      have hdiv1 : (1 : ℝ) ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) / (L : ℝ) := (one_le_div (by exact_mod_cast hL_pos)).mpr hL_le_N
      have hNle : ((N₂ - N₁ : ℕ) : ℝ) ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N₂ - N₁)
      have hdiv2 : ((N₂ - N₁ : ℕ) : ℝ) / (L : ℝ) ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_right hNle (Nat.cast_nonneg L)
      calc (V : ℝ) = (((N₂ - N₁) / L : ℕ) : ℝ) + 1 := by dsimp only [V]; push_cast; rfl
        _ ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) / (L : ℝ) + ((N₂ - N₁ + 1 : ℕ) : ℝ) / (L : ℝ) := add_le_add (h1.trans hdiv2) hdiv1
        _ = 2 * ((N₂ - N₁ + 1 : ℕ) : ℝ) / (L : ℝ) := by ring
    have hV_ge : C_sieve * (max (max u₁ u₂) 2) ^ 100 ≤ (V : ℝ) := by
      have hdiv : (N₂ - N₁) / L * L + (N₂ - N₁) % L = N₂ - N₁ := Nat.div_add_mod' (N₂ - N₁) L
      have hmod : (N₂ - N₁) % L < L := Nat.mod_lt _ hL_pos
      have h1 : ((N₂ - N₁ + 1 : ℕ) : ℝ) ≤ (V : ℝ) * (L : ℝ) := by
        have : N₂ - N₁ + 1 ≤ V * L := by dsimp only [V]; nlinarith
        exact_mod_cast this
      have hL_le : (L : ℝ) ≤ (k₁ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hL_le_mul
      have h2 : C_sieve * (max (max u₁ u₂) 2) ^ 100 * (L : ℝ) ≤ (V : ℝ) * (L : ℝ) := by
        calc C_sieve * (max (max u₁ u₂) 2) ^ 100 * (L : ℝ)
            ≤ 2 * C_sieve * ((k₁ : ℝ) * (k₂ : ℝ)) * (max (max u₁ u₂) 2) ^ 100 := by
              have hnn : 0 ≤ C_sieve * (max (max u₁ u₂) 2) ^ 100 := by positivity
              nlinarith
          _ ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) := hlen
          _ ≤ (V : ℝ) * (L : ℝ) := h1
      exact le_of_mul_le_mul_right h2 (by exact_mod_cast hL_pos)
    -- Define the sieve prime set `P` = odd primes `p ≤ max u₁ u₂` not dividing `B := 2 * h.natAbs * k₁ * k₂`!
    set B := 2 * h.natAbs * k₁ * k₂
    have hB0 : B ≠ 0 := by
      have : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
      positivity
    set z := max u₁ u₂
    set P := ((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ B)
    have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hP_ge3 : ∀ p ∈ P, 3 ≤ p := by
      intro p hp
      have hpP := hP p hp
      have hndvd : ¬ p ∣ B := (Finset.mem_filter.mp hp).2
      have hne2 : p ≠ 2 := by
        intro h2; subst h2; exact hndvd (by dsimp only [B]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _)
      have := hpP.two_le; omega
    have hP_not_L : ∀ p ∈ P, ¬ p ∣ L := by
      intro p hp hdiv
      have hndvd : ¬ p ∣ B := (Finset.mem_filter.mp hp).2
      have hL_dvd : L ∣ k₁ * k₂ := Nat.lcm_dvd (dvd_mul_right k₁ k₂) (dvd_mul_left k₂ k₁)
      exact hndvd ((hdiv.trans hL_dvd).trans (by dsimp only [B]; rw [mul_assoc (2 * h.natAbs)]; exact dvd_mul_left (k₁ * k₂) _))
    have hP_not_h : ∀ p ∈ P, ¬ p ∣ h.natAbs := by
      intro p hp hdiv
      have hndvd : ¬ p ∣ B := (Finset.mem_filter.mp hp).2
      exact hndvd (hdiv.trans (by dsimp only [B]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ 2) _) _))
    -- Define forbidden residue sets `E p ⊆ ZMod p` for `t ∈ range V`!
    -- For `p ∈ P`, `(L : ZMod p)` is invertible, so `a₁ p = -(n₀ : ZMod p) * (L : ZMod p)⁻¹`
    -- and `a₂ p = -((n₀ : ZMod p) + (h : ZMod p)) * (L : ZMod p)⁻¹` are DISTINCT!
    let a₁ : (p : ℕ) → ZMod p := fun p => -(n₀ : ZMod p) * (L : ZMod p)⁻¹
    let a₂ : (p : ℕ) → ZMod p := fun p => -((n₀ : ZMod p) + (h : ZMod p)) * (L : ZMod p)⁻¹
    let E : (p : ℕ) → Finset (ZMod p) := fun p =>
      (if (p : ℝ) ≤ u₁ then {a₁ p} else ∅) ∪ (if (p : ℝ) ≤ u₂ then {a₂ p} else ∅)
    have hE_ne : ∀ p ∈ P, a₁ p ≠ a₂ p := by
      intro p hp heq
      have : Fact p.Prime := ⟨hP p hp⟩
      have hLne : (L : ZMod p) ≠ 0 := by
        intro h0; exact hP_not_L p hp ((ZMod.natCast_eq_zero_iff L p).mp h0)
      have h1 : -(n₀ : ZMod p) = -((n₀ : ZMod p) + (h : ZMod p)) :=
        mul_right_cancel₀ (inv_ne_zero hLne) heq
      have hh0 : (h : ZMod p) = 0 := by
        have h2 := neg_inj.mp h1
        exact (add_left_cancel (a := (n₀ : ZMod p)) (by simpa using h2.symm))
      have hdvd_h : (p : ℤ) ∣ h := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hh0
      exact hP_not_h p hp (Int.natCast_dvd.mp hdvd_h)
    have hE_card : ∀ p ∈ P,
        (E p).card = (if (p : ℝ) ≤ u₁ then 1 else 0) + (if (p : ℝ) ≤ u₂ then 1 else 0) := by
      intro p hp
      dsimp only [E]
      by_cases h1 : (p : ℝ) ≤ u₁ <;> by_cases h2 : (p : ℝ) ≤ u₂
      · simp only [h1, h2, ↓reduceIte, Finset.card_union_of_disjoint
          (Finset.disjoint_singleton.mpr (hE_ne p hp)), Finset.card_singleton]
      · simp only [h1, h2, ↓reduceIte, Finset.union_empty, Finset.card_singleton, add_zero]
      · simp only [h1, h2, ↓reduceIte, Finset.empty_union, Finset.card_singleton, zero_add]
      · simp only [h1, h2, ↓reduceIte, Finset.union_empty, Finset.card_empty, add_zero]
    have hE_pos : ∀ p ∈ P, 1 ≤ (E p).card := by
      intro p hp
      rw [hE_card p hp]
      have hp_le_z : (p : ℝ) ≤ z :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2 : (p : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans
          (Nat.floor_le (by dsimp only [z]; linarith [le_max_left u₁ u₂]))
      rcases le_max_iff.mp hp_le_z with h1 | h2
      · rw [ite_eq_left h1]; split_ifs <;> omega
      · rw [ite_eq_left h2]; split_ifs <;> omega
    have hE_le2 : ∀ p ∈ P, (E p).card ≤ 2 := by
      intro p hp; rw [hE_card p hp]; split_ifs <;> omega
    have hE_lt : ∀ p ∈ P, (E p).card < p := by
      intro p hp; exact lt_of_le_of_lt (hE_le2 p hp) (by have := hP_ge3 p hp; omega)
    -- Map `S_sol` injectively into `{t ∈ range V : ∀ p ∈ P, (t : ZMod p) ∉ E p}` via `n ↦ (n - n₀) / L`!
    have hcard_le : S_sol.card ≤ ((Finset.range V).filter (fun t => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n - n₀) / L) ?_ ?_
      · intro n hn
        have hn_ge : n₀ ≤ n := Finset.min'_le S_sol n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hk1_n, hr1, hk2_nh, hr2⟩
        have hL_dvd : L ∣ (n - n₀) := by
          refine Nat.lcm_dvd ?_ ?_
          · exact Nat.dvd_sub hk1_n hk1_n₀
          · have hpos_n := hpos_shift n hnIcc
            have hpos_n0 := hpos_shift n₀ hn₀_Icc
            have hsub : ((n : ℤ) + h).toNat - ((n₀ : ℤ) + h).toNat = n - n₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub hk2_nh hk2_n₀h
        have hn_eq : n = n₀ + L * ((n - n₀) / L) := by
          have := Nat.mul_div_cancel' hL_dvd; omega
        have ht_lt : (n - n₀) / L < V := by
          have hle : n - n₀ ≤ N₂ - N₁ := by
            have := Finset.mem_Icc.mp hnIcc; have := Finset.mem_Icc.mp hn₀_Icc; omega
          have hdiv : (n - n₀) / L ≤ (N₂ - N₁) / L := Nat.div_le_div_right hle
          dsimp only [V]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, fun p hp hmem => ?_⟩
        have : Fact p.Prime := ⟨hP p hp⟩
        have hLne : (L : ZMod p) ≠ 0 := fun h0 => hP_not_L p hp ((ZMod.natCast_eq_zero_iff L p).mp h0)
        dsimp only [E] at hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · by_cases hpu1 : (p : ℝ) ≤ u₁
          · rw [ite_eq_left hpu1, Finset.mem_singleton] at h1
            have hzero : (n : ZMod p) = 0 := by
              conv_lhs => rw [hn_eq]
              push_cast; rw [h1]; dsimp only [a₁]
              calc (n₀ : ZMod p) + (L : ZMod p) * (-(n₀ : ZMod p) * (L : ZMod p)⁻¹)
                  = (n₀ : ZMod p) - (n₀ : ZMod p) * ((L : ZMod p) * (L : ZMod p)⁻¹) := by ring
                _ = 0 := by rw [mul_inv_cancel₀ hLne, mul_one, sub_self]
            have hp_dvd_n : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hzero
            have hp_not_k1 : ¬ p ∣ k₁ := fun hdiv => (Finset.mem_filter.mp hp).2
              (hdiv.trans (by dsimp only [B]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
            have hp_dvd_q : p ∣ (n / k₁) := by
              have hmul : k₁ * (n / k₁) = n := Nat.mul_div_cancel' hk1_n
              rw [← hmul] at hp_dvd_n
              exact ((hP p hp).dvd_mul.mp hp_dvd_n).resolve_left hp_not_k1
            exact not_lt.mpr hpu1 (hr1 p (hP p hp) hp_dvd_q)
          · rw [ite_eq_right hpu1] at h1; exact (Finset.notMem_empty _ h1).elim
        · by_cases hpu2 : (p : ℝ) ≤ u₂
          · rw [ite_eq_left hpu2, Finset.mem_singleton] at h2
            have hzero_Z : (((n : ℤ) + h : ℤ) : ZMod p) = 0 := by
              have hn_eq_Z : (n : ZMod p) = (n₀ : ZMod p) + (L : ZMod p) * (((n - n₀) / L : ℕ) : ZMod p) := by
                conv_lhs => rw [hn_eq]
                rw [Nat.cast_add, Nat.cast_mul]
              rw [Int.cast_add, Int.cast_natCast, hn_eq_Z, h2]; dsimp only [a₂]
              calc (n₀ : ZMod p) + (L : ZMod p) * (-((n₀ : ZMod p) + (h : ZMod p)) * (L : ZMod p)⁻¹) + (h : ZMod p)
                  = ((n₀ : ZMod p) + (h : ZMod p)) - ((n₀ : ZMod p) + (h : ZMod p)) * ((L : ZMod p) * (L : ZMod p)⁻¹) := by ring
                _ = 0 := by rw [mul_inv_cancel₀ hLne, mul_one, sub_self]
            have hpos_n := hpos_shift n hnIcc
            have hzero : (((n : ℤ) + h).toNat : ZMod p) = 0 := by
              have hcast : ((((n : ℤ) + h).toNat : ℕ) : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hpos_n.le
              rw [← Int.cast_natCast, hcast]; exact hzero_Z
            have hp_dvd_nh : p ∣ ((n : ℤ) + h).toNat := (ZMod.natCast_eq_zero_iff _ p).mp hzero
            have hp_not_k2 : ¬ p ∣ k₂ := fun hdiv => (Finset.mem_filter.mp hp).2
              (hdiv.trans (by dsimp only [B]; exact dvd_mul_left _ _))
            have hp_dvd_q : p ∣ (((n : ℤ) + h).toNat / k₂) := by
              have hmul : k₂ * (((n : ℤ) + h).toNat / k₂) = ((n : ℤ) + h).toNat := Nat.mul_div_cancel' hk2_nh
              rw [← hmul] at hp_dvd_nh
              exact ((hP p hp).dvd_mul.mp hp_dvd_nh).resolve_left hp_not_k2
            exact not_lt.mpr hpu2 (hr2 p (hP p hp) hp_dvd_q)
          · rw [ite_eq_right hpu2] at h2; exact (Finset.notMem_empty _ h2).elim
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1_ge : n₀ ≤ n₁ := Finset.min'_le S_sol n₁ hn₁
        have h2_ge : n₀ ≤ n₂ := Finset.min'_le S_sol n₂ hn₂
        have hL1 : L ∣ (n₁ - n₀) := by
          rcases Finset.mem_filter.mp hn₁ with ⟨hnIcc, hk1_n, _, hk2_nh, _⟩
          refine Nat.lcm_dvd (Nat.dvd_sub hk1_n hk1_n₀) ?_
          have hpos_n := hpos_shift n₁ hnIcc; have hpos_n0 := hpos_shift n₀ hn₀_Icc
          have hsub : ((n₁ : ℤ) + h).toNat - ((n₀ : ℤ) + h).toNat = n₁ - n₀ := by omega
          rw [← hsub]; exact Nat.dvd_sub hk2_nh hk2_n₀h
        have hL2 : L ∣ (n₂ - n₀) := by
          rcases Finset.mem_filter.mp hn₂ with ⟨hnIcc, hk1_n, _, hk2_nh, _⟩
          refine Nat.lcm_dvd (Nat.dvd_sub hk1_n hk1_n₀) ?_
          have hpos_n := hpos_shift n₂ hnIcc; have hpos_n0 := hpos_shift n₀ hn₀_Icc
          have hsub : ((n₂ : ℤ) + h).toNat - ((n₀ : ℤ) + h).toNat = n₂ - n₀ := by omega
          rw [← hsub]; exact Nat.dvd_sub hk2_nh hk2_n₀h
        dsimp only at heq
        have hsub_eq : n₁ - n₀ = n₂ - n₀ := by
          rw [← Nat.mul_div_cancel' hL1, ← Nat.mul_div_cancel' hL2, heq]
        omega
    -- Apply `selberg_quantitative_bound`!
    have hselb_app := hSelb V z P hP E hE_pos hE_lt hE_le2
      (fun p hp => (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2 : (p : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans
        (Nat.floor_le (by dsimp only [z]; linarith [le_max_left u₁ u₂])))
      hV_ge
    -- Lower bound `G = ∏_{p ∈ P} (1 - |E p|/p)⁻¹ ≥ (log(2 u₁) * log(2 u₂)) / (16 * s(B))`!
    set G := ∏ p ∈ P, (1 - ((E p).card : ℝ) / (p : ℝ))⁻¹
    have hG_ge : Real.log (2 * u₁) * Real.log (2 * u₂) / (16 * sWeight B) ≤ G := by
      let P₁ := ((Finset.Icc 1 ⌊u₁⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ B)
      let P₂ := ((Finset.Icc 1 ⌊u₂⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ B)
      have hP1_sub : P₁ ⊆ P := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hndvd⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpIcc, hpP⟩
        have hu1_le : ⌊u₁⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor (le_max_left u₁ u₂)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, (Finset.mem_Icc.mp hpIcc).2.trans hu1_le⟩, hpP⟩, hndvd⟩
      have hP2_sub : P₂ ⊆ P := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hndvd⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpIcc, hpP⟩
        have hu2_le : ⌊u₂⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor (le_max_right u₁ u₂)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, (Finset.mem_Icc.mp hpIcc).2.trans hu2_le⟩, hpP⟩, hndvd⟩
      -- Key product split: `∏_{p ∈ P} (1 - |E p|/p)⁻¹ ≥ (∏_{p ∈ P₁} (1 - 1/p)⁻¹) * (∏_{p ∈ P₂} (1 - 1/p)⁻¹)`!
      have hG_prod_ge :
          (∏ p ∈ P₁, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ P₂, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤ G := by
        have h1_ext : ∏ p ∈ P₁, (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
            ∏ p ∈ P, if (p : ℝ) ≤ u₁ then (1 - (1 : ℝ) / (p : ℝ))⁻¹ else 1 := by
          rw [← Finset.prod_filter]
          congr 1; ext p
          simp only [P₁, P, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨⟨_, hle⟩, hpP⟩, hndvd⟩
            refine ⟨⟨⟨⟨hpP.two_le, hle.trans (Nat.floor_le_floor (le_max_left u₁ u₂))⟩, hpP⟩, hndvd⟩,
              (by exact_mod_cast hle : (p : ℝ) ≤ (⌊u₁⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))⟩
          · rintro ⟨⟨⟨⟨_, _⟩, hpP⟩, hndvd⟩, hpu1⟩
            exact ⟨⟨⟨hpP.one_le, Nat.le_floor hpu1⟩, hpP⟩, hndvd⟩
        have h2_ext : ∏ p ∈ P₂, (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
            ∏ p ∈ P, if (p : ℝ) ≤ u₂ then (1 - (1 : ℝ) / (p : ℝ))⁻¹ else 1 := by
          rw [← Finset.prod_filter]
          congr 1; ext p
          simp only [P₂, P, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨⟨_, hle⟩, hpP⟩, hndvd⟩
            refine ⟨⟨⟨⟨hpP.two_le, hle.trans (Nat.floor_le_floor (le_max_right u₁ u₂))⟩, hpP⟩, hndvd⟩,
              (by exact_mod_cast hle : (p : ℝ) ≤ (⌊u₂⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))⟩
          · rintro ⟨⟨⟨⟨_, _⟩, hpP⟩, hndvd⟩, hpu2⟩
            exact ⟨⟨⟨hpP.one_le, Nat.le_floor hpu2⟩, hpP⟩, hndvd⟩
        rw [h1_ext, h2_ext, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun p hp => by
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos this
            linarith
          split_ifs <;> positivity) fun p hp => ?_
        rw [hE_card p hp]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP_ge3 p hp
        have hpos1 : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3; linarith
        have hpos2 : 0 < 1 - (2 : ℝ) / (p : ℝ) := by
          have : (2 : ℝ) / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3; linarith
        by_cases h1 : (p : ℝ) ≤ u₁ <;> by_cases h2 : (p : ℝ) ≤ u₂
        · simp only [h1, h2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          have h11 : ((1 : ℝ) + 1) = 2 := by norm_num
          rw [h11, ← mul_inv]
          refine inv_anti₀ hpos2 ?_
          have : (1 - (1 : ℝ) / (p : ℝ)) * (1 - (1 : ℝ) / (p : ℝ)) = 1 - 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by ring
          rw [this]; linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity]
        · simp only [h1, h2, ↓reduceIte, Nat.cast_one, add_zero, mul_one, le_refl]
        · simp only [h1, h2, ↓reduceIte, Nat.cast_one, zero_add, one_mul, le_refl]
        · simp only [h1, h2, ↓reduceIte, Nat.cast_zero, add_zero, mul_one, zero_div, sub_zero, inv_one, le_refl]
      -- Reinsert excluded primes `p ∣ B` into `P₁` and `P₂`:
      have hreinsert : ∀ u : ℝ, 1 ≤ u →
          Real.log (2 * u) / 4 ≤
            (∏ p ∈ ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ B), (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
            (∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) := by
        intro u hu
        have h1 := log_two_mul_le_four_prod_inv_one_sub_prime u hu
        have hsplit := (Finset.prod_filter_mul_prod_filter_not ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime)
          (fun p => p ∣ B) (fun p => (1 - (1 : ℝ) / (p : ℝ))⁻¹)).symm
        have hsubB : ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => p ∣ B) ⊆ B.primeFactors := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp1, hdiv⟩
          exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp1).2, hdiv, hB0⟩
        have hB_le : ∏ p ∈ ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => p ∣ B), (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
            ∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          refine prod_le_prod_of_subset_of_one_le_real hsubB _ (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
            have : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
            positivity) fun p hp _ => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2; linarith
          exact (one_le_inv₀ hpos).mpr (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
        have hnn : 0 ≤ ∏ p ∈ ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ B), (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          Finset.prod_nonneg fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
            have : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
            positivity
        calc Real.log (2 * u) / 4
            ≤ ∏ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
              simpa only [one_div] using h1
          _ = (∏ p ∈ ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ B), (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
              (∏ p ∈ ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => p ∣ B), (1 - (1 : ℝ) / (p : ℝ))⁻¹) := by
              rw [hsplit, mul_comm]
          _ ≤ (∏ p ∈ ((Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ B), (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
              (∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) := mul_le_mul_of_nonneg_left hB_le hnn
      -- And `(∏_{p ∈ B.primeFactors} (1 - 1/p)⁻¹)² = sWeight B`!
      have hB_sq : (∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 2 = sWeight B := by
        rw [sWeight_eq_prod_primeFactors hB0, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        have hp_sub : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          linarith
        field_simp [hp_pos.ne', hp_sub]
      have h1 := hreinsert u₁ hu1
      have h2 := hreinsert u₂ hu2
      have hP1_nn : 0 ≤ (∏ p ∈ P₁, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) :=
        le_trans (by positivity) h1
      have hB_pos : 0 < sWeight B := sWeight_pos hB0
      rw [div_le_iff₀ (by positivity)]
      calc Real.log (2 * u₁) * Real.log (2 * u₂)
          = 16 * ((Real.log (2 * u₁) / 4) * (Real.log (2 * u₂) / 4)) := by ring
        _ ≤ 16 * (((∏ p ∈ P₁, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹)) *
                  ((∏ p ∈ P₂, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) hP1_nn) (by norm_num)
        _ = 16 * ((∏ p ∈ P₁, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ P₂, (1 - (1 : ℝ) / (p : ℝ))⁻¹)) *
              (∏ p ∈ B.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 2 := by ring
        _ ≤ 16 * G * sWeight B := by rw [hB_sq]; gcongr
        _ = G * (16 * sWeight B) := by ring
    -- Combine: `sWeight B = sWeight (2 * |h| * k₁ * k₂) ≤ sWeight (2 * |h|) * sWeight k₁ * sWeight k₂`
    -- and `1 / L = gcd k₁ k₂ / (k₁ * k₂) ≤ |h| / (k₁ * k₂)`!
    have hsB_le : sWeight B ≤ sWeight (2 * h.natAbs) * sWeight k₁ * sWeight k₂ := by
      dsimp only [B]
      calc sWeight (2 * h.natAbs * k₁ * k₂)
          ≤ sWeight (2 * h.natAbs * k₁) * sWeight k₂ := sWeight_mul_le _ _
        _ ≤ (sWeight (2 * h.natAbs) * sWeight k₁) * sWeight k₂ :=
            mul_le_mul_of_nonneg_right (sWeight_mul_le _ _) (sWeight_nonneg k₂)
    have hL_inv : (1 : ℝ) / (L : ℝ) ≤ (h.natAbs : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ)) := by
      have hgl : (Nat.gcd k₁ k₂ : ℝ) * (L : ℝ) = (k₁ : ℝ) * (k₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm k₁ k₂
      have hL_pos_R : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hk12_pos : (0 : ℝ) < (k₁ : ℝ) * (k₂ : ℝ) := by positivity
      rw [div_le_div_iff₀ hL_pos_R hk12_pos, one_mul, ← hgl]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgcd_le_h) hL_pos_R.le
    calc (S_sol.card : ℝ)
        ≤ (((Finset.range V).filter (fun t => ∀ p ∈ P, (t : ZMod p) ∉ E p)).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ 4 * (V : ℝ) / G := hselb_app
      _ ≤ 4 * (2 * ((N₂ - N₁ + 1 : ℕ) : ℝ) / (L : ℝ)) / (Real.log (2 * u₁) * Real.log (2 * u₂) / (16 * sWeight B)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hV_le (by norm_num))
            (div_pos (mul_pos hlog1_pos hlog2_pos) (by have := sWeight_pos hB0; positivity)) hG_ge
      _ = 128 * sWeight B * ((N₂ - N₁ + 1 : ℕ) : ℝ) * (1 / (L : ℝ)) / (Real.log (2 * u₁) * Real.log (2 * u₂)) := by
          field_simp [hlog1_pos.ne', hlog2_pos.ne', (by exact_mod_cast hL_pos.ne' : (L : ℝ) ≠ 0), (sWeight_pos hB0).ne']
          ring
      _ ≤ 128 * (sWeight (2 * h.natAbs) * sWeight k₁ * sWeight k₂) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
            ((h.natAbs : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ))) / (Real.log (2 * u₁) * Real.log (2 * u₂)) := by
          have hs0 := sWeight_nonneg (2 * h.natAbs)
          have hs1 := sWeight_nonneg k₁
          have hs2 := sWeight_nonneg k₂
          gcongr
      _ = 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
            (sWeight k₁ / ((k₁ : ℝ) * Real.log (2 * u₁))) *
            (sWeight k₂ / ((k₂ : ℝ) * Real.log (2 * u₂))) := by
          field_simp [hlog1_pos.ne', hlog2_pos.ne', (by positivity : (k₁ : ℝ) ≠ 0), (by positivity : (k₂ : ℝ) ≠ 0)]

/-! ### Section 5: Bilinear Factorization Lemma for Label Families -/

/-- A single divisibility-and-roughness sieve label `(k, u, w)` representing the nonnegative
majorant `n ↦ w * 1_{k ∣ n ∧ IsRough u (n / k)}`. -/
structure SieveLabel where
  k : ℕ
  u : ℝ
  w : ℝ
  hk : 1 ≤ k
  hu : 1 ≤ u
  hw : 0 ≤ w

/-- The sieve mass `ℳ(ℒ) = ∑_{(k, u, w) ∈ ℒ} w * s(k) / (k * log(2 u))` of a finite label list. -/
noncomputable def labelMass (L : List SieveLabel) : ℝ :=
  (L.map fun ℓ => ℓ.w * sWeight ℓ.k / ((ℓ.k : ℝ) * Real.log (2 * ℓ.u))).sum

lemma labelMass_nil : labelMass [] = 0 := rfl

lemma labelMass_append (L₁ L₂ : List SieveLabel) :
    labelMass (L₁ ++ L₂) = labelMass L₁ + labelMass L₂ := by
  simp [labelMass, List.map_append, List.sum_append]

lemma labelMass_nonneg (L : List SieveLabel) : 0 ≤ labelMass L := by
  unfold labelMass
  refine List.sum_nonneg ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨ℓ, _, rfl⟩
  have hlog : 0 < Real.log (2 * ℓ.u) := Real.log_pos (by linarith [ℓ.hu])
  exact div_nonneg (mul_nonneg ℓ.hw (sWeight_nonneg ℓ.k)) (mul_nonneg (Nat.cast_nonneg ℓ.k) hlog.le)

/-- `L` majorizes a nonnegative function `W : ℕ → ℝ` on a finite set `S : Finset ℕ`. -/
def MajorizesOn (L : List SieveLabel) (W : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  ∀ n ∈ S, W n ≤ (L.map fun ℓ => if ℓ.k ∣ n ∧ IsRough ℓ.u (n / ℓ.k) then ℓ.w else 0).sum

lemma majorizesOn_append_add {L₁ L₂ : List SieveLabel} {W₁ W₂ : ℕ → ℝ} {S : Finset ℕ}
    (h₁ : MajorizesOn L₁ W₁ S) (h₂ : MajorizesOn L₂ W₂ S) :
    MajorizesOn (L₁ ++ L₂) (fun n => W₁ n + W₂ n) S := by
  intro n hn
  simp only [List.map_append, List.sum_append]
  exact add_le_add (h₁ n hn) (h₂ n hn)

/-- **Bilinear Factorization Lemma:**
Suppose `W₁, W₂ : ℕ → ℝ` are nonnegative weights on an interval `Icc N₁ N₂` and its shifted copy
`(n + h).toNat`, majorized by label families `L₁` and `L₂` whose moduli satisfy `k₁ ≤ K₁`, `k₂ ≤ K₂`
and roughness thresholds satisfy `u ≤ z`. Whenever `C_two_thr * K₁ * K₂ * (max z 2)^100 ≤ N₂ - N₁ + 1`,
`∑_{n ∈ Icc N₁ N₂} W₁(n) W₂((n + h).toNat) ≤ 128 |h| s(2|h|) (N₂ - N₁ + 1) * labelMass L₁ * labelMass L₂`. -/
theorem bilinear_label_bound :
    ∃ C_two_thr : ℝ, 2 ≤ C_two_thr ∧
      ∀ (h : ℤ), h ≠ 0 →
      ∀ (N₁ N₂ : ℕ) (K₁ K₂ z : ℝ) (W₁ W₂ : ℕ → ℝ) (L₁ L₂ : List SieveLabel),
        N₁ ≤ N₂ → 0 ≤ K₁ → 0 ≤ K₂ → 1 ≤ z →
        (∀ n ∈ Finset.Icc N₁ N₂, 0 < (n : ℤ) + h) →
        (∀ n ∈ Finset.Icc N₁ N₂, 0 ≤ W₁ n) →
        (∀ n ∈ Finset.Icc N₁ N₂, 0 ≤ W₂ ((n : ℤ) + h).toNat) →
        MajorizesOn L₁ W₁ (Finset.Icc N₁ N₂) →
        MajorizesOn L₂ W₂ ((Finset.Icc N₁ N₂).image (fun n : ℕ => ((n : ℤ) + h).toNat)) →
        (∀ ℓ ∈ L₁, (ℓ.k : ℝ) ≤ K₁ ∧ ℓ.u ≤ z) →
        (∀ ℓ ∈ L₂, (ℓ.k : ℝ) ≤ K₂ ∧ ℓ.u ≤ z) →
        C_two_thr * (K₁ * K₂) * (max z 2) ^ 100 ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) →
        ∑ n ∈ Finset.Icc N₁ N₂, W₁ n * W₂ ((n : ℤ) + h).toNat ≤
          128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
            labelMass L₁ * labelMass L₂ := by
  obtain ⟨C_two_thr, hC2, hTwo⟩ := two_form_rough_count_bound
  refine ⟨C_two_thr, hC2, fun h hh N₁ N₂ K₁ K₂ z W₁ W₂ L₁ L₂ hN12 hK1 hK2 hz hpos_shift hW1_nn hW2_nn hM1 hM2 hL1 hL2 hlen => ?_⟩
  let f₁ (ℓ : SieveLabel) (n : ℕ) : ℝ := if ℓ.k ∣ n ∧ IsRough ℓ.u (n / ℓ.k) then ℓ.w else 0
  let f₂ (ℓ : SieveLabel) (n : ℕ) : ℝ := if ℓ.k ∣ ((n : ℤ) + h).toNat ∧ IsRough ℓ.u (((n : ℤ) + h).toNat / ℓ.k) then ℓ.w else 0
  have hlist_mul_sum : ∀ {α : Type} (L : List α) (c : ℝ) (g : α → ℝ),
      (L.map fun x => c * g x).sum = c * (L.map g).sum := by
    intro α L c g
    induction L with
    | nil => simp
    | cons b s ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  have hlist_prod : ∀ {α β : Type} (L₁ : List α) (L₂ : List β) (g₁ : α → ℝ) (g₂ : β → ℝ),
      (L₁.map g₁).sum * (L₂.map g₂).sum =
      (L₁.map fun a => (L₂.map fun b => g₁ a * g₂ b).sum).sum := by
    intro α β L₁ L₂ g₁ g₂
    induction L₁ with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, ih, hlist_mul_sum]
  have hpt : ∀ n ∈ Finset.Icc N₁ N₂,
      W₁ n * W₂ ((n : ℤ) + h).toNat ≤
        (L₁.map fun ℓ₁ => (L₂.map fun ℓ₂ => f₁ ℓ₁ n * f₂ ℓ₂ n).sum).sum := by
    intro n hn
    have h1 := hM1 n hn
    have hmem2 : ((n : ℤ) + h).toNat ∈ (Finset.Icc N₁ N₂).image (fun m : ℕ => ((m : ℤ) + h).toNat) :=
      Finset.mem_image.mpr ⟨n, hn, rfl⟩
    have h2 := hM2 ((n : ℤ) + h).toNat hmem2
    have h1_nn : 0 ≤ (L₁.map fun ℓ => f₁ ℓ n).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨ℓ, _, rfl⟩
        dsimp only [f₁]; split_ifs <;> [exact ℓ.hw; exact le_rfl]
    have hprod_le : W₁ n * W₂ ((n : ℤ) + h).toNat ≤ (L₁.map fun ℓ => f₁ ℓ n).sum * (L₂.map fun ℓ => f₂ ℓ n).sum :=
      mul_le_mul h1 h2 (hW2_nn n hn) h1_nn
    exact hprod_le.trans_eq (hlist_prod L₁ L₂ (fun ℓ => f₁ ℓ n) (fun ℓ => f₂ ℓ n))
  -- Swap `∑ n ∈ Icc N₁ N₂` inside the list sums!
  have hswap_list : ∀ (L : List SieveLabel) (g : SieveLabel → ℕ → ℝ),
      ∑ n ∈ Finset.Icc N₁ N₂, (L.map fun ℓ => g ℓ n).sum =
      (L.map fun ℓ => ∑ n ∈ Finset.Icc N₁ N₂, g ℓ n).sum := by
    intro L g
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hpair_bound : ∀ ℓ₁ ∈ L₁, ∀ ℓ₂ ∈ L₂,
      ∑ n ∈ Finset.Icc N₁ N₂, f₁ ℓ₁ n * f₂ ℓ₂ n ≤
        128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
          (ℓ₁.w * sWeight ℓ₁.k / ((ℓ₁.k : ℝ) * Real.log (2 * ℓ₁.u))) *
          (ℓ₂.w * sWeight ℓ₂.k / ((ℓ₂.k : ℝ) * Real.log (2 * ℓ₂.u))) := by
    intro ℓ₁ h1 ℓ₂ h2
    have hcond_eq : ∑ n ∈ Finset.Icc N₁ N₂, f₁ ℓ₁ n * f₂ ℓ₂ n =
        ℓ₁.w * ℓ₂.w * (((Finset.Icc N₁ N₂).filter (fun n =>
          ℓ₁.k ∣ n ∧ IsRough ℓ₁.u (n / ℓ₁.k) ∧
          ℓ₂.k ∣ ((n : ℤ) + h).toNat ∧ IsRough ℓ₂.u (((n : ℤ) + h).toNat / ℓ₂.k))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [f₁, f₂]
      by_cases c1 : ℓ₁.k ∣ n ∧ IsRough ℓ₁.u (n / ℓ₁.k) <;>
        by_cases c2 : ℓ₂.k ∣ ((n : ℤ) + h).toNat ∧ IsRough ℓ₂.u (((n : ℤ) + h).toNat / ℓ₂.k)
      · simp only [c1, c2, and_self, ↓reduceIte, Nat.cast_one, mul_one]
      · simp only [c1, c2, and_true, and_false, ↓reduceIte, mul_zero, Nat.cast_zero]
      · have hnot : ¬ (ℓ₁.k ∣ n ∧ IsRough ℓ₁.u (n / ℓ₁.k) ∧
            ℓ₂.k ∣ ((n : ℤ) + h).toNat ∧ IsRough ℓ₂.u (((n : ℤ) + h).toNat / ℓ₂.k)) := fun hc => c1 ⟨hc.1, hc.2.1⟩
        rw [ite_eq_right c1, ite_eq_right hnot]; norm_num
      · have hnot : ¬ (ℓ₁.k ∣ n ∧ IsRough ℓ₁.u (n / ℓ₁.k) ∧
            ℓ₂.k ∣ ((n : ℤ) + h).toNat ∧ IsRough ℓ₂.u (((n : ℤ) + h).toNat / ℓ₂.k)) := fun hc => c1 ⟨hc.1, hc.2.1⟩
        rw [ite_eq_right c1, ite_eq_right hnot]; norm_num
    rw [hcond_eq]
    have hlen' : C_two_thr * ((ℓ₁.k : ℝ) * (ℓ₂.k : ℝ)) * (max (max ℓ₁.u ℓ₂.u) 2) ^ 100 ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) := by
      have hk1_le := (hL1 ℓ₁ h1).1
      have hk2_le := (hL2 ℓ₂ h2).1
      have hu_le : max (max ℓ₁.u ℓ₂.u) 2 ≤ max z 2 :=
        max_le (max_le ((hL1 ℓ₁ h1).2.trans (le_max_left z 2)) ((hL2 ℓ₂ h2).2.trans (le_max_left z 2))) (le_max_right z 2)
      calc C_two_thr * ((ℓ₁.k : ℝ) * (ℓ₂.k : ℝ)) * (max (max ℓ₁.u ℓ₂.u) 2) ^ 100
          ≤ C_two_thr * (K₁ * K₂) * (max z 2) ^ 100 := by gcongr
        _ ≤ ((N₂ - N₁ + 1 : ℕ) : ℝ) := hlen
    have htwo_app := hTwo h hh N₁ N₂ ℓ₁.k ℓ₂.k ℓ₁.u ℓ₂.u hN12 ℓ₁.hk ℓ₂.hk ℓ₁.hu ℓ₂.hu hpos_shift hlen'
    calc ℓ₁.w * ℓ₂.w * (((Finset.Icc N₁ N₂).filter _).card : ℝ)
        ≤ ℓ₁.w * ℓ₂.w * (128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
            (sWeight ℓ₁.k / ((ℓ₁.k : ℝ) * Real.log (2 * ℓ₁.u))) *
            (sWeight ℓ₂.k / ((ℓ₂.k : ℝ) * Real.log (2 * ℓ₂.u)))) :=
          mul_le_mul_of_nonneg_left htwo_app (mul_nonneg ℓ₁.hw ℓ₂.hw)
      _ = 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
            (ℓ₁.w * sWeight ℓ₁.k / ((ℓ₁.k : ℝ) * Real.log (2 * ℓ₁.u))) *
            (ℓ₂.w * sWeight ℓ₂.k / ((ℓ₂.k : ℝ) * Real.log (2 * ℓ₂.u))) := by ring
  -- Helper: pointwise `≤` on mapped list sums!
  have hlist_le : ∀ {α : Type} (L : List α) (g₁ g₂ : α → ℝ), (∀ x ∈ L, g₁ x ≤ g₂ x) →
      (L.map g₁).sum ≤ (L.map g₂).sum := by
    intro α L g₁ g₂ hle
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hle a (List.mem_cons_self ..)) (ih fun x hx => hle x (List.mem_cons_of_mem a hx))
  have hlist_factor : ∀ (c : ℝ) (L₁ L₂ : List SieveLabel) (m₁ m₂ : SieveLabel → ℝ),
      (L₁.map fun ℓ₁ => (L₂.map fun ℓ₂ => c * m₁ ℓ₁ * m₂ ℓ₂).sum).sum =
      c * (L₁.map m₁).sum * (L₂.map m₂).sum := by
    intro c L₁ L₂ m₁ m₂
    calc (L₁.map fun ℓ₁ => (L₂.map fun ℓ₂ => c * m₁ ℓ₁ * m₂ ℓ₂).sum).sum
        = (L₁.map fun ℓ₁ => c * m₁ ℓ₁).sum * (L₂.map m₂).sum :=
          (hlist_prod L₁ L₂ (fun ℓ₁ => c * m₁ ℓ₁) m₂).symm
      _ = c * (L₁.map m₁).sum * (L₂.map m₂).sum := by rw [hlist_mul_sum]
  calc ∑ n ∈ Finset.Icc N₁ N₂, W₁ n * W₂ ((n : ℤ) + h).toNat
      ≤ ∑ n ∈ Finset.Icc N₁ N₂, (L₁.map fun ℓ₁ => (L₂.map fun ℓ₂ => f₁ ℓ₁ n * f₂ ℓ₂ n).sum).sum :=
        Finset.sum_le_sum hpt
    _ = (L₁.map fun ℓ₁ => (L₂.map fun ℓ₂ => ∑ n ∈ Finset.Icc N₁ N₂, f₁ ℓ₁ n * f₂ ℓ₂ n).sum).sum := by
        rw [hswap_list L₁ (fun ℓ₁ n => (L₂.map fun ℓ₂ => f₁ ℓ₁ n * f₂ ℓ₂ n).sum)]
        congr 1; refine List.map_congr_left fun ℓ₁ _ => hswap_list L₂ (fun ℓ₂ n => f₁ ℓ₁ n * f₂ ℓ₂ n)
    _ ≤ (L₁.map fun ℓ₁ => (L₂.map fun ℓ₂ =>
          128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
            (ℓ₁.w * sWeight ℓ₁.k / ((ℓ₁.k : ℝ) * Real.log (2 * ℓ₁.u))) *
            (ℓ₂.w * sWeight ℓ₂.k / ((ℓ₂.k : ℝ) * Real.log (2 * ℓ₂.u)))).sum).sum :=
        hlist_le L₁ _ _ fun ℓ₁ h1 => hlist_le L₂ _ _ fun ℓ₂ h2 => hpair_bound ℓ₁ h1 ℓ₂ h2
    _ = 128 * (h.natAbs : ℝ) * sWeight (2 * h.natAbs) * ((N₂ - N₁ + 1 : ℕ) : ℝ) *
          labelMass L₁ * labelMass L₂ := by
        rw [hlist_factor]
        rfl

end TruncatedMangoldtHolder
