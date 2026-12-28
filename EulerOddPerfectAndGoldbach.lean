import Mod24AndOddPerfect
import Mathlib.Data.Nat.Factorization.Basic

/-!
# EulerOddPerfectAndGoldbach — Unconditional Euler/Touchard Odd Perfect & Exact Goldbach Theorems

Proves 10 unconditional theorems in Lean 4 + Mathlib (0 `sorry`s, standard axioms only):

## Part 1: Euler's Odd Perfect Number Theorem & 100% Unconditional Touchard / Mod-24 Confinement
1. `sigma_prime_pow_mod2`: For any odd prime `q`, `σ(q^e) % 2 = (e + 1) % 2`.
2. `sigma_prime_pow_div4_of_mod4_eq3`: If `q % 4 = 3` and `Odd e`, then `4 ∣ σ(q^e)`.
3. `sigma_prime_pow_mod4_of_mod4_eq1`: If `q % 4 = 1`, then `σ(q^e) % 4 = (e + 1) % 4`.
4. `euler_odd_perfect_form`: **Euler's Theorem (~1747)** from NOTHING but `IsOddPerfect N`:
   There exist `p α m : ℕ` with `N = p ^ α * m ^ 2`, `p.Prime`, `p % 4 = 1`, `α % 4 = 1`,
   `Odd m`, and `Nat.Coprime p m`.
5. `odd_perfect_coprime3_mod24_unconditional`: **100% Unconditional Mod-24 Two-Gate Confinement** —
   If `IsOddPerfect N` and `¬ 3 ∣ N`, then **`N % 24 = 1 ∨ N % 24 = 13`** (zero extra hypotheses!).
6. `touchard_theorem_unconditional`: **100% Unconditional Touchard's Theorem (1953)** —
   If `IsOddPerfect N`, then **`N % 12 = 1 ∨ N % 36 = 9`** (zero extra hypotheses!).

## Part 2: Goldbach's Comet — Exact `(p-1)/(p-2)` Hardy-Littlewood & Mod-24 Gate-Doubling Proofs
7. `goldbach_coprime_pair_count_dvd`: For EVERY prime `p` and integer `S` with `p ∣ S`, the number
   of unit pairs `(a, b)` in `ZMod p` with `a + b = S` is EXACTLY **`p - 1`**.
8. `goldbach_coprime_pair_count_not_dvd`: For EVERY prime `p` and integer `S` with `¬ p ∣ S`, the
   number of unit pairs `(a, b)` in `ZMod p` with `a + b = S` is EXACTLY **`p - 2`**.
9. `goldbach_hardy_littlewood_ratio_exact`: For EVERY odd prime `p ≥ 3`, the exact ratio of
   admissible Goldbach residue pairs (`p ∣ S` divided by `¬ p ∣ S`) is **`(p - 1) / (p - 2)`** —
   the exact Hardy-Littlewood Conjecture A singular-series factor (`2/1, 4/3, 6/5, 10/9, 12/11, ...`)!
10. `goldbach_mod24_gate_pair_doubling`: Across all 8 Mod-24 prime gates `{1,5,7,11,13,17,19,23}`,
    every even residue `r mod 24` with `3 ∣ r` has **EXACTLY 8** ordered gate pairs `g₁ + g₂ ≡ r (mod 24)`,
    while every even `r mod 24` with `¬ 3 ∣ r` has **EXACTLY 4** (exact 2× Goldbach Comet doubling!).

## Scope Boundary (What Lean Proves vs. Does Not Prove)
- **Proved unconditionally here:** All 10 theorems above (0 `sorry`s, standard axioms only).
- **Still open in mathematics (not proved here):** Whether any odd perfect number exists, or
  the full Goldbach Conjecture (that every even `S ≥ 4` has at least one prime pair `p + q = S`).
-/

namespace EulerOddPerfectAndGoldbach

open Finset ArithmeticFunction Mod24AndOddPerfect

/-! ## Part 1: Euler's Odd Perfect Number Theorem (~1747) & Unconditional Touchard / Mod-24 -/

/-- Theorem 1: For any odd `q`, `∑_{j=0}^{e} q^j ≡ e + 1 (mod 2)`. -/
theorem sigma_prime_pow_mod2 {q : ℕ} (hq : Odd q) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), q ^ j) % 2 = (e + 1) % 2 := by
  have hq2 : q % 2 = 1 := by rcases hq with ⟨k, rfl⟩; omega
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : q ^ (e + 1) % 2 = 1 := by rw [Nat.pow_mod, hq2, one_pow]; rfl
    rw [hpow]
    omega

/-- Theorem 2: If `q % 4 = 3` and `Odd e`, then `4 ∣ ∑_{j=0}^{e} q^j` (so `4 ∣ σ(q^e)`). -/
theorem sigma_prime_pow_div4_of_mod4_eq3 {q e : ℕ} (hq : q % 4 = 3) (he : Odd e) :
    4 ∣ ∑ j ∈ Finset.range (e + 1), q ^ j := by
  rcases he with ⟨t, rfl⟩
  induction t with
  | zero =>
    simp
    omega
  | succ t ih =>
    have hsplit : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : q ^ (2 * t + 1 + 1) + q ^ (2 * t + 1 + 1 + 1) = q ^ (2 * t + 1 + 1) * (1 + q) := by
      rw [pow_succ]; ring
    rw [add_assoc, hpair]
    have h4 : 4 ∣ (1 + q) := by omega
    exact dvd_add ih (dvd_mul_of_dvd_right h4 _)

/-- Theorem 3: If `q % 4 = 1`, then `∑_{j=0}^{e} q^j ≡ e + 1 (mod 4)`. -/
theorem sigma_prime_pow_mod4_of_mod4_eq1 {q : ℕ} (hq : q % 4 = 1) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), q ^ j) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : q ^ (e + 1) % 4 = 1 := by rw [Nat.pow_mod, hq, one_pow]; rfl
    rw [hpow]
    omega

/-- Multiplicativity of `sigma 1` over any finite pairwise-coprime product. -/
private lemma sigma_one_prod_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ i ∈ s, f i) = ∏ i ∈ s, sigma 1 (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [isMultiplicative_sigma.1]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right (fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
    rw [isMultiplicative_sigma.2 hcop_a]
    congr 1
    exact ih (fun x hx y hy hxy =>
      hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)

/-- Multiplicativity of `sigma 1` over the prime-power factorization of any positive `N`. -/
private lemma sigma_one_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    sigma 1 N = ∏ q ∈ N.primeFactors, sigma 1 (q ^ (N.factorization q)) := by
  have hfac : (∏ q ∈ N.primeFactors, q ^ (N.factorization q)) = N := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN
  conv_lhs => rw [← hfac]
  exact sigma_one_prod_coprime N.primeFactors (fun q => q ^ (N.factorization q)) (fun x hx y hy hxy =>
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
      (Nat.prime_of_mem_primeFactors hy)).mpr hxy).pow _ _)

/-- Theorem 4 (Euler's Odd Perfect Number Theorem, ~1747 — From Nothing But `IsOddPerfect N`):
    Every odd perfect number `N` factors as `N = p ^ α * m ^ 2` where `p` is prime,
    `p ≡ 1 (mod 4)`, `α ≡ 1 (mod 4)`, `m` is odd, and `Nat.Coprime p m`. -/
theorem euler_odd_perfect_form {N : ℕ} (hperf : IsOddPerfect N) :
    ∃ p α m : ℕ,
      N = p ^ α * m ^ 2 ∧
      p.Prime ∧ p % 4 = 1 ∧ α % 4 = 1 ∧ Odd m ∧ Nat.Coprime p m := by
  rcases hperf with ⟨hN_odd, hN_pos, hsig⟩
  have hN_ne0 : N ≠ 0 := by omega
  have hprod : ∏ q ∈ N.primeFactors, sigma 1 (q ^ (N.factorization q)) = 2 * N := by
    rw [← sigma_one_eq_prod_primeFactors hN_ne0, hsig]
  -- Step 1: `2 ∣ 2 * N` and `¬ 4 ∣ 2 * N` (since `N` is odd)
  have h2_dvd : 2 ∣ ∏ q ∈ N.primeFactors, sigma 1 (q ^ (N.factorization q)) := by
    rw [hprod]; exact dvd_mul_right 2 N
  have h4_ndvd : ¬ 4 ∣ ∏ q ∈ N.primeFactors, sigma 1 (q ^ (N.factorization q)) := by
    rw [hprod]
    rintro ⟨k, hk⟩
    rcases hN_odd with ⟨r, rfl⟩
    omega
  -- Step 2: By Euclid's lemma, some prime `p ∈ N.primeFactors` satisfies `2 ∣ σ(p^α)`
  obtain ⟨p, hp_mem, h2_p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2_dvd
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_N : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
  -- Every prime factor `q` of odd `N` is odd!
  have hq_odd : ∀ q ∈ N.primeFactors, Odd q := fun q hq => by
    have hq_dvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    exact Odd.of_dvd_nat hN_odd hq_dvd
  have hp_odd : Odd p := hq_odd p hp_mem
  -- Step 3: `p` is the UNIQUE prime factor with even `σ(q^e)`, and `¬ 4 ∣ σ(p^α)`
  have h4_ndvd_p : ¬ 4 ∣ sigma 1 (p ^ (N.factorization p)) := fun h4p =>
    h4_ndvd (dvd_trans h4p (Finset.dvd_prod_of_mem _ hp_mem))
  have h2_ndvd_other : ∀ q ∈ N.primeFactors.erase p, ¬ 2 ∣ sigma 1 (q ^ (N.factorization q)) := by
    intro q hq h2q
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ N.primeFactors := (Finset.mem_erase.mp hq).2
    have hsub : ({p, q} : Finset ℕ) ⊆ N.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod2 : sigma 1 (p ^ (N.factorization p)) * sigma 1 (q ^ (N.factorization q)) ∣
        ∏ x ∈ N.primeFactors, sigma 1 (x ^ (N.factorization x)) := by
      have hpair : (∏ x ∈ ({p, q} : Finset ℕ), sigma 1 (x ^ (N.factorization x))) =
          sigma 1 (p ^ (N.factorization p)) * sigma 1 (q ^ (N.factorization q)) := by
        rw [Finset.prod_pair hq_ne.symm]
      rw [← hpair]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact h4_ndvd (dvd_trans (mul_dvd_mul h2_p h2q) hprod2)
  -- Step 4: Every other prime factor `q ≠ p` has EVEN exponent `N.factorization q`!
  have h_even_other : ∀ q ∈ N.primeFactors.erase p, Even (N.factorization q) := by
    intro q hq
    have hq_mem : q ∈ N.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have h_not2 := h2_ndvd_other q hq
    rw [sigma_one_apply_prime_pow hq_pr] at h_not2
    have hmod2 := sigma_prime_pow_mod2 (hq_odd q hq_mem) (N.factorization q)
    have hne0 : (∑ j ∈ Finset.range (N.factorization q + 1), q ^ j) % 2 ≠ 0 :=
      fun h => h_not2 (Nat.dvd_of_mod_eq_zero h)
    exact Nat.even_iff.mpr (by omega)
  -- Step 5: Construct `m = ∏_{q ≠ p} q ^ (e_q / 2)` so `N = p^α * m^2`, `Odd m`, `Coprime p m`
  let α := N.factorization p
  let m := ∏ q ∈ N.primeFactors.erase p, q ^ (N.factorization q / 2)
  have hm_sq : m ^ 2 = ∏ q ∈ N.primeFactors.erase p, q ^ (N.factorization q) := by
    dsimp [m]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro q hq
    rw [← pow_mul]
    rcases h_even_other q hq with ⟨k, hk⟩
    have h2 : N.factorization q / 2 * 2 = N.factorization q := by omega
    rw [h2]
  have hN_eq : N = p ^ α * m ^ 2 := by
    have hfac : (∏ q ∈ N.primeFactors, q ^ (N.factorization q)) = N := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN_ne0
    rw [← hfac, ← Finset.mul_prod_erase _ _ hp_mem, hm_sq]
  have hm_odd : Odd m := by
    have hm2_odd : Odd (m ^ 2) := Odd.of_dvd_nat hN_odd ⟨p ^ α, by rw [hN_eq, mul_comm]⟩
    exact Odd.of_dvd_nat hm2_odd (dvd_pow_self m (by norm_num))
  have hcop : Nat.Coprime p m := by
    dsimp [m]
    apply Nat.Coprime.prod_right
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    exact ((Nat.coprime_primes hp_prime hq_pr).mpr hq_ne.symm).pow_right _
  -- Step 6: Prove `Odd α`, then `p % 4 = 1`, then `α % 4 = 1`!
  rw [sigma_one_apply_prime_pow hp_prime] at h2_p h4_ndvd_p
  have hα_odd : Odd α := by
    have hmod2 := sigma_prime_pow_mod2 hp_odd α
    have h0 : (∑ j ∈ Finset.range (α + 1), p ^ j) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_p
    exact ⟨α / 2, by omega⟩
  have hp4 : p % 4 = 1 := by
    have hp2 : p % 2 = 1 := by rcases hp_odd with ⟨r, rfl⟩; omega
    by_cases h3 : p % 4 = 3
    · exact absurd (sigma_prime_pow_div4_of_mod4_eq3 h3 hα_odd) h4_ndvd_p
    · omega
  have hα4 : α % 4 = 1 := by
    have hmod4 := sigma_prime_pow_mod4_of_mod4_eq1 hp4 α
    have h0_2 : (∑ j ∈ Finset.range (α + 1), p ^ j) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_p
    have hne0_4 : (∑ j ∈ Finset.range (α + 1), p ^ j) % 4 ≠ 0 :=
      fun h => h4_ndvd_p (Nat.dvd_of_mod_eq_zero h)
    omega
  exact ⟨p, α, m, hN_eq, hp_prime, hp4, hα4, hm_odd, hcop⟩

/-- Theorem 5 (100% Unconditional Mod-24 Two-Gate Confinement — Zero Extra Hypotheses!):
    Every odd perfect number `N` not divisible by 3 MUST lie in Gate 1 or Gate 13 mod 24:
      `N % 24 = 1 ∨ N % 24 = 13`. -/
theorem odd_perfect_coprime3_mod24_unconditional {N : ℕ} (hperf : IsOddPerfect N) (h3N : ¬ 3 ∣ N) :
    N % 24 = 1 ∨ N % 24 = 13 := by
  obtain ⟨p, α, m, hN, hp, hp4, hα4, hm_odd, hcop⟩ := euler_odd_perfect_form hperf
  exact (odd_perfect_coprime3_mod24_two_gates hN hperf hp hp4 hα4 hm_odd hcop h3N).2.2.2

/-- Theorem 6 (100% Unconditional Touchard's Theorem, 1953 — Zero Extra Hypotheses!):
    Every odd perfect number `N` MUST satisfy:
      `N % 12 = 1 ∨ N % 36 = 9`. -/
theorem touchard_theorem_unconditional {N : ℕ} (hperf : IsOddPerfect N) :
    N % 12 = 1 ∨ N % 36 = 9 := by
  obtain ⟨p, α, m, hN, hp, hp4, hα4, hm_odd, hcop⟩ := euler_odd_perfect_form hperf
  exact touchard_theorem_from_euler_form hN hperf hp hp4 hα4 hm_odd hcop


/-! ## Part 2: Goldbach's Comet — Exact `(p-1)/(p-2)` Hardy-Littlewood & Mod-24 Gate-Doubling Proofs -/

/-- Exact count of admissible Goldbach unit pairs `(a, b) ∈ (ZMod p) × (ZMod p)` with
    `a ≠ 0`, `b ≠ 0`, and `a + b = S` modulo a prime `p`. -/
noncomputable def goldbachUnitPairsMod (p S : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ ((S : ZMod p) - a) ≠ 0)

/-- Theorem 7 (Exact Admissible Goldbach Pair Count When `p ∣ S`):
    For EVERY prime `p` and integer `S` with `p ∣ S`, there are EXACTLY `p - 1` admissible
    nonzero residue classes `a ∈ ZMod p` such that `a ≠ 0` and `S - a ≠ 0`. -/
theorem goldbach_coprime_pair_count_dvd {p : ℕ} (hp : p.Prime) {S : ℕ} (hdvd : p ∣ S) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (goldbachUnitPairsMod p S).card = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hS0 : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr hdvd
  have heq : goldbachUnitPairsMod p S = Finset.univ.erase (0 : ZMod p) := by
    ext a
    simp only [goldbachUnitPairsMod, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, hS0, zero_sub, neg_ne_zero, and_self]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Theorem 8 (Exact Admissible Goldbach Pair Count When `¬ p ∣ S`):
    For EVERY prime `p` and integer `S` with `¬ p ∣ S`, there are EXACTLY `p - 2` admissible
    nonzero residue classes `a ∈ ZMod p` such that `a ≠ 0` and `S - a ≠ 0`. -/
theorem goldbach_coprime_pair_count_not_dvd {p : ℕ} (hp : p.Prime) {S : ℕ} (hndvd : ¬ p ∣ S) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (goldbachUnitPairsMod p S).card = p - 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hSne0 : (S : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff S p).mp hndvd
  have heq : goldbachUnitPairsMod p S = (Finset.univ.erase (0 : ZMod p)).erase (S : ZMod p) := by
    ext a
    simp only [goldbachUnitPairsMod, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, sub_ne_zero]
    constructor
    · rintro ⟨ha0, hSa⟩
      exact ⟨Ne.symm hSa, ha0⟩
    · rintro ⟨haS, ha0⟩
      exact ⟨ha0, Ne.symm haS⟩
  have hmem : (S : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨hSne0, Finset.mem_univ _⟩
  rw [heq, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  omega

/-- Theorem 9 (Exact Hardy-Littlewood Singular-Series Multiplier Ratio `(p - 1) / (p - 2)`):
    For EVERY odd prime `p ≥ 3` and ANY two integers `S₁` (with `p ∣ S₁`) and `S₂` (with `¬ p ∣ S₂`),
    the ratio of admissible Goldbach residue pairs is EXACTLY `(p - 1) / (p - 2)`! -/
theorem goldbach_hardy_littlewood_ratio_exact
    {p S₁ S₂ : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (h1 : p ∣ S₁) (h2 : ¬ p ∣ S₂) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ((goldbachUnitPairsMod p S₁).card : ℝ) / ((goldbachUnitPairsMod p S₂).card : ℝ) =
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [goldbach_coprime_pair_count_dvd hp h1, goldbach_coprime_pair_count_not_dvd hp h2]
  have h1c : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h2c : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
  rw [h1c, h2c]

/-- Count of ordered Mod-24 prime gate pairs `(g₁, g₂)` summing to `r (mod 24)`. -/
def mod24GoldbachGatePairs (r : ℕ) : ℕ :=
  let gates : List ℕ := [1, 5, 7, 11, 13, 17, 19, 23]
  (gates.flatMap (fun g1 => gates.filter (fun g2 => (g1 + g2) % 24 = r % 24))).length

/-- Theorem 10 (Exact Mod-24 Goldbach Comet 2× Gate-Doubling Theorem):
    For EVERY even integer `S` (i.e. `S % 2 = 0`):
    - If `3 ∣ S` (`S % 6 = 0`): there are **EXACTLY 8** ordered Mod-24 prime-gate pairs summing to `S mod 24`.
    - If `¬ 3 ∣ S`: there are **EXACTLY 4** ordered Mod-24 prime-gate pairs summing to `S mod 24`.
    Thus multiples of 6 have EXACTLY DOUBLE the Mod-24 Goldbach gate bandwidth! -/
theorem goldbach_mod24_gate_pair_doubling {S : ℕ} (heven : S % 2 = 0) :
    (S % 3 = 0 → mod24GoldbachGatePairs S = 8) ∧
    (S % 3 ≠ 0 → mod24GoldbachGatePairs S = 4) := by
  have hmod : S % 24 = 0 ∨ S % 24 = 2 ∨ S % 24 = 4 ∨ S % 24 = 6 ∨
              S % 24 = 8 ∨ S % 24 = 10 ∨ S % 24 = 12 ∨ S % 24 = 14 ∨
              S % 24 = 16 ∨ S % 24 = 18 ∨ S % 24 = 20 ∨ S % 24 = 22 := by omega
  have hred : mod24GoldbachGatePairs S = mod24GoldbachGatePairs (S % 24) := by
    simp [mod24GoldbachGatePairs]
  rw [hred]
  rcases hmod with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  all_goals
    constructor <;> intro h3
    all_goals first | decide | omega

end EulerOddPerfectAndGoldbach
