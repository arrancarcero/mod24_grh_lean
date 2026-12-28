import Mod24PureMath
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Mod24AndOddPerfect — Closing the 18480 → 24 Bridge & Mod-24 Odd Perfect Number Theorems

Proves 10 unconditional theorems in Lean 4 + Mathlib (0 `sorry`s, standard axioms only),
combining:

## Part 1: Closing the `18480 → 24` Sub-Lane Bridge & Mod-24 Chebyshev Square Bias
1. `mod24_to_18480_totient_ratio`: `Nat.totient 24 = 8`, `Nat.totient 18480 = 3840`, and
   `Nat.totient 18480 = 480 * Nat.totient 24` (Gate 1 mod 24 splits into 480 coprime sub-lanes mod 18480).
2. `gate1_mod24_iff_exists_sublane_18480`: Exact partition — `ν % 24 = 1` iff `ν % 18480 = 1 + 24 * k`
   for some `k < 770`.
3. `lambdaClass_18480_le_24`: Pointwise domination `lambdaClass 9239 18480 ν ≤ lambdaClass 9239 24 ν`.
4. `lambdaSum_18480_le_24`: For every `y ≥ 0` and `r`, `lambdaSum 9239 18480 r y ≤ lambdaSum 9239 24 r y`.
5. `mod24_chebyshev_square_handicap`: For every prime `p ≥ 5` and every non-Gate-1 open residue
   `a ∈ {5, 7, 11, 13, 17, 19, 23}`, `p ^ 2 % 24 = 1` and `p ^ 2 % 24 ≠ a` (the exact algebraic
   engine of the 7-to-1 Mod-24 Chebyshev prime-race bias).

## Part 2: Odd Perfect Numbers Meet Mod-24 (Including Touchard's Theorem!)
6. `six_and_twenty_eight_are_perfect`: Concrete check that `σ(6) = 12` and `σ(28) = 56`.
7. `no_odd_prime_power_perfect`: No odd prime power `p ^ k` (`p` odd prime, `k ≥ 1`) is perfect.
8. `sigma_prime_pow_div_by_three_of_mod3_eq_two`: If `p % 3 = 2` and `Odd α`, then
   `3 ∣ ∑ j ∈ Finset.range (α + 1), p ^ j` (so `3 ∣ σ(p^α)`).
9. `odd_perfect_coprime3_mod24_two_gates`: Any Euler-form odd perfect number `N = p^α * m^2`
   (`p` prime, `p % 4 = 1`, `α % 4 = 1`, `Odd m`, `Nat.Coprime p m`) with `¬ 3 ∣ N` MUST satisfy:
   - `p % 12 = 1` (splits on BOTH the Gaussian i-circle and Eisenstein lattice),
   - `m ^ 2 % 24 = 1` and `p ^ α % 24 = p % 24`,
   - **`N % 24 = 1 ∨ N % 24 = 13`** (6 of the 8 Mod-24 prime gates are completely impossible!).
10. `touchard_theorem_from_euler_form`: Any Euler-form odd perfect number `N = p^α * m^2`
    satisfies **`N % 12 = 1 ∨ N % 36 = 9`** (Touchard's 1953 theorem!).

## Scope Boundary (What Lean Proves vs. Does Not Prove)
- **Proved unconditionally here:** All 10 theorems above (0 `sorry`s, standard axioms only).
- **Still open in mathematics (not proved here):** Whether any odd perfect number exists at all,
  or upgrading the `18480` one-sided `primeError` bound to a direct `N₀ = 24` two-sided bound
  without passing through `lsernau/grh-lean`'s `18480 ∣ N₀` level condition.
-/

namespace Mod24AndOddPerfect

open Finset Real ArithmeticFunction DirichletCharacter vonMangoldt Mod24PureMath

/-! ## Part 1: Closing the `18480 → 24` Sub-Lane Bridge & Mod-24 Chebyshev Bias -/

/-- Theorem 1: Exact totient decomposition between modulus 24 and modulus 18480 = 24 * 770. -/
theorem mod24_to_18480_totient_ratio :
    Nat.totient 24 = 8 ∧
    Nat.totient 18480 = 3840 ∧
    Nat.totient 18480 = 480 * Nat.totient 24 := by
  have h24 : Nat.totient 24 = 8 := by decide
  have h16 : Nat.totient (2 ^ 4) = 8 := by
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have h3 : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have h5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)
  have h7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num)
  have h11 : Nat.totient 11 = 10 := Nat.totient_prime (by norm_num)
  have h18480 : Nat.totient 18480 = 3840 := by
    have heq : (18480 : ℕ) = 2 ^ 4 * (3 * (5 * (7 * 11))) := by norm_num
    rw [heq,
        Nat.totient_mul (by decide : Nat.Coprime (2 ^ 4) (3 * (5 * (7 * 11)))),
        Nat.totient_mul (by decide : Nat.Coprime 3 (5 * (7 * 11))),
        Nat.totient_mul (by decide : Nat.Coprime 5 (7 * 11)),
        Nat.totient_mul (by decide : Nat.Coprime 7 11),
        h16, h3, h5, h7, h11]
  exact ⟨h24, h18480, by omega⟩

/-- Theorem 2: Exact sub-lane partition of Gate 1 mod 24 into the 770 lanes `1 + 24*k (mod 18480)`. -/
theorem gate1_mod24_iff_exists_sublane_18480 (ν : ℕ) :
    ν % 24 = 1 ↔ ∃ k < 770, ν % 18480 = 1 + 24 * k := by
  constructor
  · intro h
    refine ⟨(ν % 18480) / 24, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hk, h⟩
    omega

/-- Theorem 3: Pointwise domination of the `18480` Gate-1 prime weight by the `24` Gate-1 weight. -/
theorem lambdaClass_18480_le_24 (ν : ℕ) :
    lambdaClass 9239 18480 ν ≤ lambdaClass 9239 24 ν := by
  by_cases h18 : (ν : ZMod 18480) = 1
  · have hmod18 : ν % 18480 = 1 := by
      have h1 := congrArg ZMod.val h18
      rw [ZMod.val_natCast] at h1
      have hv1 : (1 : ZMod 18480).val = 1 := rfl
      rw [hv1] at h1
      exact h1
    have hmod24 : ν % 24 = 1 := gate1_mod18480_implies_gate1_mod24 hmod18
    have h24 : (ν : ZMod 24) = 1 := by
      rw [← ZMod.natCast_mod ν 24, hmod24]
      rfl
    simp [lambdaClass, h18, h24]
  · have hzero : lambdaClass 9239 18480 ν = 0 := by
      simp [lambdaClass, h18]
    rw [hzero]
    exact (lambdaClass_nonneg_and_abs_le 9239 24 ν).1

/-- Theorem 4: For every `y ≥ 0` and exponent `r`, the `18480` Gate-1 weighted prime sum is an
    exact non-negative sub-slice bounded above by the full `24` Gate-1 weighted prime sum. -/
theorem lambdaSum_18480_le_24 (r : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    lambdaSum 9239 18480 r y ≤ lambdaSum 9239 24 r y := by
  unfold lambdaSum
  apply div_le_div_of_nonneg_right _ (pow_nonneg hy r)
  apply Finset.sum_le_sum
  intro k hk
  have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : lambdaClass 9239 18480 k / (k : ℝ) ≤ lambdaClass 9239 24 k / (k : ℝ) :=
    div_le_div_of_nonneg_right (lambdaClass_18480_le_24 k) hk_pos
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hk_pos r)

/-- Theorem 5 (Algebraic Engine of the 7-to-1 Mod-24 Chebyshev Prime-Race Bias):
    Every prime `p ≥ 5` sends `p²` exclusively into Gate 1 (`1 mod 24`), contributing `0`
    squares to every other open Mod-24 gate `a ∈ {5, 7, 11, 13, 17, 19, 23}`. -/
theorem mod24_chebyshev_square_handicap {p a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    p ^ 2 % 24 = 1 ∧ p ^ 2 % 24 ≠ a := by
  have h1 : p ^ 2 % 24 = 1 := prime_sq_mod24_eq_one hp h5
  refine ⟨h1, ?_⟩
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## Part 2: Odd Perfect Numbers Meet Mod-24 & Touchard's Theorem -/

/-- Classical definition: `n` is an odd perfect number iff `n` is odd, positive, and `σ(n) = 2n`. -/
def IsOddPerfect (n : ℕ) : Prop :=
  Odd n ∧ 0 < n ∧ sigma 1 n = 2 * n

/-- Theorem 6: Concrete check that the first two even perfect numbers `6` and `28` satisfy `σ(n) = 2n`. -/
theorem six_and_twenty_eight_are_perfect :
    (∑ d ∈ (6 : ℕ).divisors, d) = 2 * 6 ∧ (∑ d ∈ (28 : ℕ).divisors, d) = 2 * 28 := by
  decide

/-- Elementary geometric-series identity: `(p - 1) * ∑_{j=0}^{k} p^j = p^(k+1) - 1`. -/
private lemma mul_geom_sum_nat (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range (k + 1), p ^ j) + 1 = p ^ (k + 1) := by
  induction k with
  | zero =>
    simp
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hmul : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 2) := by
      have : (p - 1) * p ^ (k + 1) + 1 * p ^ (k + 1) = ((p - 1) + 1) * p ^ (k + 1) := by ring
      rw [one_mul, Nat.sub_add_cancel hp] at this
      simpa [pow_succ, mul_comm] using this
    have hpow2 : p ^ (k + 1 + 1) = p ^ (k + 2) := rfl
    rw [hpow2]
    omega

/-- Theorem 7: NO odd prime power `p ^ k` (`p` odd prime, `k ≥ 1`) is ever perfect (`σ(p^k) < 2 * p^k`). -/
theorem no_odd_prime_power_perfect {p k : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ¬ IsOddPerfect (p ^ k) := by
  rintro ⟨_, _, hperf⟩
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    rcases hodd with ⟨m, rfl⟩
    omega
  have hsig : sigma 1 (p ^ k) = ∑ j ∈ Finset.range (k + 1), p ^ j := by
    rw [sigma_one_apply_prime_pow hp]
  rw [hsig] at hperf
  have hgeom := mul_geom_sum_nat p k (by omega)
  rw [hperf] at hgeom
  -- Now `(p - 1) * (2 * p^k) + 1 = p * p^k`, impossible since `2 * (p - 1) ≥ p + 1 > p` for `p ≥ 3`!
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
  have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
  rw [hpow] at hgeom
  have hbig : p * p ^ k < (p - 1) * (2 * p ^ k) + 1 := by
    have : (p - 1) * (2 * p ^ k) = (2 * (p - 1)) * p ^ k := by ring
    rw [this]
    have h2 : p < 2 * (p - 1) := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < p ^ k)
    omega
  omega

/-- Theorem 8 (Mod-3 Geometric-Sum Obstruction):
    If `p % 3 = 2` and `α` is odd, then `3` ALWAYS divides `∑_{j=0}^{α} p^j = σ(p^α)`. -/
theorem sigma_prime_pow_div_by_three_of_mod3_eq_two {p α : ℕ} (hp : p % 3 = 2) (hα : Odd α) :
    3 ∣ ∑ j ∈ Finset.range (α + 1), p ^ j := by
  rcases hα with ⟨t, rfl⟩
  induction t with
  | zero =>
    simp
    omega
  | succ t ih =>
    have hsplit : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    -- The last two terms are `p^(2t+2) + p^(2t+3) = p^(2t+2) * (1 + p)`, and `3 ∣ (1 + p)`!
    have hpair : p ^ (2 * t + 1 + 1) + p ^ (2 * t + 1 + 1 + 1) = p ^ (2 * t + 1 + 1) * (1 + p) := by
      rw [pow_succ]
      ring
    rw [add_assoc, hpair]
    have h3 : 3 ∣ (1 + p) := by omega
    exact dvd_add ih (dvd_mul_of_dvd_right h3 _)

/-- Helper: Any odd `m` with `¬ 3 ∣ m` satisfies `m ^ 2 % 24 = 1`. -/
private lemma odd_coprime3_sq_mod24 {m : ℕ} (hodd : Odd m) (h3 : ¬ 3 ∣ m) :
    m ^ 2 % 24 = 1 := by
  have hm2 : m % 2 = 1 := by rcases hodd with ⟨k, rfl⟩; omega
  have hm3 : m % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hmod24 : m % 24 = 1 ∨ m % 24 = 5 ∨ m % 24 = 7 ∨ m % 24 = 11 ∨
                m % 24 = 13 ∨ m % 24 = 17 ∨ m % 24 = 19 ∨ m % 24 = 23 := by omega
  have hsq : m ^ 2 % 24 = ((m % 24) * (m % 24)) % 24 := by rw [sq, Nat.mul_mod]
  rw [hsq]
  rcases hmod24 with h | h | h | h | h | h | h | h <;> rw [h]

/-- Helper: For any prime `p ≥ 5` and odd exponent `α`, `p ^ α % 24 = p % 24`. -/
private lemma prime_odd_pow_mod24 {p α : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hα : Odd α) :
    p ^ α % 24 = p % 24 := by
  rcases hα with ⟨t, rfl⟩
  have hsq : p ^ 2 % 24 = 1 := prime_sq_mod24_eq_one hp h5
  have h2t : p ^ (2 * t) % 24 = 1 := by
    rw [pow_mul, Nat.pow_mod, hsq, one_pow]
    rfl
  rw [pow_succ, Nat.mul_mod, h2t, one_mul, Nat.mod_mod]

/-- Theorem 9 (Odd Perfect Numbers Confined to 2 of the 8 Mod-24 Gates when `3 ∤ N`):
    If `N = p^α * m^2` is an odd perfect number in Euler's form (`p` prime, `p ≡ 1 mod 4`,
    `α ≡ 1 mod 4`, `Odd m`, `Nat.Coprime p m`) and `3 ∤ N`, then:
    1. `p % 12 = 1` (splits on BOTH the Gaussian i-circle and Eisenstein lattice!),
    2. `m ^ 2 % 24 = 1` and `p ^ α % 24 = p % 24`,
    3. `N % 24 = 1 ∨ N % 24 = 13` (6 of the 8 Mod-24 prime gates are 100% IMPOSSIBLE!). -/
theorem odd_perfect_coprime3_mod24_two_gates
    {N p α m : ℕ} (hN : N = p ^ α * m ^ 2) (hperf : IsOddPerfect N)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hm_odd : Odd m) (hcop : Nat.Coprime p m) (h3N : ¬ 3 ∣ N) :
    p % 12 = 1 ∧ m ^ 2 % 24 = 1 ∧ p ^ α % 24 = p % 24 ∧ (N % 24 = 1 ∨ N % 24 = 13) := by
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    omega
  have hα_odd : Odd α := ⟨α / 2, by omega⟩
  have h3m : ¬ 3 ∣ m := fun hm3 => by
    apply h3N
    rw [hN]
    exact dvd_mul_of_dvd_right (dvd_pow hm3 (by norm_num)) _
  have h3p : ¬ 3 ∣ p := fun hp3 => by
    have hα_pos : α ≠ 0 := by omega
    apply h3N
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow hp3 hα_pos) _
  -- Step 1: Rule out `p % 3 = 2` via `3 ∣ σ(p^α) ∣ σ(N) = 2 * N` -> `3 ∣ N`, contradiction!
  have hp3_eq1 : p % 3 = 1 := by
    have hp3_ne0 : p % 3 ≠ 0 := fun h => h3p (Nat.dvd_of_mod_eq_zero h)
    by_cases h2 : p % 3 = 2
    · exfalso
      have h3_sig_p : 3 ∣ sigma 1 (p ^ α) := by
        rw [sigma_one_apply_prime_pow hp]
        exact sigma_prime_pow_div_by_three_of_mod3_eq_two h2 hα_odd
      have hcop_pow : Nat.Coprime (p ^ α) (m ^ 2) := (hcop.pow_left α).pow_right 2
      have hmul_sig : sigma 1 N = sigma 1 (p ^ α) * sigma 1 (m ^ 2) := by
        rw [hN]
        exact isMultiplicative_sigma.map_mul_of_coprime hcop_pow
      have h3_2N : 3 ∣ 2 * N := by
        rw [← hperf.2.2, hmul_sig]
        exact dvd_mul_of_dvd_left h3_sig_p _
      have h3_dvd_N : 3 ∣ N := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) h3_2N)
      exact h3N h3_dvd_N
    · omega
  have hp12 : p % 12 = 1 := by omega
  have hm24 : m ^ 2 % 24 = 1 := odd_coprime3_sq_mod24 hm_odd h3m
  have hpa24 : p ^ α % 24 = p % 24 := prime_odd_pow_mod24 hp hp5 hα_odd
  have hN24 : N % 24 = p % 24 := by
    rw [hN, Nat.mul_mod, hpa24, hm24, mul_one, Nat.mod_mod]
  refine ⟨hp12, hm24, hpa24, ?_⟩
  omega

/-- Theorem 10 (Touchard's Theorem, 1953 — Full Proof from Euler's Form):
    Every odd perfect number `N = p^α * m^2` in Euler's form (`p` prime, `p ≡ 1 mod 4`,
    `α ≡ 1 mod 4`, `Odd m`, `Nat.Coprime p m`) satisfies:
      `N % 12 = 1 ∨ N % 36 = 9`. -/
theorem touchard_theorem_from_euler_form
    {N p α m : ℕ} (hN : N = p ^ α * m ^ 2) (hperf : IsOddPerfect N)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hm_odd : Odd m) (hcop : Nat.Coprime p m) :
    N % 12 = 1 ∨ N % 36 = 9 := by
  by_cases h3N : 3 ∣ N
  · right
    -- Since `p % 4 = 1`, `p ≠ 3`, so `3 ∣ N = p^α * m^2` forces `3 ∣ m`, hence `9 ∣ m^2 ∣ N`!
    have hp_ne3 : p ≠ 3 := by omega
    have h3_ndvd_p : ¬ 3 ∣ p := fun h => by
      rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h with rfl
      exact hp_ne3 rfl
    have h3_ndvd_pa : ¬ 3 ∣ p ^ α := fun h =>
      h3_ndvd_p (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
    have h3_m2 : 3 ∣ m ^ 2 := by
      rw [hN] at h3N
      exact (Nat.Prime.dvd_mul Nat.prime_three).mp h3N |>.resolve_left h3_ndvd_pa
    have h3_m : 3 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_m2
    have h9_N : 9 ∣ N := by
      rw [hN]
      rcases h3_m with ⟨k, rfl⟩
      exact ⟨p ^ α * k ^ 2, by ring⟩
    -- Also `N % 4 = 1` since `p % 4 = 1` and `m` is odd (`m^2 % 4 = 1`)!
    have hm4 : m ^ 2 % 4 = 1 := by
      rcases hm_odd with ⟨k, rfl⟩
      have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      omega
    have hpa4 : p ^ α % 4 = 1 := by
      rw [Nat.pow_mod, hp4, one_pow]
      rfl
    have hN4 : N % 4 = 1 := by
      rw [hN, Nat.mul_mod, hpa4, hm4]
    rcases h9_N with ⟨q, hq⟩
    omega
  · left
    have ⟨_, _, _, h24⟩ :=
      odd_perfect_coprime3_mod24_two_gates hN hperf hp hp4 hα4 hm_odd hcop h3N
    omega

end Mod24AndOddPerfect
